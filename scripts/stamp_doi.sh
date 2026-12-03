#!/usr/bin/env bash
set -euo pipefail

# Staged DOI stamping with exclusive writer lock, verified rebuild, and
# rollback-protected promotion (per-file os.replace with unique temp files):
#   1. Strictly validates the reserved DOI (rejects placeholders and invalid
#      10.5281/* non-Zenodo forms).
#   2. Acquires an exclusive fcntl.flock writer lock (keyed by canonical root
#      path inside realpath(/tmp) independent of TMPDIR so frozen workspace
#      files stay untouched and concurrent writers share one lock).
#   3. Preflights all required inputs and reads active DOI under the lock.
#   4. Copies only the packaging/ship/data subset needed for rebuild into an
#      isolated staging directory, stamps ship_package/manuscript.tex and
#      ship_package/README_PUBLIC.md (updating pre-release placeholder wording
#      cleanly), and runs packaging/build_ship_package.py inside staging.
#   5. Promotes verified outputs while masking SIGINT/SIGTERM, using unique
#      temporary files and tracking both pre-existing files (restored on
#      rollback) and newly created files (removed on rollback), leaving all
#      SHA-256-pinned Lean/data/results/scripts completely untouched.
#
# Usage:
#   bash scripts/stamp_doi.sh 10.5281/zenodo.12345678

if [[ $# -ne 1 ]]; then
  echo "Usage: $0 <DOI>   (example: $0 10.5281/zenodo.12345678)" >&2
  exit 2
fi

NEW_DOI="$1"
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
PYTHON_BIN="${PYTHON_BIN:-/opt/homebrew/bin/python3}"
if [[ ! -x "$PYTHON_BIN" ]]; then
  PYTHON_BIN="python3"
fi

exec env PYTHONDONTWRITEBYTECODE=1 "$PYTHON_BIN" -B - "$ROOT" "$NEW_DOI" <<'PY'
import atexit
import fcntl
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
from pathlib import Path

root = Path(sys.argv[1]).resolve()
new_doi = sys.argv[2]


def make_unique_temp(parent: Path, stem: str, suffix: str) -> Path:
    fd, tmp_name = tempfile.mkstemp(prefix=f".{stem}.{os.getpid()}.", suffix=suffix, dir=str(parent))
    os.close(fd)
    return Path(tmp_name)


def cleanup_dirs(
    stage_root: Path | None,
    backup_root: Path | None,
    preserve_backup: bool = False,
) -> None:
    if stage_root is not None and stage_root.exists():
        shutil.rmtree(stage_root, ignore_errors=True)
    if backup_root is not None:
        if preserve_backup or (backup_root / "rollback_errors.log").is_file():
            print(
                f"WARNING: Preserved backup/diagnostics directory after incomplete rollback: {backup_root}",
                file=sys.stderr,
                flush=True,
            )
        elif (backup_root / ".cleanup_ok").is_file():
            shutil.rmtree(backup_root, ignore_errors=True)
        elif backup_root.is_dir():
            try:
                backup_root.rmdir()
            except OSError:
                print(
                    f"WARNING: Preserved original backup directory after incomplete rollback: {backup_root}",
                    file=sys.stderr,
                    flush=True,
                )


def promote_outputs(
    live_root: Path,
    stage_root: Path,
    backup_root: Path,
    rels: list[Path],
    cleanup_after: bool = False,
    cleanup_done: list[bool] | None = None,
) -> None:
    replaced_existing: list[Path] = []
    created_new: list[Path] = []
    temp_files: list[Path] = []
    rollback_errors: list[str] = []

    old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    if cleanup_after:
        signal.signal(signal.SIGTERM, signal.SIG_DFL)
        signal.signal(signal.SIGINT, signal.SIG_DFL)
    promo_exc: BaseException | None = None
    try:
        try:
            for rel in rels:
                live = live_root / rel
                if live.is_file():
                    bk = backup_root / rel
                    bk.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(live, bk)
            staged_pairs: list[tuple[Path, Path, Path]] = []
            for rel in rels:
                src = stage_root / rel
                dst = live_root / rel
                tmp = make_unique_temp(dst.parent, dst.name, ".stamp_tmp")
                temp_files.append(tmp)
                shutil.copy2(src, tmp)
                staged_pairs.append((rel, tmp, dst))
            for rel, tmp, dst in staged_pairs:
                was_absent = not dst.exists()
                os.replace(tmp, dst)
                if tmp in temp_files:
                    temp_files.remove(tmp)
                if was_absent:
                    created_new.append(rel)
                else:
                    replaced_existing.append(rel)
        except BaseException as exc:
            promo_exc = exc
            for rel in created_new:
                target = live_root / rel
                try:
                    if target.exists():
                        target.unlink()
                except BaseException as rb_exc:
                    rollback_errors.append(f"unlink {rel}: {rb_exc}")
            for rel in replaced_existing:
                bk = backup_root / rel
                dst = live_root / rel
                rb_tmp: Path | None = None
                try:
                    if not bk.is_file():
                        raise FileNotFoundError(f"missing required backup file: {bk}")
                    rb_tmp = make_unique_temp(dst.parent, dst.name, ".rollback_tmp")
                    shutil.copy2(bk, rb_tmp)
                    os.replace(rb_tmp, dst)
                    rb_tmp = None
                except BaseException as rb_exc:
                    rollback_errors.append(f"restore {rel}: {rb_exc}")
                    try:
                        if rb_tmp is not None and rb_tmp.exists():
                            rb_tmp.unlink()
                    except BaseException:
                        pass
        finally:
            for tmp in list(temp_files):
                try:
                    if tmp.exists():
                        tmp.unlink()
                except BaseException as tmp_exc:
                    rollback_errors.append(f"unlink_tmp {tmp.name}: {tmp_exc}")

        if rollback_errors:
            try:
                (backup_root / "rollback_errors.log").write_text(
                    "\n".join(rollback_errors) + "\n", encoding="utf-8"
                )
            except BaseException:
                pass
            print(
                f"ERROR: Incomplete rollback ({len(rollback_errors)} error(s)); "
                f"preserved originals/diagnostics in {backup_root}: " + "; ".join(rollback_errors),
                file=sys.stderr,
                flush=True,
            )
        else:
            try:
                (backup_root / ".cleanup_ok").write_text("ok\n", encoding="utf-8")
            except BaseException:
                pass
            if promo_exc is not None:
                print(
                    f"ERROR: Promotion failed ({promo_exc}); rolled back live workspace cleanly.",
                    file=sys.stderr,
                    flush=True,
                )
        if cleanup_after:
            cleanup_dirs(stage_root, backup_root, preserve_backup=bool(rollback_errors))
            if cleanup_done is not None:
                cleanup_done[0] = True
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)

    if promo_exc is not None or rollback_errors:
        if rollback_errors:
            raise SystemExit(
                f"ERROR: Promotion failed ({promo_exc}); rollback had {len(rollback_errors)} error(s) — "
                f"originals preserved in {backup_root}."
            )
        raise SystemExit(f"ERROR: Promotion failed ({promo_exc}); rolled back live workspace cleanly.")


# 1. Strict Zenodo DOI validation on raw argument (rejects whitespace, newlines, placeholders, non-ASCII)
if re.search(r"PENDING|XXXX|<|>", new_doi, re.I):
    raise SystemExit(f"ERROR: Refusing placeholder DOI: {new_doi!r}")
if not re.fullmatch(r"10\.5281/zenodo\.[0-9]+\Z", new_doi, re.ASCII):
    raise SystemExit(f"ERROR: Zenodo DOI must match 10.5281/zenodo.<digits>: {new_doi!r}")


# 2. Acquire ONE canonical workspace-wide exclusive writer lock (independent of TMPDIR)
#    BEFORE preflighting or reading the active DOI so concurrent writers cannot stale-read.
def _handle_staging_term(signum: int, _frame: object) -> None:
    raise SystemExit(128 + signum)


signal.signal(signal.SIGTERM, _handle_staging_term)
tmp_base = os.environ.get("TMPDIR") or "/tmp"
lock_dir = Path(os.path.realpath("/tmp"))
root_hash = hashlib.sha256(str(root).encode("utf-8")).hexdigest()[:16]
lock_path = lock_dir / f"rs9_ladder_stamp_{root_hash}.lock"
lock_fh = open(lock_path, "a+", encoding="utf-8")
try:
    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
except BlockingIOError:
    lock_fh.close()
    raise SystemExit(f"ERROR: Another stamp_doi.sh process holds exclusive lock {lock_path}")
stage: Path | None = None
backup: Path | None = None
cleanup_done = [False]


def _teardown_once() -> None:
    if not cleanup_done[0]:
        td_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
        try:
            if not cleanup_done[0]:
                cleanup_dirs(stage, backup)
                cleanup_done[0] = True
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, td_mask)
    if not lock_fh.closed:
        try:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
        except OSError:
            pass
        try:
            lock_fh.close()
        except OSError:
            pass


atexit.register(_teardown_once)
try:
    # 3. Preflight required inputs and read active DOI strictly UNDER the exclusive lock
    stamp_targets = [
        Path("ship_package/manuscript.tex"),
        Path("ship_package/README_PUBLIC.md"),
    ]
    required_inputs = stamp_targets + [
        Path("packaging/build_ship_package.py"),
        Path("data/production_24chord_manifest.json"),
        Path("data/production_24_mps_certs.json"),
        Path("ship_package/figures/fig1_ray_gap_and_chords.pdf"),
        Path("ship_package/figures/fig1_ray_gap_and_chords.png"),
        Path("ship_package/figures/fig2_enclosures_and_crosschecks.pdf"),
        Path("ship_package/figures/fig2_enclosures_and_crosschecks.png"),
        Path("ship_package/figures/fig3_mps_downward_rp_and_bonddim.pdf"),
        Path("ship_package/figures/fig3_mps_downward_rp_and_bonddim.png"),
        Path("ship_package/figures/fig4_scaling_and_compute_budget.pdf"),
        Path("ship_package/figures/fig4_scaling_and_compute_budget.png"),
    ]
    for rel in required_inputs:
        if not (root / rel).is_file():
            raise SystemExit(f"ERROR: Preflight failed — missing required file: {rel}")

    tex_txt = (root / "ship_package/manuscript.tex").read_text(encoding="utf-8")
    m_old = re.search(r"\\href\{https://doi\.org/(10\.[0-9]{4,9}/[^}]+)\}", tex_txt)
    if not m_old:
        raise SystemExit("ERROR: Preflight failed — could not locate active archival DOI link in ship_package/manuscript.tex")
    old_doi = m_old.group(1)

    for rel in stamp_targets:
        txt = (root / rel).read_text(encoding="utf-8")
        if old_doi not in txt:
            raise SystemExit(f"ERROR: Preflight failed — current DOI {old_doi!r} not found in {rel}")

    alloc_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    try:
        try:
            stage = Path(tempfile.mkdtemp(prefix="rs9_ladder_stamp_stage.", dir=tmp_base))
            backup = Path(tempfile.mkdtemp(prefix="rs9_ladder_stamp_backup.", dir=tmp_base))
        except BaseException:
            cleanup_dirs(stage, backup)
            cleanup_done[0] = True
            raise
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, alloc_mask)

    shutil.copytree(root / "packaging", stage / "packaging")
    shutil.copytree(root / "ship_package", stage / "ship_package")
    (stage / "data").mkdir(parents=True, exist_ok=True)
    for df in ("production_24chord_manifest.json", "production_24_mps_certs.json"):
        shutil.copy2(root / "data" / df, stage / "data" / df)

    # 4. Stamp target files inside staging and clean pre-release wording
    old_enc = old_doi.replace("/", "%2F")
    new_enc = new_doi.replace("/", "%2F")
    for rel in stamp_targets:
        p = stage / rel
        txt = p.read_text(encoding="utf-8")
        count = txt.count(old_doi)
        if count < 1:
            raise SystemExit(f"ERROR: Refusing zero-occurrence replacement on {rel} for {old_doi!r}")
        updated = txt.replace(old_doi, new_doi).replace(old_enc, new_enc)
        if rel == Path("ship_package/README_PUBLIC.md"):
            updated = updated.replace(
                f"**Archival DOI (placeholder prior to Zenodo reservation):** `{new_doi}`",
                f"**Archival DOI:** `{new_doi}`",
            )
        if "PENDING" in updated:
            raise SystemExit(f"ERROR: Residual PENDING token left in staged {rel}")
        if new_doi not in updated:
            raise SystemExit(f"ERROR: Requested DOI {new_doi!r} missing from staged {rel}")
        p.write_text(updated, encoding="utf-8")
        print(f"Staged {rel}: {old_doi} -> {new_doi} ({count} occurrence(s))")

    # 5. Run full build + unpack/recompile + hygiene + manifest verification in staging
    print("=== Verifying stamped build inside staging directory ===")
    env = dict(os.environ)
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    env["RS9_STAMP_STAGED"] = "1"
    proc = subprocess.run(
        [sys.executable, "-B", str(stage / "packaging" / "build_ship_package.py")],
        cwd=str(stage),
        env=env,
    )
    if proc.returncode != 0:
        raise SystemExit(f"ERROR: Staged build failed (exit {proc.returncode}); live workspace left untouched.")

    staged_mf = json.loads((stage / "ship_package" / "SHIP_MANIFEST.json").read_text(encoding="utf-8"))
    if staged_mf.get("doi") != new_doi:
        raise SystemExit(
            f"ERROR: Staged manifest DOI mismatch: got {staged_mf.get('doi')!r}, expected {new_doi!r}"
        )

    # 6. Lock- and rollback-protected verified-output promotion
    promote_rels = stamp_targets + [
        Path("ship_package/manuscript.pdf"),
        Path("ship_package/arxiv-submission.tar.gz"),
        Path("ship_package/SHIP_MANIFEST.json"),
    ]
    promote_outputs(root, stage, backup, promote_rels, cleanup_after=True, cleanup_done=cleanup_done)
    print(f"=== DOI STAMP COMPLETE & PROMOTED: {new_doi} ===")
finally:
    _teardown_once()
PY
