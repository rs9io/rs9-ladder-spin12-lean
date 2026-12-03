#!/usr/bin/env python3
"""
Build and mechanically verify the arXiv (math-ph / cond-mat.str-el) + Zenodo +
GitHub ship package in ship_package/:
  1. Enforce abstract length <= 1,850 raw LaTeX chars (arXiv hard cap: 1,920)
     with zero custom macros and zero placeholder tokens.
  2. Verify DOI placeholder hygiene (zero PENDING/stamp_doi in abstract/prose;
     if pre-stamp, single archival link only in Data and Code Availability).
  3. Verify all 24 chord rows in Table 1 against data/production_24chord_manifest.json
     and data/production_24_mps_certs.json (exact interval, n_max, b1, b2, chi,
     m0, r, L_min, b_fin, and strict downward-truncated gap decimal).
  4. Compile ship_package/manuscript.tex via tectonic -X compile with ZERO
     warnings/overfull/underfull/undefined refs (stdout, stderr, and manuscript.log).
  5. Verify PDF metadata (Title, Author), clean pdftotext glyphs, and zero
     forbidden internal tokens across text, raw+inflated PDF streams, PNG
     metadata, and decompressed archive bytes.
  6. Build deterministic POSIX ustar ship_package/arxiv-submission.tar.gz
     (normalized mtime/uid/gid/mode, zero PAX/xattrs/AppleDouble) and verify
     clean unpack + 0-warning tectonic rebuild in an isolated temporary dir.
  7. Fail-closed extended-attribute check & strict RFC-8259 SHIP_MANIFEST.json.

Pure Python standard library (zero __pycache__ creation).
"""
from __future__ import annotations

import sys
sys.dont_write_bytecode = True

import atexit
import datetime
import fcntl
import gzip
import hashlib
import io
import json
import math
import os
import re
import shutil
import signal
import subprocess
import tarfile
import tempfile
import zlib
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SHIP_DIR = ROOT / "ship_package"
DATA_DIR = ROOT / "data"

TECTONIC_BIN = shutil.which("tectonic") or "/opt/homebrew/bin/tectonic"
PDFINFO_BIN = shutil.which("pdfinfo") or "/opt/homebrew/bin/pdfinfo"
PDFTOTEXT_BIN = shutil.which("pdftotext") or "/opt/homebrew/bin/pdftotext"

EXPECTED_TITLE = (
    "Lean 4 Certification of Uniform Finite-Volume Spectral Gaps for the "
    "Periodic 2-Leg Spin-1/2 Heisenberg Ladder"
)
EXPECTED_AUTHOR = "Dale Richards-Smith"
RELEASE_DATE = "2026-12-03"
ABSTRACT_HARD_CAP = 1850

ARCHIVE_MEMBERS = [
    "manuscript.tex",
    "figures/fig1_ray_gap_and_chords.pdf",
    "figures/fig2_enclosures_and_crosschecks.pdf",
    "figures/fig3_mps_downward_rp_and_bonddim.pdf",
    "figures/fig4_scaling_and_compute_budget.pdf",
]

EXPECTED_SHIP_PAYLOADS = sorted([
    "README_PUBLIC.md",
    "arxiv-submission.tar.gz",
    "figures/fig1_ray_gap_and_chords.pdf",
    "figures/fig1_ray_gap_and_chords.png",
    "figures/fig2_enclosures_and_crosschecks.pdf",
    "figures/fig2_enclosures_and_crosschecks.png",
    "figures/fig3_mps_downward_rp_and_bonddim.pdf",
    "figures/fig3_mps_downward_rp_and_bonddim.png",
    "figures/fig4_scaling_and_compute_budget.pdf",
    "figures/fig4_scaling_and_compute_budget.png",
    "manuscript.pdf",
    "manuscript.tex",
])

GARBLED_GLYPHS = ["7→", "6=", "6∼", "∈/", "??"]


def _dec(codes: list[int]) -> str:
    return "".join(chr(c) for c in codes)


# Forbidden public patterns built from ASCII codepoints so this script never
# embeds forbidden literals and can be scanned without self-exemption.
FORBIDDEN_PUBLIC_PATTERNS = [
    (_dec([47, 85, 115, 101, 114, 115, 47]), "absolute local home path"),
    (
        _dec([83, 116, 117, 100, 105, 111]) + r"\s*" + _dec([77, 97, 116, 114, 105, 120])
        + "|" + _dec([115, 116, 117, 100, 105, 111, 109, 97, 116, 114, 105, 120]),
        "deprecated organization attribution",
    ),
    (
        r"\b(?:"
        + "|".join([
            _dec([99, 111, 100, 101, 120]),
            _dec([103, 112, 116]) + r"-[456](?:\.[0-9]+)?",
            _dec([97, 115, 116, 114, 97]),
            _dec([111, 112, 117, 115]),
            _dec([102, 97, 98, 108, 101]),
            _dec([99, 108, 97, 117, 100, 101]),
            _dec([97, 110, 116, 104, 114, 111, 112, 105, 99]),
            _dec([114, 101, 100, 116, 101, 97, 109]),
            _dec([103, 101, 109, 105, 110, 105]),
            _dec([110, 101, 111, 110]),
            _dec([104, 121, 100, 114, 111, 103, 101, 110]),
            _dec([101, 114, 103, 111]),
            _dec([100, 101, 101, 112, 115, 101, 101, 107]),
            _dec([115, 111, 110, 110, 101, 116]),
            _dec([104, 97, 105, 107, 117]),
            _dec([97, 110, 116, 105, 103, 114, 97, 118, 105, 116, 121]),
            _dec([115, 119, 97, 114, 109]),
        ])
        + r")\b",
        "internal tooling brand",
    ),
    (
        _dec([97, 100, 118, 101, 114, 115, 97, 114, 105, 97, 108]) + r"\s+"
        + _dec([114, 101, 102, 101, 114, 101, 101]) + "|"
        + _dec([97, 117, 100, 105, 116]) + r"\s+" + _dec([114, 111, 117, 110, 100, 115]),
        "internal review phrase",
    ),
    (
        r"\b" + _dec([82, 83, 57, 45]) + r"[0-9]{3,5}\b",
        "internal ticket identifier",
    ),
    (
        r"\b" + _dec([76, 105, 110, 101, 97, 114]) + r"\s+" + _dec([105, 115, 115, 117, 101]),
        "internal tracker reference",
    ),
]


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def sha256_bytes(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def sha256_file(p: Path) -> str:
    return sha256_bytes(p.read_bytes())


def run_cmd(cmd: list[str], cwd: Path) -> subprocess.CompletedProcess[str]:
    proc = subprocess.run(cmd, cwd=str(cwd), capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(
            f"Command failed ({proc.returncode}): {' '.join(cmd)}\n"
            f"STDOUT:\n{proc.stdout}\nSTDERR:\n{proc.stderr}"
        )
    return proc


def check_forbidden_text(txt: str, label: str) -> None:
    for pat, desc in FORBIDDEN_PUBLIC_PATTERNS:
        m = re.search(pat, txt, re.I)
        if m is not None:
            raise RuntimeError(f"Forbidden {desc} ({m.group(0)!r}) in {label}")


def scan_pdf_streams(pdf_path: Path, label: str) -> None:
    raw = pdf_path.read_bytes()
    check_forbidden_text(raw.decode("latin1"), f"{label} (raw bytes)")
    for idx, m in enumerate(re.finditer(rb"stream\r?\n(.*?)\r?\nendstream", raw, re.S)):
        chunk = m.group(1)
        try:
            inflated = zlib.decompress(chunk)
        except zlib.error:
            continue
        check_forbidden_text(inflated.decode("latin1"), f"{label} (stream #{idx})")


def check_tex_output(out_text: str, context: str) -> None:
    bad_lines = []
    for ln in out_text.splitlines():
        if re.search(
            r"warning:|Overfull|Underfull|undefined|multiply defined|Rerun to get|Token not allowed",
            ln,
            re.I,
        ):
            if ln.strip().startswith("note:"):
                continue
            bad_lines.append(ln)
    require(not bad_lines, f"{context} produced TeX warnings/box issues:\n" + "\n".join(bad_lines))


def verify_abstract_and_doi_hygiene(tex_src: str) -> tuple[int, str]:
    m_abs = re.search(r"\\begin\{abstract\}(.*?)\\end\{abstract\}", tex_src, re.S)
    require(m_abs is not None, "Could not locate \\begin{abstract}...\\end{abstract} in manuscript.tex")
    abs_raw = m_abs.group(1).strip()
    abs_len = len(abs_raw)
    require(
        abs_len <= ABSTRACT_HARD_CAP,
        f"Abstract length {abs_len} exceeds strict {ABSTRACT_HARD_CAP}-char arXiv limit!",
    )
    # Disallow custom document macros inside abstract for clean arXiv metadata scraping
    for mac in (r"\id{", r"\Tr", r"\R", r"\Z", r"\Q", r"\N"):
        require(mac not in abs_raw, f"Found custom macro {mac!r} inside abstract!")
    require("zenodo.PENDING" not in abs_raw and "PENDING" not in abs_raw, "Found PENDING token inside abstract!")
    require("stamp_doi" not in tex_src, "Found stamp_doi reference inside manuscript.tex!")
    require("**" not in tex_src, "Found stray Markdown bold '**' in manuscript.tex")
    for idx, ln in enumerate(tex_src.splitlines(), 1):
        if "`" in ln and "``" not in ln:
            raise RuntimeError(f"Found stray Markdown backtick in manuscript.tex:{idx}: {ln}")

    # Verify DOI placement: either pre-stamp (only 1 archival link in Data and Code Availability)
    # or stamped (valid 10.5281/zenodo.<digits> and zero PENDING anywhere).
    pending_hits = [ln.strip() for ln in tex_src.splitlines() if "PENDING" in ln]
    if pending_hits:
        require(len(pending_hits) == 1, f"Expected PENDING on at most 1 archival line, got {len(pending_hits)}")
        require(
            r"\href{https://doi.org/10.5281/zenodo.PENDING}{\texttt{10.5281/zenodo.PENDING}}" in pending_hits[0],
            f"Unexpected PENDING line format: {pending_hits[0]}",
        )
        active_doi = "10.5281/zenodo.PENDING"
    else:
        m_doi = re.search(r"\\href\{https://doi\.org/(10\.5281/zenodo\.[0-9]+)\}", tex_src)
        require(m_doi is not None, "No Zenodo DOI link found in manuscript.tex")
        active_doi = m_doi.group(1)
    return abs_len, active_doi


def verify_table1_against_json(tex_src: str) -> None:
    mf = json.loads((DATA_DIR / "production_24chord_manifest.json").read_text(encoding="utf-8"))
    mps = {c["id"]: c for c in json.loads((DATA_DIR / "production_24_mps_certs.json").read_text(encoding="utf-8"))["chords"]}
    checked = 0
    for c in mf["chords"]:
        cid = c["id"]
        mc = mps[cid]
        b_fin = int(c["b2"]) * (2 ** int(c["rounds"]))
        exact_gap = math.log(20.0) / b_fin
        trunc5 = math.floor(exact_gap * 100000.0) / 100000.0
        require(trunc5 < exact_gap, f"Non-strict downward truncation on {cid}")

        def _fmt_q(q: F) -> str:
            return f"{q.numerator}" if q.denominator == 1 else f"{q.numerator}/{q.denominator}"

        cid_tex = cid.replace("_", "\\_")
        unit = "J_{\\perp}" if c["subband"] == "A" else "J_{\\parallel}"
        expected_row = (
            f"\\texttt{{{cid_tex}}} & {c['subband']} & "
            f"$[{_fmt_q(F(c['p0']))}, {_fmt_q(F(c['p1']))}]$ & "
            f"${c['n_max']}$ & $({c['b1']},{c['b2']})$ & ${mc['chi']}$ & ${mc['m0']}$ & "
            f"${c['rounds']}$ & ${c['L_min']}$ & ${b_fin}$ & $> {trunc5:.5f}\\,{unit}$ \\\\"
        )
        require(expected_row in tex_src, f"Table 1 row mismatch/missing for chord {cid}:\nExpected: {expected_row}")
        checked += 1
    require(checked == 24, f"Expected 24 Table 1 chord checks, got {checked}")


def compile_manuscript(work_dir: Path) -> tuple[int, str]:
    log_path = work_dir / "manuscript.log"
    try:
        proc = run_cmd([TECTONIC_BIN, "-X", "compile", "--keep-logs", "manuscript.tex"], cwd=work_dir)
        check_tex_output(proc.stdout + "\n" + proc.stderr, f"tectonic compile ({work_dir.name})")
        require(log_path.is_file(), f"Missing tectonic final engine log: {log_path}")
        check_tex_output(
            log_path.read_text(encoding="utf-8", errors="replace"),
            f"tectonic final log ({work_dir.name})",
        )
    finally:
        if log_path.exists():
            log_path.unlink()

    pdf_path = work_dir / "manuscript.pdf"
    require(pdf_path.is_file() and pdf_path.stat().st_size > 20000, f"Missing/tiny PDF: {pdf_path}")

    info = run_cmd([PDFINFO_BIN, str(pdf_path)], cwd=work_dir).stdout
    m_pages = re.search(r"^Pages:\s+(\d+)", info, re.M)
    require(m_pages is not None, "Could not parse page count from pdfinfo")
    pages = int(m_pages.group(1))
    check_forbidden_text(info, f"pdfinfo ({work_dir.name})")
    require(
        re.search(rf"^Title:\s+{re.escape(EXPECTED_TITLE)}\s*$", info, re.M) is not None,
        f"pdfinfo Title mismatch in {work_dir.name}:\n{info}",
    )
    require(
        re.search(rf"^Author:\s+{re.escape(EXPECTED_AUTHOR)}\s*$", info, re.M) is not None,
        f"pdfinfo Author mismatch in {work_dir.name}:\n{info}",
    )

    extracted_default = ""
    for mode_args in ([], ["-raw"], ["-layout"]):
        txt = run_cmd([PDFTOTEXT_BIN, *mode_args, str(pdf_path), "-"], cwd=work_dir).stdout
        if not mode_args:
            extracted_default = txt
        for g in GARBLED_GLYPHS:
            require(g not in txt, f"Garbled glyph {g!r} found in pdftotext {mode_args} ({work_dir.name})")
        check_forbidden_text(txt, f"pdftotext {mode_args} ({work_dir.name})")
    scan_pdf_streams(pdf_path, f"manuscript.pdf ({work_dir.name})")
    return pages, extracted_default


def derive_release_mtime(date_str: str) -> int:
    dt = datetime.datetime.fromisoformat(f"{date_str}T00:00:00+00:00")
    return int(dt.timestamp())


def build_clean_arxiv_tarball(work_ship_dir: Path, fixed_mtime: int) -> Path:
    tar_path = work_ship_dir / "arxiv-submission.tar.gz"
    raw_tar_buf = io.BytesIO()
    with tarfile.open(fileobj=raw_tar_buf, mode="w", format=tarfile.USTAR_FORMAT) as tf:
        for rel in ARCHIVE_MEMBERS:
            src = work_ship_dir / rel
            require(src.is_file(), f"Missing archive member: {src}")
            payload = src.read_bytes()
            ti = tarfile.TarInfo(name=rel)
            ti.size = len(payload)
            ti.mtime = fixed_mtime
            ti.mode = 0o644
            ti.uid = 0
            ti.gid = 0
            ti.uname = ""
            ti.gname = ""
            ti.type = tarfile.REGTYPE
            tf.addfile(ti, io.BytesIO(payload))

    raw_tar = raw_tar_buf.getvalue()
    gz_buf = io.BytesIO()
    with gzip.GzipFile(filename="", mode="wb", fileobj=gz_buf, mtime=0, compresslevel=9) as gz:
        gz.write(raw_tar)
    tar_path.write_bytes(gz_buf.getvalue())
    return tar_path


def verify_arxiv_tarball(tar_path: Path, expected_pages: int, expected_mtime: int) -> None:
    decompressed = gzip.decompress(tar_path.read_bytes())
    check_forbidden_text(decompressed.decode("latin1"), "decompressed arxiv-submission.tar.gz")

    with tarfile.open(fileobj=io.BytesIO(decompressed), mode="r:") as tf:
        members = tf.getmembers()
        names = [m.name for m in members]
        require(names == ARCHIVE_MEMBERS, f"Unexpected archive member list: {names}")
        for m in members:
            require(
                not any(part.startswith("._") for part in Path(m.name).parts) and "PaxHeader" not in m.name,
                f"Disallowed AppleDouble/PAX tar member: {m.name}",
            )
            require(m.type == tarfile.REGTYPE, f"Non-regular tar member type on {m.name}: {m.type!r}")
            require(m.mtime == expected_mtime, f"Non-deterministic mtime on {m.name}: {m.mtime}")
            require(m.uid == 0 and m.gid == 0 and m.uname == "" and m.gname == "", f"Non-zero uid/gid on {m.name}")
            require(m.mode == 0o644, f"Unexpected mode on {m.name}: {oct(m.mode)}")
            require(not m.pax_headers, f"Unexpected PAX headers on {m.name}: {m.pax_headers}")
            hdr = decompressed[m.offset : m.offset + 512]
            require(hdr[257:263] == b"ustar\x00", f"Non-ustar magic on {m.name}: {hdr[257:263]!r}")

    with tempfile.TemporaryDirectory(prefix="rs9_ladder_arxiv_verify_") as td:
        td_path = Path(td)
        with tarfile.open(tar_path, mode="r:gz") as tf:
            tf.extractall(td_path, filter="data")
        rebuilt_pages, _ = compile_manuscript(td_path)
        require(
            rebuilt_pages == expected_pages,
            f"Clean unpack rebuild page count mismatch: {rebuilt_pages} != {expected_pages}",
        )


def scrub_xattrs_and_check_cleanliness(target_dir: Path) -> None:
    xattr_bin = shutil.which("xattr") or ("/usr/bin/xattr" if Path("/usr/bin/xattr").is_file() else None)
    require(
        xattr_bin is not None,
        "Required extended-attribute inspector `xattr` not found; refusing to skip xattr verification.",
    )
    sip_immutable = {"com.apple.provenance"}
    all_targets = [target_dir] + sorted(target_dir.rglob("*"))
    for p in all_targets:
        require(
            not p.name.startswith("._") and p.name != "__pycache__" and p.suffix != ".pyc",
            f"Disallowed stray artifact inside {target_dir.name}/: {p.name}",
        )
        listed = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
        attrs = [ln.strip() for ln in listed.stdout.splitlines() if ln.strip()]
        for attr in attrs:
            if attr not in sip_immutable:
                rm = subprocess.run([xattr_bin, "-d", attr, str(p)], capture_output=True, text=True)
                require(
                    rm.returncode == 0,
                    f"Failed to remove xattr {attr!r} from {p.name}: {rm.stderr}",
                )
        recheck = subprocess.run([xattr_bin, str(p)], capture_output=True, text=True, check=True)
        remaining = [ln.strip() for ln in recheck.stdout.splitlines() if ln.strip()]
        disallowed = [a for a in remaining if a not in sip_immutable]
        require(
            not disallowed,
            f"Unexpected surviving xattrs {disallowed} on {p.name}",
        )


def _make_unique_temp(parent: Path, stem: str, suffix: str) -> Path:
    fd, tmp_name = tempfile.mkstemp(prefix=f".{stem}.{os.getpid()}.", suffix=suffix, dir=str(parent))
    os.close(fd)
    return Path(tmp_name)


def _cleanup_build_dirs(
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


def _promote_built_outputs(
    live_dir: Path,
    stage_dir: Path,
    backup_root: Path,
    rels: list[str],
    preserve_flag: list[bool] | None = None,
) -> None:
    replaced_existing: list[str] = []
    created_new: list[str] = []
    temp_files: list[Path] = []
    rollback_errors: list[str] = []

    old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    promo_exc: BaseException | None = None
    try:
        try:
            for rel in rels:
                live = live_dir / rel
                if live.is_file():
                    bk = backup_root / rel
                    bk.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copy2(live, bk)
            staged_pairs: list[tuple[str, Path, Path]] = []
            for rel in rels:
                src = stage_dir / rel
                dst = live_dir / rel
                tmp = _make_unique_temp(dst.parent, dst.name, ".build_tmp")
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
                target = live_dir / rel
                try:
                    if target.exists():
                        target.unlink()
                except BaseException as rb_exc:
                    rollback_errors.append(f"unlink {rel}: {rb_exc}")
            for rel in replaced_existing:
                bk = backup_root / rel
                dst = live_dir / rel
                rb_tmp: Path | None = None
                try:
                    if not bk.is_file():
                        raise FileNotFoundError(f"missing required backup file: {bk}")
                    rb_tmp = _make_unique_temp(dst.parent, dst.name, ".rollback_tmp")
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
            if preserve_flag is not None:
                preserve_flag[0] = True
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
    finally:
        signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)

    if promo_exc is not None or rollback_errors:
        raise RuntimeError(
            f"Promotion failed ({promo_exc}); rollback_errors={rollback_errors}; backup={backup_root}"
        )


def _run_build_in_dir(work_ship_dir: Path) -> tuple[int, int, str, int]:
    tex_path = work_ship_dir / "manuscript.tex"
    readme_path = work_ship_dir / "README_PUBLIC.md"
    require(tex_path.is_file(), f"Missing {tex_path}")
    require(readme_path.is_file(), f"Missing {readme_path}")

    tex_src = tex_path.read_text(encoding="utf-8")
    readme_src = readme_path.read_text(encoding="utf-8")

    # 1. Hygiene, abstract cap, and Table 1 exact-JSON checks
    abs_len, active_doi = verify_abstract_and_doi_hygiene(tex_src)
    check_forbidden_text(tex_src, "ship_package/manuscript.tex")
    check_forbidden_text(readme_src, "ship_package/README_PUBLIC.md")
    require(active_doi in readme_src, f"Active DOI {active_doi!r} missing from ship_package/README_PUBLIC.md")
    verify_table1_against_json(tex_src)

    # Scan all figure PDFs/PNGs for forbidden tokens
    for rel in EXPECTED_SHIP_PAYLOADS:
        if rel.startswith("figures/"):
            fp = work_ship_dir / rel
            require(fp.is_file(), f"Missing figure file: {rel}")
            if fp.suffix == ".pdf":
                scan_pdf_streams(fp, f"ship_package/{rel}")
            else:
                check_forbidden_text(fp.read_bytes().decode("latin1"), f"ship_package/{rel}")

    # 2. Compile manuscript.tex -> manuscript.pdf (0 warnings)
    pages, _ = compile_manuscript(work_ship_dir)

    # 3. Build & verify deterministic POSIX ustar arxiv-submission.tar.gz
    fixed_mtime = derive_release_mtime(RELEASE_DATE)
    tar_path = build_clean_arxiv_tarball(work_ship_dir, fixed_mtime)
    verify_arxiv_tarball(tar_path, pages, fixed_mtime)

    # 4. Scrub xattrs & verify exact payload inventory
    scrub_xattrs_and_check_cleanliness(work_ship_dir)
    actual_payloads = sorted(
        p.relative_to(work_ship_dir).as_posix()
        for p in work_ship_dir.rglob("*")
        if p.is_file() and p.name != "SHIP_MANIFEST.json"
    )
    require(
        actual_payloads == EXPECTED_SHIP_PAYLOADS,
        f"ship_package payload mismatch!\nExpected: {EXPECTED_SHIP_PAYLOADS}\nActual:   {actual_payloads}",
    )

    # 5. Emit strict RFC-8259 SHIP_MANIFEST.json
    files_meta = {}
    for rel in EXPECTED_SHIP_PAYLOADS:
        p = work_ship_dir / rel
        files_meta[rel] = {
            "bytes": p.stat().st_size,
            "sha256": sha256_file(p),
        }
    manifest = {
        "schema": "rs9.ship_manifest.v1",
        "title": EXPECTED_TITLE,
        "author": EXPECTED_AUTHOR,
        "affiliation": "RS9 Systems (rs9.com.au)",
        "contact": "lab@rs9.com.au",
        "date": RELEASE_DATE,
        "subject": "math-ph",
        "cross_list": ["cond-mat.str-el"],
        "doi": active_doi,
        "manuscript_pages": pages,
        "abstract_chars": abs_len,
        "arxiv_archive": "arxiv-submission.tar.gz",
        "arxiv_archive_format": "posix-ustar-deterministic-gzip",
        "files": files_meta,
    }
    manifest_json = json.dumps(manifest, indent=2, sort_keys=True, allow_nan=False) + "\n"
    check_forbidden_text(manifest_json, "ship_package/SHIP_MANIFEST.json")
    manifest_path = work_ship_dir / "SHIP_MANIFEST.json"
    manifest_path.write_text(manifest_json, encoding="utf-8")
    scrub_xattrs_and_check_cleanliness(work_ship_dir)
    return pages, abs_len, active_doi, tar_path.stat().st_size


def main() -> None:
    require(SHIP_DIR.is_dir(), f"Missing ship_package directory: {SHIP_DIR}")
    if os.environ.get("RS9_STAMP_STAGED") == "1":
        pages, abs_len, active_doi, tar_bytes = _run_build_in_dir(SHIP_DIR)
    else:
        # Standalone execution shares the exact canonical workspace-wide writer lock
        # used by scripts/stamp_doi.sh and promotes built artifacts from staging with
        # signal-masked rollback protection so live ship_package/ is never left mixed.
        lock_dir = Path(os.path.realpath("/tmp"))
        root_hash = hashlib.sha256(str(ROOT.resolve()).encode("utf-8")).hexdigest()[:16]
        lock_path = lock_dir / f"rs9_ladder_stamp_{root_hash}.lock"
        lock_fh = open(lock_path, "a+", encoding="utf-8")
        try:
            fcntl.flock(lock_fh.fileno(), fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            lock_fh.close()
            raise SystemExit(f"ERROR: Another build/stamp process holds exclusive lock {lock_path}")

        stage_root: Path | None = None
        backup_root: Path | None = None
        preserve_backup = [False]

        def _teardown() -> None:
            _cleanup_build_dirs(stage_root, backup_root, preserve_backup=preserve_backup[0])
            if not lock_fh.closed:
                try:
                    fcntl.flock(lock_fh.fileno(), fcntl.LOCK_UN)
                except OSError:
                    pass
                try:
                    lock_fh.close()
                except OSError:
                    pass

        atexit.register(_teardown)
        try:
            tmp_base = os.environ.get("TMPDIR") or "/tmp"
            stage_root = Path(tempfile.mkdtemp(prefix="rs9_ladder_build_stage_", dir=tmp_base))
            backup_root = Path(tempfile.mkdtemp(prefix="rs9_ladder_build_backup_", dir=tmp_base))
            stage_ship = stage_root / "ship_package"
            shutil.copytree(SHIP_DIR, stage_ship)
            pages, abs_len, active_doi, tar_bytes = _run_build_in_dir(stage_ship)
            _promote_built_outputs(
                SHIP_DIR,
                stage_ship,
                backup_root,
                ["manuscript.pdf", "arxiv-submission.tar.gz", "SHIP_MANIFEST.json"],
                preserve_flag=preserve_backup,
            )
            scrub_xattrs_and_check_cleanliness(SHIP_DIR)
        finally:
            _teardown()

    print(
        f"[ALL PASS] Ship package verified: "
        f"pages={pages}, abstract_chars={abs_len}/{ABSTRACT_HARD_CAP}, "
        f"doi={active_doi}, payloads={len(EXPECTED_SHIP_PAYLOADS)}, "
        f"tar_bytes={tar_bytes:,}, 0 TeX warnings, 0 leaks."
    )


if __name__ == "__main__":
    main()
