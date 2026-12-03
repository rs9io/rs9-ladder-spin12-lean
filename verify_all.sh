#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "$0")" && pwd)"
LEAN_DIR="$ROOT_DIR/lean"
export PATH="$HOME/.elan/bin:$PATH"

echo "================================================================"
echo "  RS9 Systems — 2-Leg Spin-1/2 Heisenberg Ladder Verification"
echo "================================================================"

echo "[1/8] Pure-stdlib exact-Q replay of PRODUCTION 24-chord manifest (768 rays)..."
python3 "$ROOT_DIR/scripts/19_replay_manifest_exact_q.py" "$ROOT_DIR/data/production_24chord_manifest.json"

echo "[2/8] Pure-stdlib 752-file SHA-256, 20/20 CPU=GPU parity, & 1,920/1,920 raw-to-manifest binding..."
python3 "$ROOT_DIR/scripts/25_verify_provenance_and_bindings.py"

echo "[3/8] Zero-transcription-drift check (51/51 emitted Lean files byte-identical to production JSONs)..."
python3 "$ROOT_DIR/scripts/24_emit_lean_ray_certificate.py" --check

echo "[4/8] Checking Lean 4 build cache (lake build --no-build)..."
(cd "$LEAN_DIR" && lake build --no-build)

echo "[5/8] Auditing axiom footprint on 14 named declarations..."
AXIOM_OUT="$(cd "$LEAN_DIR" && lake env lean scripts/audit_axioms.lean)"
echo "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'EOF'
import re, sys
text = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
entries = re.findall(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", text, flags=re.S)
assert len(entries) == 14, f"Expected 14 audited declarations, saw {len(entries)}"
for name, ax_str in entries:
    used = {a.strip() for a in ax_str.split(",") if a.strip()}
    bad = used - allowed
    assert not bad, f"Disallowed axioms {bad} in {name}: {ax_str}"
print(f"  OK: all {len(entries)} named declarations use strictly <= {sorted(allowed)}")
EOF

echo "[6/8] Replaying all 5 headline theorem signatures against fresh declarations..."
(cd "$LEAN_DIR" && lake env lean scripts/replay_root.lean)
echo "  OK: all 5 headline theorem signatures match verbatim."

echo "[7/8] Running independent fresh kernel checker (leanchecker --fresh LadderSpin12)..."
T_LC0="$(date +%s)"
(cd "$LEAN_DIR" && lake env leanchecker --fresh LadderSpin12)
echo "  OK: leanchecker --fresh exited 0 in $(( $(date +%s) - T_LC0 ))s."

echo "[8/8] Checking zero sorry/admit/native_decide/axiom in lean/LadderSpin12..."
python3 - "$LEAN_DIR/LadderSpin12" <<'EOF'
import pathlib, re, sys
root = pathlib.Path(sys.argv[1])
bad_pats = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("axiom_decl", re.compile(r"^\s*axiom\s+", re.M)),
]
hits = []
for p in sorted(root.rglob("*.lean")):
    txt = p.read_text()
    stripped = re.sub(r"/-.*?-/", "", txt, flags=re.S)
    stripped = re.sub(r"--.*", "", stripped)
    for label, pat in bad_pats:
        if pat.search(stripped):
            hits.append((str(p), label))
assert not hits, f"Forbidden proof constructs found: {hits}"
print(f"  OK: 0 sorry/admit/native_decide/axiom across {len(list(root.rglob('*.lean')))} Lean files.")
EOF

echo "================================================================"
echo "  ALL 8 VERIFICATION GATES PASSED."
echo "================================================================"
