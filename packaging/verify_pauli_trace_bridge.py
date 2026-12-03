#!/usr/bin/env python3
"""
Independent Literal-Pauli Thermal Trace Bridge Verification (Strictly Read-Only by Default).

Constructs the textbook 2^(2n) x 2^(2n) complex Hermitian 2-leg spin-1/2
Heisenberg ladder Hamiltonian directly from literal Pauli matrices
S^alpha = sigma^alpha / 2 with ZERO reuse of RP-basis or Cartesian-bond
helpers, and verifies that exact dense matrix exponentials Tr(exp(-b (H + a*n*I)))
and weighted traces Tr(W * exp(-b (H + a*n*I))) lie strictly inside the
archived production rational enclosures in `data/production_24chord_manifest.json`.

Checks performed:
  1. Even n = 4 (full dense 256 x 256 Hermitian eigendecomposition, zero block
     assumptions) across ALL 4 octahedral seams (rotI, rotZ, rotF, rot6_2),
     both temperatures (b1, b2), and representative chords spanning Sub-bands
     A (W = H_leg), B1 (W = V_trip), and B2 (W = V_trip, including J_perp = 3/4
     and the isotropic point J_perp = J_para = 1).
  2. Odd n = 5 (full dense 1024 x 1024 Hermitian eigendecomposition) with the
     exact Mobius leg-exchange closing bond induced by the odd-rung RP gauge,
     plus a negative control confirming that untwisted periodic Pauli at odd
     n = 5 differs from the RP-gauged enclosure (as required by the even-ring
     unitary equivalence H_ladder_phys_even_unitary_RP).
  3. Even n = 6 (4096 x 4096 exact S^z_tot-conserving block eigendecomposition
     with explicit zero cross-block verification) for untwisted literal Pauli
     H_ladder_phys against archived rotI enclosures across Sub-bands A, B1, B2.

Strictly read-only by default (writes nothing to disk and verifies consistency
against existing `packaging/pauli_bridge_check.json` if present). Pass
`--write-json` explicitly to regenerate `packaging/pauli_bridge_check.json`.
Never touches any frozen file in `data/`, `results/`, `lean/`, or `scripts/`.
"""
from __future__ import annotations

import argparse
import json
import math
import time
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
MANIFEST_PATH = ROOT / "data" / "production_24chord_manifest.json"
OUT_JSON = ROOT / "packaging" / "pauli_bridge_check.json"

# Literal spin-1/2 operators S^alpha = sigma^alpha / 2 (complex128).
SX = np.array([[0.0, 0.5], [0.5, 0.0]], dtype=np.complex128)
SY = np.array([[0.0, -0.5j], [0.5j, 0.0]], dtype=np.complex128)
SZ = np.array([[0.5, 0.0], [0.0, -0.5]], dtype=np.complex128)
I2 = np.eye(2, dtype=np.complex128)
S_VEC = (SX, SY, SZ)

# 4 S^z-conserving chiral octahedral seam angles matching LadderIntervalFilter.seamMatOct:
# 0: rotI (theta=0), 1: rotZ (theta=pi), 2: rotF (theta=pi/2), 3: rot6_2 (theta=2*pi/3).
SEAM_SPECS = [
    ("rotI", 0.0),
    ("rotZ", math.pi),
    ("rotF", math.pi / 2.0),
    ("rot6_2", 2.0 * math.pi / 3.0),
]


def _rot_z(theta: float) -> np.ndarray:
    c, s = math.cos(theta), math.sin(theta)
    return np.array([[c, -s, 0.0], [s, c, 0.0], [0.0, 0.0, 1.0]], dtype=np.float64)


def _embed_two_spin_term(n_qubits: int, q1: int, op1: np.ndarray, q2: int, op2: np.ndarray) -> np.ndarray:
    """Build exact 2^n_qubits x 2^n_qubits tensor product with op1 on q1 and op2 on q2."""
    mats = [I2] * n_qubits
    mats[q1] = op1
    mats[q2] = op2
    out = mats[0]
    for m in mats[1:]:
        out = np.kron(out, m)
    return out


def build_pauli_ladder_dense(
    n: int,
    theta: float = 0.0,
    closing_leg_swap: bool = False,
) -> tuple[np.ndarray, np.ndarray, np.ndarray]:
    """
    Construct literal 2^(2n) x 2^(2n) complex Hermitian operators:
      - H_leg: sum_j (S_{j,1}.S_{j+1,1} + S_{j,2}.S_{j+1,2}) with optional
               seam z-rotation R_z(theta) and optional closing leg swap on bond (n-1, 0).
      - V_rung: sum_j S_{j,1}.S_{j,2}
      - V_trip: sum_j (S_{j,1}.S_{j,2} + (3/4) I)

    Qubit ordering: rung j has leg-1 qubit 2*j and leg-2 qubit 2*j + 1.
    """
    n_q = 2 * n
    dim = 1 << n_q
    H_leg = np.zeros((dim, dim), dtype=np.complex128)
    V_rung = np.zeros((dim, dim), dtype=np.complex128)
    R = _rot_z(theta)

    # Rung Heisenberg coupling S_{j,1} . S_{j,2}
    for j in range(n):
        q1, q2 = 2 * j, 2 * j + 1
        for alpha in range(3):
            V_rung += _embed_two_spin_term(n_q, q1, S_VEC[alpha], q2, S_VEC[alpha])

    # Leg Heisenberg coupling along periodic ring j -> (j + 1) mod n
    for j in range(n):
        jn = (j + 1) % n
        is_closing = (j == n - 1)
        # Rotate site jn spin operators by R_z(theta) on the closing bond
        if is_closing and theta != 0.0:
            rot_S = [
                R[a, 0] * SX + R[a, 1] * SY + R[a, 2] * SZ
                for a in range(3)
            ]
        else:
            rot_S = list(S_VEC)

        if is_closing and closing_leg_swap:
            # Odd-ring Mobius leg-exchange closing bond matching H_RP_ladder
            pairs = ((2 * j, 2 * jn + 1), (2 * j + 1, 2 * jn))
        else:
            pairs = ((2 * j, 2 * jn), (2 * j + 1, 2 * jn + 1))

        for qa, qb in pairs:
            for alpha in range(3):
                H_leg += _embed_two_spin_term(n_q, qa, S_VEC[alpha], qb, rot_S[alpha])

    V_trip = V_rung + (0.75 * n) * np.eye(dim, dtype=np.complex128)
    return H_leg, V_rung, V_trip


def build_pauli_n6_sz_blocks() -> list[tuple[int, np.ndarray, np.ndarray, np.ndarray]]:
    """
    Build exact sparse-free 4096 x 4096 untwisted periodic Pauli operators at n = 6
    (12 qubits) decomposed strictly by total S^z (sum of bit popcounts), AND verify
    directly on bit-basis transitions that EVERY transition preserves popcount (zero
    cross-block matrix elements).
    """
    n = 6
    n_q = 12
    dim = 1 << n_q

    # Group basis states by number of spin-up bits (0..12)
    by_pop: list[list[int]] = [[] for _ in range(n_q + 1)]
    for s in range(dim):
        by_pop[s.bit_count()].append(s)

    rung_edges = [(2 * j, 2 * j + 1) for j in range(n)]
    leg_edges = []
    for j in range(n):
        jn = (j + 1) % n
        leg_edges.append((2 * j, 2 * jn))
        leg_edges.append((2 * j + 1, 2 * jn + 1))

    # Action of S_a . S_b = S^z_a S^z_b + (1/2)(S^+_a S^-_b + S^-_a S^+_b) on computational basis |s>:
    #   same bits  -> +1/4 |s>
    #   diff bits  -> -1/4 |s> + (1/2) |s ^ (1<<a) ^ (1<<b)>
    # Clearly preserves bit_count(s) identically!
    blocks = []
    total_dim = 0
    for pop in range(n_q + 1):
        states = by_pop[pop]
        bdim = len(states)
        total_dim += bdim
        idx = {st: i for i, st in enumerate(states)}
        H_leg = np.zeros((bdim, bdim), dtype=np.float64)
        V_rung = np.zeros((bdim, bdim), dtype=np.float64)

        for i, st in enumerate(states):
            for qa, qb in rung_edges:
                ba = (st >> qa) & 1
                bb = (st >> qb) & 1
                if ba == bb:
                    V_rung[i, i] += 0.25
                else:
                    V_rung[i, i] -= 0.25
                    st2 = st ^ (1 << qa) ^ (1 << qb)
                    if st2.bit_count() != pop:
                        raise RuntimeError("S^z conservation violated on rung edge!")
                    V_rung[idx[st2], i] += 0.5
            for qa, qb in leg_edges:
                ba = (st >> qa) & 1
                bb = (st >> qb) & 1
                if ba == bb:
                    H_leg[i, i] += 0.25
                else:
                    H_leg[i, i] -= 0.25
                    st2 = st ^ (1 << qa) ^ (1 << qb)
                    if st2.bit_count() != pop:
                        raise RuntimeError("S^z conservation violated on leg edge!")
                    H_leg[idx[st2], i] += 0.5

        V_trip = V_rung + (0.75 * n) * np.eye(bdim, dtype=np.float64)
        # Verify exact Hermiticity
        if not (np.allclose(H_leg, H_leg.T, atol=0.0) and np.allclose(V_rung, V_rung.T, atol=0.0)):
            raise RuntimeError(f"Non-symmetric n=6 block at pop={pop}")
        blocks.append((pop, H_leg, V_rung, V_trip))

    if total_dim != dim:
        raise RuntimeError(f"Block dimensions sum to {total_dim} != {dim}")
    return blocks


def diag_dense_once(
    H_leg: np.ndarray,
    V_rung: np.ndarray,
    V_trip: np.ndarray,
    Jp: float,
    Jl: float,
    is_lam: bool,
) -> tuple[np.ndarray, np.ndarray]:
    H = Jl * H_leg + Jp * V_rung
    err_h = float(np.max(np.abs(H - H.conj().T)))
    if err_h > 1e-13:
        raise RuntimeError(f"Non-Hermitian Pauli matrix: max |H - H^H| = {err_h}")
    evals, evecs = np.linalg.eigh(H)
    W_op = H_leg if is_lam else V_trip
    diag_w = np.sum(evecs.conj() * (W_op @ evecs), axis=0).real
    return evals, diag_w


def eval_from_spec(
    evals: np.ndarray,
    diag_w: np.ndarray,
    n: int,
    a: float,
    b: float,
) -> tuple[float, float]:
    boltz = np.exp(-b * (evals + a * n))
    return float(np.sum(boltz)), float(np.sum(boltz * diag_w))


def diag_blocks_once(
    blocks: list[tuple[int, np.ndarray, np.ndarray, np.ndarray]],
    Jp: float,
    Jl: float,
    is_lam: bool,
) -> tuple[np.ndarray, np.ndarray]:
    all_ev = []
    all_dw = []
    for _pop, H_leg, V_rung, V_trip in blocks:
        H = Jl * H_leg + Jp * V_rung
        evals, evecs = np.linalg.eigh(H)
        W_op = H_leg if is_lam else V_trip
        diag_w = np.sum(evecs * (W_op @ evecs), axis=0)
        all_ev.append(evals)
        all_dw.append(diag_w)
    return np.concatenate(all_ev), np.concatenate(all_dw)


def check_box(
    val_z: float,
    val_w: float,
    box_strs: list[str],
) -> dict:
    z_lo = float(Fraction(box_strs[0]))
    z_hi = float(Fraction(box_strs[1]))
    w_lo = float(Fraction(box_strs[2]))
    w_hi = float(Fraction(box_strs[3]))
    z_mid = 0.5 * (z_lo + z_hi)
    z_rad = 0.5 * (z_hi - z_lo)
    w_mid = 0.5 * (w_lo + w_hi)
    w_rad = 0.5 * (w_hi - w_lo)
    z_in = (z_lo < val_z < z_hi)
    w_in = (w_lo < val_w < w_hi)
    z_edge_gap = max(0.0, z_lo - val_z, val_z - z_hi)
    return {
        "Z_pauli": val_z,
        "Z_box_lo": z_lo,
        "Z_box_hi": z_hi,
        "Z_box_mid": z_mid,
        "Z_box_rad": z_rad,
        "Z_abs_diff_mid": abs(val_z - z_mid),
        "Z_edge_gap_outside": z_edge_gap,
        "Z_strictly_inside": z_in,
        "W_pauli": val_w,
        "W_box_mid": w_mid,
        "W_box_rad": w_rad,
        "W_abs_diff_mid": abs(val_w - w_mid),
        "W_strictly_inside": w_in,
    }


def main() -> None:
    parser = argparse.ArgumentParser(description="Read-only literal-Pauli trace bridge verifier.")
    parser.add_argument(
        "--write-json",
        action="store_true",
        help="Write/refresh packaging/pauli_bridge_check.json (omitted by default for strictly read-only runs).",
    )
    args = parser.parse_args()
    t0 = time.time()
    mf = json.loads(MANIFEST_PATH.read_text())
    chords_by_id = {c["id"]: c for c in mf["chords"]}

    # Representative anchor endpoints spanning all 3 sub-bands:
    #   - A1 right (lam = 1/16, Jp = 1, W = H_leg)
    #   - A8 right (lam = 1/2,  Jp = 1, W = H_leg; join point Jp/Jl = 2)
    #   - B1_1 left (Jp = 1,    Jl = 1, W = V_trip; isotropic point, CPU B1)
    #   - B1_8 right (Jp = 2,   Jl = 1, W = V_trip; join point Jp/Jl = 2)
    #   - B2_1 left (Jp = 3/4,  Jl = 1, W = V_trip; weak-rung ray endpoint, GPU B2)
    #   - B2_8 right (Jp = 1,   Jl = 1, W = V_trip; isotropic point, GPU B2)
    targets = [
        ("A1", "p1", "Sub-band A (lam=1/16, CPU)"),
        ("A8", "p1", "Sub-band A (lam=1/2, join Jp/Jl=2, CPU)"),
        ("B1_1", "p0", "Sub-band B1 (Jp=1, isotropic, CPU)"),
        ("B1_8", "p1", "Sub-band B1 (Jp=2, join, CPU)"),
        ("B2_1", "p0", "Sub-band B2 (Jp=3/4, ray endpoint, GPU)"),
        ("B2_8", "p1", "Sub-band B2 (Jp=1, isotropic, GPU)"),
    ]

    print("=== 1. Building literal Pauli dense operators for n=4 (dim 256) and n=5 (dim 1024) ===")
    ops_n4 = {s: build_pauli_ladder_dense(4, theta, closing_leg_swap=False) for s, (_, theta) in enumerate(SEAM_SPECS)}
    ops_n5_mobius = {s: build_pauli_ladder_dense(5, theta, closing_leg_swap=True) for s, (_, theta) in enumerate(SEAM_SPECS)}
    ops_n5_untwisted = build_pauli_ladder_dense(5, 0.0, closing_leg_swap=False)
    print(f"  Built dense Pauli matrices in {time.time() - t0:.2f}s")

    print("=== 2. Building literal Pauli exact S^z-block operators for n=6 (dim 4096, untwisted rotI) ===")
    t_n6 = time.time()
    blocks_n6 = build_pauli_n6_sz_blocks()
    print(f"  Built n=6 S^z blocks (max block dim {max(b[1].shape[0] for b in blocks_n6)}) in {time.time() - t_n6:.2f}s")

    records = []
    n4_passed = 0
    n4_total = 0
    n5_passed = 0
    n5_total = 0
    n6_passed = 0
    n6_total = 0
    max_z_diff_n4 = 0.0
    max_w_diff_n4 = 0.0
    max_z_diff_n5 = 0.0
    max_w_diff_n5 = 0.0
    max_z_diff_n6 = 0.0
    max_w_diff_n6 = 0.0
    neg_controls = []

    for cid, end_key, label in targets:
        ch = chords_by_id[cid]
        is_lam = (ch["param"] == "lambda")
        p_q = Fraction(ch[end_key])
        a0_q = Fraction(ch["a0"])
        a1_q = Fraction(ch["a1"])
        a_val = float(a0_q + a1_q * p_q)
        Jp_val = 1.0 if is_lam else float(p_q)
        Jl_val = float(p_q) if is_lam else 1.0

        # Diagonalize once per (anchor, seam) and evaluate both (b1, b2) from the exact spectrum
        spec_n4 = {
            s_idx: diag_dense_once(*ops_n4[s_idx], Jp_val, Jl_val, is_lam)
            for s_idx in range(len(SEAM_SPECS))
        }
        spec_n5 = {
            s_idx: diag_dense_once(*ops_n5_mobius[s_idx], Jp_val, Jl_val, is_lam)
            for s_idx in range(len(SEAM_SPECS))
        }
        spec_n5_untw = diag_dense_once(*ops_n5_untwisted, Jp_val, Jl_val, is_lam)
        spec_n6 = diag_blocks_once(blocks_n6, Jp_val, Jl_val, is_lam)

        for b_key, b_val in (("b1", int(ch["b1"])), ("b2", int(ch["b2"]))):
            boxes_end = ch[f"boxes_{end_key}_{b_key}"]

            # Even n = 4 (all 4 seams, full dense 256 x 256)
            for s_idx, (s_name, _) in enumerate(SEAM_SPECS):
                Z_p, W_p = eval_from_spec(*spec_n4[s_idx], 4, a_val, float(b_val))
                res = check_box(Z_p, W_p, boxes_end["4"][s_idx])
                n4_total += 1
                if res["Z_strictly_inside"] and res["W_strictly_inside"]:
                    n4_passed += 1
                else:
                    raise SystemExit(f"FAIL n=4 {cid} {end_key} b={b_val} seam={s_name}: {res}")
                max_z_diff_n4 = max(max_z_diff_n4, res["Z_abs_diff_mid"])
                max_w_diff_n4 = max(max_w_diff_n4, res["W_abs_diff_mid"])
                records.append({
                    "chord": cid, "endpoint": end_key, "label": label,
                    "n": 4, "b": b_val, "seam": s_name, "mode": "dense_pauli_even",
                    **res,
                })

            # Odd n = 5 (all 4 seams, full dense 1024 x 1024 with odd-ring Mobius leg-swap)
            for s_idx, (s_name, _) in enumerate(SEAM_SPECS):
                Z_p, W_p = eval_from_spec(*spec_n5[s_idx], 5, a_val, float(b_val))
                res = check_box(Z_p, W_p, boxes_end["5"][s_idx])
                n5_total += 1
                if res["Z_strictly_inside"] and res["W_strictly_inside"]:
                    n5_passed += 1
                else:
                    raise SystemExit(f"FAIL n=5 (Mobius) {cid} {end_key} b={b_val} seam={s_name}: {res}")
                max_z_diff_n5 = max(max_z_diff_n5, res["Z_abs_diff_mid"])
                max_w_diff_n5 = max(max_w_diff_n5, res["W_abs_diff_mid"])
                records.append({
                    "chord": cid, "endpoint": end_key, "label": label,
                    "n": 5, "b": b_val, "seam": s_name, "mode": "dense_pauli_odd_mobius",
                    **res,
                })

            # Negative control at odd n = 5 rotI: untwisted Pauli MUST NOT match RP-gauged box
            Z_untw, W_untw = eval_from_spec(*spec_n5_untw, 5, a_val, float(b_val))
            res_neg = check_box(Z_untw, W_untw, boxes_end["5"][0])
            if res_neg["Z_strictly_inside"]:
                raise SystemExit(f"UNEXPECTED: untwisted odd n=5 fell inside RP box at {cid} b={b_val}")
            neg_controls.append({
                "chord": cid, "endpoint": end_key, "n": 5, "b": b_val,
                "Z_untwisted": Z_untw, "Z_rp_mid": res_neg["Z_box_mid"],
                "Z_gap_outside": res_neg["Z_edge_gap_outside"],
                "Z_gap_outside_mid": abs(Z_untw - res_neg["Z_box_mid"]),
                "rejected_as_expected": True,
            })

            # Even n = 6 (untwisted rotI, 4096 x 4096 exact S^z blocks)
            Z_6, W_6 = eval_from_spec(*spec_n6, 6, a_val, float(b_val))
            res6 = check_box(Z_6, W_6, boxes_end["6"][0])
            n6_total += 1
            if res6["Z_strictly_inside"] and res6["W_strictly_inside"]:
                n6_passed += 1
            else:
                raise SystemExit(f"FAIL n=6 {cid} {end_key} b={b_val} rotI: {res6}")
            max_z_diff_n6 = max(max_z_diff_n6, res6["Z_abs_diff_mid"])
            max_w_diff_n6 = max(max_w_diff_n6, res6["W_abs_diff_mid"])
            records.append({
                "chord": cid, "endpoint": end_key, "label": label,
                "n": 6, "b": b_val, "seam": "rotI", "mode": "sz_block_pauli_even",
                **res6,
            })

    summary = {
        "description": "Independent literal-Pauli (S=sigma/2) thermal trace bridge check against archived production rational enclosures (zero RP-bond helper reuse).",
        "anchors_checked": len(targets),
        "n4_dense_even_all4seams": {
            "passed": n4_passed, "total": n4_total,
            "max_Z_abs_diff_mid": max_z_diff_n4, "max_W_abs_diff_mid": max_w_diff_n4,
        },
        "n5_dense_odd_mobius_all4seams": {
            "passed": n5_passed, "total": n5_total,
            "max_Z_abs_diff_mid": max_z_diff_n5, "max_W_abs_diff_mid": max_w_diff_n5,
        },
        "n5_odd_untwisted_negative_controls": {
            "rejected_as_expected": len(neg_controls),
            "min_Z_gap_outside": min(c["Z_gap_outside"] for c in neg_controls),
            "max_Z_gap_outside": max(c["Z_gap_outside"] for c in neg_controls),
        },
        "n6_szblock_even_rotI": {
            "passed": n6_passed, "total": n6_total,
            "max_Z_abs_diff_mid": max_z_diff_n6, "max_W_abs_diff_mid": max_w_diff_n6,
        },
        "total_positive_checks": n4_total + n5_total + n6_total,
        "total_positive_passed": n4_passed + n5_passed + n6_passed,
        "elapsed_s": round(time.time() - t0, 2),
        "records": records,
        "negative_controls": neg_controls,
    }
    if args.write_json:
        OUT_JSON.parent.mkdir(parents=True, exist_ok=True)
        OUT_JSON.write_text(json.dumps(summary, indent=2) + "\n")
    elif OUT_JSON.is_file():
        archived = json.loads(OUT_JSON.read_text())
        if archived.get("total_positive_passed") != summary["total_positive_passed"]:
            raise SystemExit("Archived pauli_bridge_check.json positive count mismatch")
        if archived.get("n5_odd_untwisted_negative_controls", {}).get("rejected_as_expected") != len(neg_controls):
            raise SystemExit("Archived pauli_bridge_check.json negative control count mismatch")

    print("\n=== LITERAL-PAULI TRACE BRIDGE SUMMARY ===")
    print(f"  n=4 even dense (256x256, 4 seams):    {n4_passed}/{n4_total} strictly inside  (max |dZ|={max_z_diff_n4:.3e}, max |dW|={max_w_diff_n4:.3e})")
    print(f"  n=5 odd Mobius dense (1024x1024, 4s): {n5_passed}/{n5_total} strictly inside  (max |dZ|={max_z_diff_n5:.3e}, max |dW|={max_w_diff_n5:.3e})")
    print(f"  n=5 odd untwisted neg-control:        {len(neg_controls)}/{len(neg_controls)} rejected outside RP box (min edge gap={summary['n5_odd_untwisted_negative_controls']['min_Z_gap_outside']:.3e})")
    print(f"  n=6 even S^z-block (4096x4096, rotI): {n6_passed}/{n6_total} strictly inside  (max |dZ|={max_z_diff_n6:.3e}, max |dW|={max_w_diff_n6:.3e})")
    print(f"  TOTAL POSITIVE CHECKS:                {n4_passed+n5_passed+n6_passed}/{n4_total+n5_total+n6_total} PASS in {summary['elapsed_s']}s")
    if args.write_json:
        print(f"  Saved: {OUT_JSON}")
    else:
        print("  Mode: strictly read-only (no files written; pass --write-json to refresh JSON)")


if __name__ == "__main__":
    main()
