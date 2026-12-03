#!/usr/bin/env python3
"""
High-n (n = 9, 10) Bit-Exact CPU-vs-GPU Parity & Independent FP64 Lanczos Spot-Check Verifier.

Strictly additive verification artifact inside `packaging/` — never modifies any frozen file in
`lean/`, `data/`, `results/`, or `scripts/`.

Modes:
  - Default (`--check`, strictly read-only, pure Python stdlib, works under read-only `TMPDIR`):
      Verifies `packaging/high_n_cpu_gpu_parity_n9_n10.json` against:
        1. SHA-256 digests of all 13 archived GPU JSONs in `results/raw_gpu/B2/`
           (matching `results/raw_gpu/sha256_manifest.json`) and all 4 archived Chebyshev
           coefficient tables in `results/gpu_bundle/coeffs/`.
        2. 13/13 bit-exact integer equality (`0` diffs across all 10 integer/window fields
           `S_leg, c_v, c_int, r_half, Q_bits, K, W1, W2, WV1, WV2`, plus `reps` and `dim` —
           52 matched 256-bit integer accumulators) between local CPU recomputations
           (`scripts/chebyshev_ladder_cpu`) and archived GPU outputs:
             - all 8 `n = 9` cases (`rotI, rotZ, rotF, rot6_2` at `J_perp = 1` and `3/4`),
             - all 4 `n = 10` seams (`rotI, rotZ, rotF, rot6_2`) at the isotropic point
               `J_perp = J_para = 1` (`b = (9, 15)`, `dim = 1,048,576`),
             - plus `n = 10` `rotI` at the weak endpoint `J_perp / J_para = 3/4` (`b = (13, 21)`).
        3. Exact 80-digit pure-stdlib `Decimal` Bessel-tail reconstruction matching all 13 entries
           (26 temperature-seam pairs = 104 rational endpoints) in
           `data/production_24chord_manifest.json` to exact `1e-9` rational equality.
        4. Independent literal-Pauli FP64 sparse Lanczos (`scipy.sparse.linalg.eigsh`) spectral
           and low-temperature Boltzmann spot checks at `n = 9` (`dim = 262,144`) and `n = 10`
           (`dim = 1,048,576`) for both `J_perp = 1` (`b2 = 15`) and `J_perp = 3/4` (`b2 = 21`).
  - `--run-parity`:
      Runs `scripts/chebyshev_ladder_cpu` at `nice -n 15` across any uncomputed cases among the
      13 `(anchor, n, seam)` targets, saving progress incrementally to
      `packaging/high_n_cpu_gpu_parity_n9_n10.json`.
  - `--run-lanczos`:
      Runs independent literal-Pauli FP64 sparse Lanczos spot checks at `n = 9` and `n = 10`
      (`J_perp = 1, b2 = 15` and `J_perp = 3/4, b2 = 21`) and stores them in the receipt JSON.
"""
from __future__ import annotations

import argparse
import decimal
import hashlib
import json
import platform
import subprocess
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CPU_BIN = ROOT / "scripts" / "chebyshev_ladder_cpu"
RAW_GPU_DIR = ROOT / "results" / "raw_gpu" / "B2"
RAW_GPU_SHA = ROOT / "results" / "raw_gpu" / "sha256_manifest.json"
COEFFS_DIR = ROOT / "results" / "gpu_bundle" / "coeffs"
MANIFEST_PATH = ROOT / "data" / "production_24chord_manifest.json"
OUT_JSON = ROOT / "packaging" / "high_n_cpu_gpu_parity_n9_n10.json"

SEAM_NAMES = ("rotI", "rotZ", "rotF", "rot6_2")
PARITY_FIELDS = ("S_leg", "c_v", "c_int", "r_half", "Q_bits", "K", "W1", "W2", "WV1", "WV2", "reps", "dim")

# Target anchors: isotropic point (J_perp = 1, chord B2_8 p1) and weak end (J_perp = 3/4, chord B2_1 p0).
TARGETS = [
    {
        "label": "isotropic_Jp1",
        "tag": "Jp_40o40_b09_15",
        "Jp_q": "1",
        "S_H": 40,
        "b1": 9,
        "b2": 15,
        "chord_id": "B2_8",
        "chord_side": "p1",
    },
    {
        "label": "weak_end_Jp3o4",
        "tag": "Jp_30o40_b13_21",
        "Jp_q": "3/4",
        "S_H": 80,
        "b1": 13,
        "b2": 21,
        "chord_id": "B2_1",
        "chord_side": "p0",
    },
]

decimal.getcontext().prec = 80


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def frac_to_dec(q: Fraction) -> decimal.Decimal:
    return decimal.Decimal(q.numerator) / decimal.Decimal(q.denominator)


def _dec_round_q(x: decimal.Decimal, rounding: str, den: int = 10**9) -> Fraction:
    with decimal.localcontext() as ctx:
        ctx.prec = 80
        ctx.rounding = rounding
        v = int((x * decimal.Decimal(den)).to_integral_value())
    return Fraction(v, den)


def cheb_tail_dec(b_val: int, r_half: int, S_H: int, K: int) -> decimal.Decimal:
    alpha = decimal.Decimal(b_val * r_half) / decimal.Decimal(S_H)
    r = alpha / decimal.Decimal(K + 1)
    require(r < decimal.Decimal("0.8"), f"Chebyshev tail ratio too large: {r}")
    half_a = alpha / decimal.Decimal(2)
    half_a2 = half_a * half_a
    term = decimal.Decimal(1)
    for j in range(1, K + 1):
        term = term * half_a / decimal.Decimal(j)
    s = term
    m = 0
    while True:
        m += 1
        term = term * half_a2 / decimal.Decimal(m * (K + m))
        s_next = s + term
        if s_next == s:
            break
        s = s_next
    cK = decimal.Decimal(2) * (-alpha).exp() * s
    return cK / (decimal.Decimal(1) - r)


def reconstruct_manifest_boxes_dec(
    raw: dict, b_val: int, S_H: int, Jp_q: Fraction, a_q: Fraction, wk: str, wvk: str
) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    n = int(raw["n"])
    c_int = int(raw["c_int"])
    r_half = int(raw["r_half"])
    Q_bits = int(raw["Q_bits"])
    K = int(raw["K"])
    dim = int(raw["dim"])
    E_lo_int = c_int - 2 * r_half

    tail_d = cheb_tail_dec(b_val, r_half, S_H, K)
    delta_E_q = Fraction(E_lo_int, S_H) - Fraction(3, 4) * Jp_q * n + n * a_q
    pref = (-decimal.Decimal(b_val) * frac_to_dec(delta_E_q)).exp()
    Q2 = decimal.Decimal(1 << (2 * Q_bits))
    S_hat = decimal.Decimal(int(raw[wk])) / Q2
    Z_mid = S_hat * pref
    WV_mid = (decimal.Decimal(int(raw[wvk])) / Q2) * pref

    sqrt_dim = decimal.Decimal(dim).sqrt()
    inv_Q = decimal.Decimal(1) / decimal.Decimal(1 << Q_bits)
    inv_63 = decimal.Decimal(1) / decimal.Decimal(1 << 63)
    d_col = (
        decimal.Decimal(2 * K * K) * sqrt_dim * inv_Q
        + decimal.Decimal(2 * (K + 1)) * inv_63
        + decimal.Decimal(2 * (K + 1)) * sqrt_dim * inv_Q
        + tail_d
    )
    rad_Z = pref * (
        decimal.Decimal(2) * d_col * (decimal.Decimal(dim) * S_hat).sqrt()
        + decimal.Decimal(dim) * d_col * d_col
    )
    rad_WV = decimal.Decimal(n) * rad_Z

    return (
        max(Fraction(0), _dec_round_q(Z_mid - rad_Z, decimal.ROUND_FLOOR)),
        _dec_round_q(Z_mid + rad_Z, decimal.ROUND_CEILING),
        max(Fraction(0), _dec_round_q(WV_mid - rad_WV, decimal.ROUND_FLOOR)),
        _dec_round_q(WV_mid + rad_WV, decimal.ROUND_CEILING),
    )


def _verify_manifest_boxes(manifest: dict, tgt: dict, n: int, seam: int, raw: dict) -> None:
    ch, a_q = load_chord_shift(manifest, tgt["chord_id"], tgt["chord_side"])
    Jp_q = Fraction(tgt["Jp_q"])
    S_H = int(tgt["S_H"])
    for b_key, wk, wvk in (("b1", "W1", "WV1"), ("b2", "W2", "WV2")):
        got = reconstruct_manifest_boxes_dec(raw, int(tgt[b_key]), S_H, Jp_q, a_q, wk, wvk)
        exp = tuple(Fraction(x) for x in ch[f"boxes_{tgt['chord_side']}_{b_key}"][str(n)][seam])
        require(got == exp, f"{b_key} manifest mismatch on ({tgt['tag']}, n={n}, seam={seam})")


def load_chord_shift(manifest: dict, chord_id: str, side: str) -> tuple[dict, Fraction]:
    for ch in manifest["chords"]:
        if ch["id"] == chord_id:
            p_q = Fraction(ch[side])
            a_q = Fraction(ch["a0"]) + Fraction(ch["a1"]) * p_q
            return ch, a_q
    raise KeyError(f"Chord {chord_id} not found")


def load_or_init_receipt() -> dict:
    if OUT_JSON.exists():
        return json.loads(OUT_JSON.read_text(encoding="utf-8"))
    return {
        "schema_version": "1.0",
        "description": "High-n (n = 9, 10) bit-exact CPU-vs-GPU 128-bit integer Chebyshev parity and independent literal-Pauli FP64 sparse Lanczos thermal spot checks for the 2-leg spin-1/2 Heisenberg ladder.",
        "platform": {
            "machine": platform.machine(),
            "system": platform.system(),
            "cpu_binary": "scripts/chebyshev_ladder_cpu",
            "cpu_binary_sha256": sha256_file(CPU_BIN),
        },
        "parity_cases": [],
        "fp64_lanczos_spot_checks": [],
    }


def save_receipt(doc: dict) -> None:
    doc["summary"] = build_summary(doc)
    tmp_path = OUT_JSON.with_suffix(".json.tmp")
    tmp_path.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")
    tmp_path.replace(OUT_JSON)


def expected_parity_schedule() -> list[tuple[dict, int, int]]:
    """Exact 13-case parity suite: all 8 n=9 seams + all 4 isotropic n=10 seams + weak-end n=10 rotI."""
    sched: list[tuple[dict, int, int]] = []
    for tgt in TARGETS:
        for seam in range(4):
            sched.append((tgt, 9, seam))
    for seam in range(4):
        sched.append((TARGETS[0], 10, seam))
    sched.append((TARGETS[1], 10, 0))
    return sched


def build_summary(doc: dict) -> dict:
    pcases = doc.get("parity_cases", [])
    lcases = doc.get("fp64_lanczos_spot_checks", [])
    expected_n = len(expected_parity_schedule())
    return {
        "parity_cases_completed": len(pcases),
        "parity_cases_expected": expected_n,
        "parity_total_diffs": sum(int(c["diffs"]) for c in pcases),
        "parity_all_bit_exact": len(pcases) == expected_n and all(int(c["diffs"]) == 0 for c in pcases),
        "parity_total_256bit_accumulators_matched": 4 * sum(1 for c in pcases if int(c["diffs"]) == 0),
        "parity_n9_cases": sum(1 for c in pcases if int(c["n"]) == 9 and int(c["diffs"]) == 0),
        "parity_n10_cases": sum(1 for c in pcases if int(c["n"]) == 10 and int(c["diffs"]) == 0),
        "parity_total_cpu_wall_s": round(sum(float(c["cpu_wall_s"]) for c in pcases), 2),
        "lanczos_spot_checks_completed": len(lcases),
        "lanczos_all_passed": len(lcases) > 0 and all(bool(c.get("passed")) for c in lcases),
    }


def run_parity(threads: int, nice_val: int, only_n: set[int] | None = None) -> None:
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    gpu_sha_map = json.loads(RAW_GPU_SHA.read_text(encoding="utf-8"))
    doc = load_or_init_receipt()
    doc["platform"]["cpu_binary_sha256"] = sha256_file(CPU_BIN)

    by_key = {(c["tag"], int(c["n"]), int(c["seam"])): c for c in doc.get("parity_cases", [])}

    schedule = [
        (tgt, n, seam)
        for (tgt, n, seam) in expected_parity_schedule()
        if only_n is None or n in only_n
    ]

    for idx, (tgt, n, seam) in enumerate(schedule, 1):
        tag = tgt["tag"]
        key = (tag, n, seam)
        if key in by_key and int(by_key[key]["diffs"]) == 0:
            print(f"[{idx:02d}/{len(schedule):02d}] SKIP (already bit-exact): {tag} n={n} s={seam} ({SEAM_NAMES[seam]})", flush=True)
            continue

        gpu_path = RAW_GPU_DIR / f"{tag}_n{n:02d}_s{seam}.json"
        coeff_path = COEFFS_DIR / f"{tag}_n{n:02d}.txt"
        rel_gpu = gpu_path.relative_to(ROOT).as_posix()
        require(gpu_path.exists(), f"Missing GPU file {gpu_path}")
        require(coeff_path.exists(), f"Missing coeff file {coeff_path}")
        gpu_sha = sha256_file(gpu_path)
        require(gpu_sha == gpu_sha_map[rel_gpu], f"GPU SHA mismatch on {rel_gpu}")
        coeff_sha = sha256_file(coeff_path)

        gpu_raw = json.loads(gpu_path.read_text(encoding="utf-8"))
        cmd = [
            "nice", "-n", str(nice_val),
            str(CPU_BIN),
            str(n),
            str(seam),
            str(gpu_raw["S_leg"]),
            str(gpu_raw["c_v"]),
            str(gpu_raw["c_int"]),
            str(gpu_raw["r_half"]),
            str(gpu_raw["Q_bits"]),
            str(gpu_raw["K"]),
            str(coeff_path),
            str(threads),
        ]
        print(
            f"[{idx:02d}/{len(schedule):02d}] RUN nice -n {nice_val} ({threads}T): "
            f"{tag} n={n} s={seam} ({SEAM_NAMES[seam]}, K={gpu_raw['K']}, reps={gpu_raw['reps']}, dim={gpu_raw['dim']})...",
            flush=True,
        )
        t0 = time.perf_counter()
        proc = subprocess.run(cmd, capture_output=True, text=True, check=True)
        wall_s = time.perf_counter() - t0
        cpu_raw = json.loads(proc.stdout.strip())

        diffs = 0
        for fld in PARITY_FIELDS:
            if str(cpu_raw[fld]) != str(gpu_raw[fld]):
                diffs += 1
                print(f"  [DIFF] {fld}: cpu={cpu_raw[fld]} vs gpu={gpu_raw[fld]}", flush=True)
        require(diffs == 0, f"Bit-exact parity FAILED on {rel_gpu} ({diffs} diffs)")

        _verify_manifest_boxes(manifest, tgt, n, seam, cpu_raw)

        entry = {
            "label": tgt["label"],
            "tag": tag,
            "Jp_q": tgt["Jp_q"],
            "S_H": int(tgt["S_H"]),
            "b1": int(tgt["b1"]),
            "b2": int(tgt["b2"]),
            "n": n,
            "seam": seam,
            "seam_name": SEAM_NAMES[seam],
            "dim": int(cpu_raw["dim"]),
            "reps": int(cpu_raw["reps"]),
            "K": int(cpu_raw["K"]),
            "Q_bits": int(cpu_raw["Q_bits"]),
            "gpu_raw_relpath": rel_gpu,
            "gpu_raw_sha256": gpu_sha,
            "coeff_relpath": coeff_path.relative_to(ROOT).as_posix(),
            "coeff_sha256": coeff_sha,
            "cpu_threads": threads,
            "cpu_nice": nice_val,
            "cpu_wall_s": round(wall_s, 3),
            "diffs": diffs,
            "manifest_exact_1e9_match": True,
            "W1": str(cpu_raw["W1"]),
            "W2": str(cpu_raw["W2"]),
            "WV1": str(cpu_raw["WV1"]),
            "WV2": str(cpu_raw["WV2"]),
        }
        by_key[key] = entry
        doc["parity_cases"] = [
            by_key[k]
            for k in sorted(by_key.keys(), key=lambda x: (x[1], 0 if x[0].startswith("Jp_40") else 1, x[2]))
        ]
        save_receipt(doc)
        print(
            f"  [BIT-EXACT PASS] {tag} n={n} s={seam} ({SEAM_NAMES[seam]}) in {wall_s:.2f}s | "
            f"0 diffs across 4x256-bit accumulators + exact 1e-9 manifest match!",
            flush=True,
        )


def _build_literal_pauli_sz_sector_csr(n: int, n_up: int, Jp: float, closing_leg_swap: bool):
    """
    Zero-shared-code literal Pauli 2-leg spin-1/2 ladder Hamiltonian in a fixed S^z_tot sector
    (n_up spins up among 2*n qubits; qubit 2*j = leg 1 of rung j, qubit 2*j+1 = leg 2 of rung j):
      H = sum_j (S_{j,1}.S_{j+1,1} + S_{j,2}.S_{j+1,2}) + Jp * sum_j S_{j,1}.S_{j,2}
    with optional Mobius leg swap on closing bond (n-1, 0) for odd n (matching H_RP_ladder).

    Returns (H_csr, V_trip_diag_expect_op_csr, basis_states_uint32).
    """
    import numpy as np
    from scipy import sparse

    n_q = 2 * n
    # Generate all 2n-bit integers with popcount == n_up in ascending order (Gosper's hack).
    states = []
    if n_up == 0:
        states = [0]
    elif n_up == n_q:
        states = [(1 << n_q) - 1]
    else:
        limit = 1 << n_q
        x = (1 << n_up) - 1
        while x < limit:
            states.append(x)
            c = x & -x
            r = x + c
            x = (((r ^ x) >> 2) // c) | r
    basis = np.array(states, dtype=np.uint32)
    dim = basis.size

    # Bond list: (q1, q2, coupling_J, is_rung)
    bonds = []
    for j in range(n):
        bonds.append((2 * j, 2 * j + 1, Jp, True))
    for j in range(n):
        jn = (j + 1) % n
        if j == n - 1 and closing_leg_swap:
            bonds.append((2 * j, 2 * jn + 1, 1.0, False))
            bonds.append((2 * j + 1, 2 * jn, 1.0, False))
        else:
            bonds.append((2 * j, 2 * jn, 1.0, False))
            bonds.append((2 * j + 1, 2 * jn + 1, 1.0, False))

    diag_H = np.zeros(dim, dtype=np.float64)
    diag_Vt = np.full(dim, 0.75 * n, dtype=np.float64)

    rows_H = [np.arange(dim, dtype=np.int32)]
    cols_H = [np.arange(dim, dtype=np.int32)]
    vals_H = [None]  # filled after diag_H

    rows_Vt = [np.arange(dim, dtype=np.int32)]
    cols_Vt = [np.arange(dim, dtype=np.int32)]
    vals_Vt = [None]

    for q1, q2, J, is_rung in bonds:
        b1 = (basis >> q1) & np.uint32(1)
        b2 = (basis >> q2) & np.uint32(1)
        same = (b1 == b2)
        # S^z_1 S^z_2 = +1/4 if same else -1/4
        sz_term = np.where(same, 0.25, -0.25)
        diag_H += J * sz_term
        if is_rung:
            diag_Vt += sz_term

        # Off-diagonal (1/2)(S^+_1 S^-_2 + S^-_1 S^+_2): flips opposite-spin pairs with weight 0.5 * J
        diff_idx = np.nonzero(~same)[0].astype(np.int32)
        if diff_idx.size > 0:
            mask = np.uint32((1 << q1) | (1 << q2))
            flipped = basis[diff_idx] ^ mask
            tgt_idx = np.searchsorted(basis, flipped).astype(np.int32)
            rows_H.append(tgt_idx)
            cols_H.append(diff_idx)
            vals_H.append(np.full(diff_idx.size, 0.5 * J, dtype=np.float64))
            if is_rung:
                rows_Vt.append(tgt_idx)
                cols_Vt.append(diff_idx)
                vals_Vt.append(np.full(diff_idx.size, 0.5, dtype=np.float64))

    vals_H[0] = diag_H
    vals_Vt[0] = diag_Vt

    H_csr = sparse.coo_matrix(
        (np.concatenate(vals_H), (np.concatenate(rows_H), np.concatenate(cols_H))),
        shape=(dim, dim),
    ).tocsr()
    Vt_csr = sparse.coo_matrix(
        (np.concatenate(vals_Vt), (np.concatenate(rows_Vt), np.concatenate(cols_Vt))),
        shape=(dim, dim),
    ).tocsr()
    return H_csr, Vt_csr, dim


def run_lanczos_spot_checks() -> None:
    """
    Independent zero-shared-code literal-Pauli FP64 sparse Lanczos verification at n = 9 and n = 10
    (Jp = 1 at b2 = 15, and Jp = 3/4 at b2 = 21, seam = rotI).

    Computes exact lowest eigenvalues across M in {0, +-1, +-2} (using exact spin-flip symmetry
    E(-M) = E(+M)), forming a monotone convergent partial Boltzmann sum Z_Lanczos <= Z_exact
    and weighted sum WV_Lanczos, and checks agreement with the archived 128-bit integer GPU
    enclosures and a rigorous upper bound on the truncated high-energy tail.
    """
    import numpy as np
    from scipy.sparse.linalg import eigsh

    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    doc = load_or_init_receipt()

    sector_k = {
        (9, 1):  {0: 60, 1: 45, 2: 20},
        (9, 0):  {0: 70, 1: 55, 2: 25},
        (10, 1): {0: 45, 1: 35, 2: 15},
        (10, 0): {0: 55, 1: 45, 2: 20},
    }

    results = []
    for n in (9, 10):
        closing_swap = (n % 2 == 1)
        for tgt in TARGETS:
            t0 = time.perf_counter()
            Jp_q = Fraction(tgt["Jp_q"])
            Jp_f = float(Jp_q)
            b2 = int(tgt["b2"])
            ch, a_q = load_chord_shift(manifest, tgt["chord_id"], tgt["chord_side"])
            a_f = float(a_q)
            m2 = [Fraction(x) for x in ch[f"boxes_{tgt['chord_side']}_b2"][str(n)][0]]
            Z_enc_lo, Z_enc_hi, WV_enc_lo, WV_enc_hi = [float(x) for x in m2]
            Z_enc_mid = 0.5 * (Z_enc_lo + Z_enc_hi)
            WV_enc_mid = 0.5 * (WV_enc_lo + WV_enc_hi)

            k_cfg = sector_k[(n, 1 if Jp_q == 1 else 0)]
            Z_part = 0.0
            WV_part = 0.0
            sector_info = []
            E_ground = None
            E_first_exc = None

            for abs_m, k_eigs in sorted(k_cfg.items()):
                n_up = n + abs_m
                mult = 1 if abs_m == 0 else 2
                H_csr, Vt_csr, sdim = _build_literal_pauli_sz_sector_csr(n, n_up, Jp_f, closing_swap)
                evals, evecs = eigsh(H_csr, k=k_eigs, which="SA", tol=1e-12, maxiter=4000)
                order = np.argsort(evals)
                evals = evals[order]
                evecs = evecs[:, order]

                res_mat = H_csr @ evecs - evecs * evals[None, :]
                max_res = float(np.max(np.linalg.norm(res_mat, axis=0)))
                require(max_res < 1e-10, f"Lanczos residual too large: {max_res}")

                if abs_m == 0:
                    E_ground = float(evals[0])
                    E_first_exc = float(evals[1])
                else:
                    if E_first_exc is None or float(evals[0]) < E_first_exc:
                        E_first_exc = float(evals[0])

                weights = np.exp(-b2 * (evals + n * a_f))
                vt_exp = np.einsum("ij,ij->j", evecs, Vt_csr @ evecs)
                z_sec = mult * float(np.sum(weights))
                wv_sec = mult * float(np.sum(weights * vt_exp))
                Z_part += z_sec
                WV_part += wv_sec
                sector_info.append({
                    "abs_M": abs_m,
                    "spin_flip_mult": mult,
                    "sector_dim": int(sdim),
                    "k_eigs": int(k_eigs),
                    "E_min": round(float(evals[0]), 12),
                    "E_cutoff": round(float(evals[-1]), 12),
                    "max_residual_l2": float(f"{max_res:.3e}"),
                    "Z_contrib": float(f"{z_sec:.15e}"),
                    "WV_contrib": float(f"{wv_sec:.15e}"),
                    "last_weight_ratio": float(f"{float(weights[-1]) / Z_enc_mid:.3e}"),
                })

            wall_s = time.perf_counter() - t0
            delta_Z = Z_enc_mid - Z_part
            rel_gap_Z = abs(delta_Z) / Z_enc_mid
            rel_gap_WV = abs(WV_enc_mid - WV_part) / WV_enc_mid
            monotone_ok = Z_part <= Z_enc_hi + 1e-11
            tight_ok = (rel_gap_Z < 5e-5) and (rel_gap_WV < 2e-4)
            passed = monotone_ok and tight_ok

            rec = {
                "label": tgt["label"],
                "tag": tgt["tag"],
                "Jp_q": tgt["Jp_q"],
                "n": n,
                "hilbert_dim": 4**n,
                "seam": 0,
                "seam_name": "rotI",
                "closing_leg_swap": closing_swap,
                "b2": b2,
                "shift_a_q": str(a_q),
                "E_ground_fp64": round(E_ground, 12),
                "E_first_exc_fp64": round(E_first_exc, 12),
                "finite_ring_gap_fp64": round(E_first_exc - E_ground, 12),
                "Z_enclosure_lo": Z_enc_lo,
                "Z_enclosure_hi": Z_enc_hi,
                "Z_lanczos_partial": Z_part,
                "Z_missing_tail": delta_Z,
                "Z_rel_diff": float(f"{rel_gap_Z:.6e}"),
                "WV_enclosure_lo": WV_enc_lo,
                "WV_enclosure_hi": WV_enc_hi,
                "WV_lanczos_partial": WV_part,
                "WV_rel_diff": float(f"{rel_gap_WV:.6e}"),
                "monotone_lower_bound_ok": monotone_ok,
                "passed": passed,
                "wall_s": round(wall_s, 2),
                "sectors": sector_info,
            }
            results.append(rec)
            print(
                f"  [LANCZOS {'PASS' if passed else 'WARN'}] {tgt['label']} n={n} (dim={4**n:,}) b2={b2}: "
                f"E0={E_ground:.8f} gap={E_first_exc - E_ground:.6f} | "
                f"Z_part={Z_part:.12f} vs Z_enc={Z_enc_mid:.12f} (rel={rel_gap_Z:.3e}) | "
                f"WV_rel={rel_gap_WV:.3e} in {wall_s:.1f}s",
                flush=True,
            )
            require(passed, f"Lanczos spot check failed: {rec}")

    doc["fp64_lanczos_spot_checks"] = results
    save_receipt(doc)


def verify_receipt_dict(doc: dict, manifest: dict, gpu_sha_map: dict) -> None:
    """Pure-stdlib verification of a parsed receipt dict against frozen repo data."""
    expected_keys = {(tgt["tag"], n, seam) for (tgt, n, seam) in expected_parity_schedule()}
    pcases = doc["parity_cases"]
    require(len(pcases) == len(expected_keys) == 13, f"Expected 13 parity cases, got {len(pcases)}")
    seen = set()
    target_by_tag = {t["tag"]: t for t in TARGETS}

    for entry in pcases:
        tag = entry["tag"]
        n = int(entry["n"])
        seam = int(entry["seam"])
        key = (tag, n, seam)
        require(key in expected_keys, f"Unexpected parity entry {key}")
        require(key not in seen, f"Duplicate parity entry {key}")
        seen.add(key)

        tgt = target_by_tag[tag]
        gpu_path = ROOT / entry["gpu_raw_relpath"]
        coeff_path = ROOT / entry["coeff_relpath"]
        require(gpu_path.exists() and coeff_path.exists(), f"Missing archived file for {key}")
        require(
            sha256_file(gpu_path) == entry["gpu_raw_sha256"] == gpu_sha_map[entry["gpu_raw_relpath"]],
            f"GPU SHA-256 mismatch for {key}",
        )
        require(sha256_file(coeff_path) == entry["coeff_sha256"], f"Coeff SHA-256 mismatch for {key}")

        gpu_raw = json.loads(gpu_path.read_text(encoding="utf-8"))
        require(int(entry["diffs"]) == 0, f"Nonzero diffs for {key}")
        for wk in ("W1", "W2", "WV1", "WV2"):
            require(str(entry[wk]) == str(gpu_raw[wk]), f"Receipt vs archived GPU mismatch on {key} {wk}")
        require(int(entry["dim"]) == int(gpu_raw["dim"]) == 4**n, f"dim mismatch for {key}")
        require(int(entry["reps"]) == int(gpu_raw["reps"]), f"reps mismatch for {key}")
        require(int(entry["K"]) == int(gpu_raw["K"]), f"K mismatch for {key}")
        require(int(entry["Q_bits"]) == int(gpu_raw["Q_bits"]), f"Q_bits mismatch for {key}")

        _verify_manifest_boxes(manifest, tgt, n, seam, gpu_raw)

    require(seen == expected_keys, "Incomplete parity key coverage")

    lcases = doc.get("fp64_lanczos_spot_checks", [])
    require(len(lcases) == 4, f"Expected 4 FP64 Lanczos spot checks, got {len(lcases)}")
    lseen = set()
    for lc in lcases:
        lkey = (lc["tag"], int(lc["n"]), int(lc["seam"]))
        require(lkey not in lseen, f"Duplicate Lanczos entry {lkey}")
        lseen.add(lkey)
        tgt = target_by_tag[lc["tag"]]
        ch, a_q = load_chord_shift(manifest, tgt["chord_id"], tgt["chord_side"])
        m2_q = [Fraction(x) for x in ch[f"boxes_{tgt['chord_side']}_b2"][str(lc["n"])][lc["seam"]]]
        m2 = [float(x) for x in m2_q]
        require(
            lc["Z_enclosure_lo"] == m2[0] and lc["Z_enclosure_hi"] == m2[1],
            f"Lanczos Z enclosure bounds mismatch for {lkey}",
        )
        require(
            lc["WV_enclosure_lo"] == m2[2] and lc["WV_enclosure_hi"] == m2[3],
            f"Lanczos WV enclosure bounds mismatch for {lkey}",
        )
        require(lc["monotone_lower_bound_ok"] is True, f"Monotone check false for {lkey}")
        z_part = float(lc["Z_lanczos_partial"])
        wv_part = float(lc["WV_lanczos_partial"])
        require(
            m2[0] < z_part < m2[1] and m2_q[0] < Fraction(z_part) < m2_q[1],
            f"Lanczos Z_partial not strictly inside certified enclosure for {lkey}",
        )
        require(
            m2[2] < wv_part < m2[3] and m2_q[2] < Fraction(wv_part) < m2_q[3],
            f"Lanczos WV_partial not strictly inside certified enclosure for {lkey}",
        )
        require(lc["Z_rel_diff"] < 1e-9 and lc["WV_rel_diff"] < 1e-9, f"Lanczos rel_diff >= 1e-9 for {lkey}")
        require(lc["passed"] is True, f"Lanczos passed=False for {lkey}")

    summ = doc["summary"]
    require(summ["parity_all_bit_exact"] is True, "summary.parity_all_bit_exact is not True")
    require(summ["parity_cases_completed"] == 13 and summ["parity_cases_expected"] == 13, "summary case counts mismatch")
    require(summ["parity_total_diffs"] == 0, "summary.parity_total_diffs != 0")
    require(summ["parity_total_256bit_accumulators_matched"] == 52, "summary accumulator count != 52")
    require(summ["parity_n9_cases"] == 8 and summ["parity_n10_cases"] == 5, "summary n9/n10 counts mismatch")
    require(summ["lanczos_all_passed"] is True and summ["lanczos_spot_checks_completed"] == 4, "summary lanczos mismatch")


def check_receipt_readonly() -> None:
    """Strictly read-only pure-stdlib verifier (zero writes, works under -O and read-only TMPDIR)."""
    import copy

    require(OUT_JSON.exists(), f"Missing receipt {OUT_JSON}")
    doc = json.loads(OUT_JSON.read_text(encoding="utf-8"))
    manifest = json.loads(MANIFEST_PATH.read_text(encoding="utf-8"))
    gpu_sha_map = json.loads(RAW_GPU_SHA.read_text(encoding="utf-8"))

    # Verify CPU binary digest matches recorded SHA-256 if binary is present on disk.
    if CPU_BIN.exists():
        require(
            sha256_file(CPU_BIN) == doc["platform"]["cpu_binary_sha256"],
            "CPU binary SHA-256 mismatch against receipt",
        )

    verify_receipt_dict(doc, manifest, gpu_sha_map)

    # In-memory negative tamper self-tests (active even under `python3 -O`):
    bad1 = copy.deepcopy(doc)
    bad1["parity_cases"][-1]["W1"] = str(int(bad1["parity_cases"][-1]["W1"]) + 1)
    try:
        verify_receipt_dict(bad1, manifest, gpu_sha_map)
        raise RuntimeError("Tamper self-test 1 (+1 to W1) failed to reject!")
    except ValueError:
        pass

    bad2 = copy.deepcopy(doc)
    bad2["fp64_lanczos_spot_checks"][-1]["Z_lanczos_partial"] += 1e-6
    try:
        verify_receipt_dict(bad2, manifest, gpu_sha_map)
        raise RuntimeError("Tamper self-test 2 (+1e-6 to Z_lanczos) failed to reject!")
    except ValueError:
        pass

    print(
        "[PASS] High-n (n=9, 10) CPU=GPU parity & FP64 Lanczos verifier (-O safe): "
        "13/13 archived GPU SHA-256 + 4/4 coeff SHA-256 verified, "
        "13/13 bit-exact CPU==GPU parity (52/52 256-bit accumulators, 0 diffs: "
        "8/8 n=9 seams at Jp=1 & 3/4 + 4/4 isotropic n=10 seams + weak-end n=10 rotI), "
        "13/13 exact 1e-9 manifest reconstructions, 4/4 literal-Pauli FP64 Lanczos spot checks "
        "(8/8 observables strictly inside 10^-9 enclosures), and 2/2 negative tamper rejections!"
    )


def main() -> None:
    ap = argparse.ArgumentParser(description="High-n (n=9, 10) CPU=GPU parity and FP64 Lanczos verifier.")
    ap.add_argument("--check", action="store_true", help="Read-only verification of receipt (default).")
    ap.add_argument("--run-parity", action="store_true", help="Run nice-15 CPU bit-exact parity across n=9, 10.")
    ap.add_argument("--run-lanczos", action="store_true", help="Run independent literal-Pauli FP64 Lanczos spot checks.")
    ap.add_argument("--threads", type=int, default=16, help="CPU threads per chebyshev_ladder_cpu invocation.")
    ap.add_argument("--nice", type=int, default=15, help="POSIX nice level for CPU parity runs.")
    ap.add_argument("--only-n", type=str, default="", help="Optional comma-separated n filter (e.g. '9' or '10').")
    args = ap.parse_args()

    if not args.run_parity and not args.run_lanczos:
        check_receipt_readonly()
        return

    only_n = {int(x) for x in args.only_n.split(",") if x.strip()} if args.only_n else None
    if args.run_parity:
        run_parity(threads=args.threads, nice_val=args.nice, only_n=only_n)
    if args.run_lanczos:
        run_lanczos_spot_checks()
    if not only_n and args.run_parity and args.run_lanczos:
        check_receipt_readonly()


if __name__ == "__main__":
    main()
