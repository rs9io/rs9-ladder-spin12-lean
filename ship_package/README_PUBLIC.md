# Conditional Lean 4 Certification of Uniform Finite-Volume Spectral Gaps for the Periodic 2-Leg Spin-1/2 Heisenberg Ladder

- **Author:** Dale Richards-Smith, RS9 Systems ([rs9.com.au](https://rs9.com.au))
- **Contact:** `lab@rs9.com.au`
- **Target arXiv Categories:** `math-ph` (primary), `cond-mat.str-el` (cross-list)
- **Date:** December 4, 2026
- **Archival DOI:** `10.5281/zenodo.24793437` (Concept DOI: `10.5281/zenodo.24784705`, release `v1.1.0`)

## Overview

This public release kit packages the manuscript, pure-vector figures, deterministic arXiv submission archive, and SHA-256 manifest for `LadderSpin12` — a two-layer computer-assisted proof in Lean 4.36.0 (`56` `.lean` files, `23,349` lines, zero `sorry`, zero `admit`, zero `native_decide`, all `14` audited declarations strictly on `[propext, Classical.choice, Quot.sound]`, independently rechecked by `leanchecker --fresh`).

Conditional only on the 94 explicit typed positive-coupling finite-size thermal trace enclosures encapsulated in `LadderRayEnclosures` (zero custom axioms; zero external variational oracle), the formal proof establishes for the concrete textbook $2^{2L}\times 2^{2L}$ periodic 2-leg spin-1/2 Heisenberg ladder:

1. **Unbroken semi-infinite ray ($J_\perp / J_\parallel \in [3/4, +\infty)$):** unique ground state and uniform finite-volume periodic gap $\Delta_L(J_\perp, J_\parallel) > (\log 20 / 336)\, J_\parallel > 0.00891\, J_\parallel$ for all real $J_\parallel > 0$, $J_\perp \ge \frac{3}{4} J_\parallel$, and all even $L \ge 480$ (`ladder_semi_infinite_ray_phys_spectral_gap`), stitched continuously across 24 chords (48 half-chords, 768 affine polynomial filter rays) and 24 pure-kernel PSD 2-site reflection-positive MPS variational certificates via downward RP transfer `RP_downward_var`.
2. **Isotropic point ($J_\perp = J_\parallel = 1$):** unique ground state and uniform finite-volume periodic gap $\Delta_L(1, 1) > \log(20) / 60 > 0.04992$ for all even $L \ge 80$ (`isotropic_ladder_phys_spectral_gap`, chord `B2_8`).
3. **Unconditional decoupled endpoint anchor ($J_\parallel = 0, J_\perp > 0$):** unique ground state and exact gap $\Delta_L(J_\perp, 0) \ge J_\perp$ for all even $L \ge 4$ (`decoupled_ladder_phys_exact_gap`, requiring no `LadderRayEnclosures` premise).

## Package Contents (`ship_package/`)

- `manuscript.tex` & `manuscript.pdf` — Publication-ready LaTeX source and compiled PDF (`0` TeX warnings).
- `arxiv-submission.tar.gz` — Deterministic POSIX `ustar` archive (`manuscript.tex` + 4 vector PDF figures, zero extended attributes or AppleDouble files, verified by clean temporary unpack and `0`-warning rebuild).
- `figures/` — Four pure-vector PDF figures (plus 300-DPI PNG previews):
  - `fig1_ray_gap_and_chords.{pdf,png}`
  - `fig2_enclosures_and_crosschecks.{pdf,png}`
  - `fig3_mps_downward_rp_and_bonddim.{pdf,png}`
  - `fig4_scaling_and_compute_budget.{pdf,png}`
- `SHIP_MANIFEST.json` — Strict RFC-8259 JSON manifest recording exact byte lengths and SHA-256 digests for every payload file.

## Reproducible Mechanical Verification

From the repository root:

```bash
# Full 8-gate read-only verification (exact rational replay, 752-file SHA-256 & 1,920-box provenance,
# 51-file byte-exact Lean emission, Lake build, 14/14 axiom audit, 5/5 signature replay, leanchecker --fresh)
bash verify_all.sh

# Standalone read-only literal-Pauli (S = sigma/2) thermal trace bridge check at n = 4, 5, 6
# (108/108 positive + 12/12 odd-n negative controls; writes nothing unless passed --write-json)
python3 -B packaging/verify_pauli_trace_bridge.py

# Standalone read-only receipt check for high-n (n = 9, 10) bit-exact CPU=GPU parity (13/13 cases, 52/52 256-bit
# accumulators, 0 diffs) & literal-Pauli FP64 Lanczos spot checks (4/4 runs, 8/8 observables inside archived 10^-9-grid boxes;
# pass --run-parity / --run-lanczos to re-execute the local CPU computations; Sub-band B2 GPU runs used 4x RTX 4090 hardware)
python3 -B packaging/verify_high_n_cpu_gpu_parity.py --check

# Rebuild manuscript, deterministic arXiv tarball, hygiene scan, and SHA-256 manifest
# (uses exclusive canonical writer lock, staging directory, and rollback-protected promotion)
python3 -B packaging/build_ship_package.py

# Stamp a reserved Zenodo DOI cleanly with lock + rollback protection and verified rebuild
bash scripts/stamp_doi.sh 10.5281/zenodo.<ID>
```

> **Note on frozen Lean docstrings:** To preserve byte-exact continuity with the archived `leanchecker --fresh` audit (`audit/VERIFY_ALL_PASS.log`) and up-to-date Lake artifacts, `lean/` files are intentionally kept frozen untouched; all public release documents (`ship_package/` manuscript, figures, and this README) use the standard terminology "isotropic point ($J_\perp = J_\parallel$)" throughout.

## AI-Tooling Disclosure

Generative AI tools assisted with developing the Lean formalization, reviewing the implementation, and drafting and revising the text. All mathematical claims and numerical enclosures rest strictly on reproducible mechanical verification (`leanchecker --fresh`, standalone exact-rational replay, 60-digit Arb, dense Bloch, and literal-Pauli checks).
