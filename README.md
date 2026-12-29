# Hilbert's (1900) Sixth Problem: Reversible 3D Hard Spheres Yield Small-Variation Planar Euler Shocks

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/GQHGZ.NHFRC  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25747536  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25736537

## Abstract

We derive compressible Euler flows with shocks from deterministic three-dimensional Newtonian hard spheres in the planar regime, separately even in v₂ and v₃, of small variation near a constant state. In a doubly-exponentially coupled Boltzmann–Grad and vanishing Knudsen number limit, random grand-canonical initial configurations produce entropy solutions of the one-dimensional full compressible Euler equations. These limiting flows capture shocks forming from smooth compressions, interacting shocks and contact discontinuities, localized Riemann problems, and periodic wrap-around shock collisions. For perturbations supported in [−R, R] of fixed small L∞ + TV and weighted kinetic size δ₀, the limit holds on periodic boxes T³_L whenever L ≥ C_*(T + R + 1), for fixed T, L or for slowly growing T, L inside the scaling window with T^(3/4) ε^(1/4) + ℓ → 0 (ℓ = 0 in the unmollified case) for fixed-time volume-normalized observables. On the fixed unit torus T³, it holds up to any finite horizon T provided the initial equilibrium deviation, total variation, and kinetic norms for non-equilibrium data are at most δ₀ / (C_*(1 + T)). We handle local Maxwellian traces M_{φ_ℓ * U₀} (with U₀ spatially mollified at scale ℓ ∈ [ℓ₀ ε, 1], ℓ → 0, or unmollified M_{U₀} for fixed U₀ ∈ W^(1,∞) with gradient-to-TV scale r entering the scaling window) and nonnegative non-equilibrium data F₀ ≥ 0 spatially mollified at scale ℓ ∈ [ℓ₀ ε, 1] (ℓ → 0) with F₀ − μ small in H_(3ϱ/2)-BV and in the pointwise Gaussian norm e^(q|v − ū e₁|²) (q ∈ (1/(4θ̄), 1/(4θ̄) + min(3ϱ/2, 1/(4θ̄)))). In each case, we prove propagation of chaos across shocks and fixed-time convergence in probability of the untruncated empirical fluid fields against bounded measurable test functions. Even though the microscopic dynamics are time-reversible, on fixed periodic spacetime domains [0, T] × Ω_x (Ω_x = T¹_L or T¹) both the distributional entropy balance (tested against C¹_c([0, T) × Ω_x)) and a regularized collision dissipation recover the exact Euler shock entropy measure plus a time-zero relaxation atom, with no extra defect measure. Both observables are evaluated on a spike-immune (height-truncated or mesoscopically coarse-grained) transversely averaged one-particle density, using explicit regularization scales for the height-truncated density under a uniform Gaussian lower bound on the initial trace, and data-dependent diagonal scales (including a separate smoothing scale for the coarse-grained density) with subordinate sphere diameter for general nonnegative data or coarse-graining. Our proof bridges the long-time hard-sphere theorem of Deng, Hani, and Ma (2025) on T³ and the whole-line small-BV Boltzmann-to-Euler theory of Chen and Kim (2026) through a finite-time planar periodic Boltzmann theory with pointwise Gaussian bounds.

## Lean 4 verification

Lean 4 and nanoda checked the 11 proofs compared by Comparator against their stated Lean declarations. Five are direct and six are conditional. The formalization is partial. Theorem 1.5 uses results of Chen and Kim. Theorems 1.1 and 1.3 also use inputs from Deng, Hani and Ma. The estimates require a pointwise Gaussian bound for non-equilibrium data and a different derivative condition for unmollified Maxwellian data. Some steps of this paper’s own proof for Theorem 1.4 remain hypotheses. The complete entropy result remains open in Lean. The proofs use no custom axioms.

Lean 4 source: https://github.com/david44hello/paper_hard_spheres_euler_shocks/tree/main/lean

To repeat the checks, see [the instructions for `lake comparator`](lean/README.md#how-to-verify).

## Contents

- `paper/hard_spheres_euler_shocks_v2.pdf`: the paper (v2, 54 pages).
- `paper/hard_spheres_euler_shocks_v2.tex`: its LaTeX source.
- `paper/fig1_phase_diagram.pdf, paper/fig2_cone_gluing.pdf, paper/fig3_shock_entropy.pdf`: the figures.
- `lean/`: the Lean 4 formalization, statements, assumptions, reading guide ([`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md)), and verification instructions ([`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`: repository rights and third-party license notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`), new Lean work (`lean/`), and documentation are copyright (C) Dave Goel 2026–now. All rights reserved. Material adapted from Google DeepMind’s Formal Papers retains its Apache License 2.0 terms. See [`LICENSE`](LICENSE), [`NOTICE`](NOTICE), and [`lean/licenses/Apache-2.0.txt`](lean/licenses/Apache-2.0.txt).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:18:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 09:45:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982144** (`2026-12-29 10:04:39 UTC`)
- **`lean_v2`** — [`timestamps/lean_v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/lean_v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_hard_spheres_euler_shocks/blob/main/timestamps/lean_v2/SHA256SUMS.txt) (41 files under `lean/`) | RFC 3161 (DigiCert): `2026-12-29 19:39:51 UTC` (verified) | Bitcoin (OpenTimestamps): Submitted `2026-12-29 19:39 UTC` (pending Bitcoin confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
