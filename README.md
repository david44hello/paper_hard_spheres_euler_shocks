# Hilbert's (1900) Sixth Problem Past Shock Formation: Reversible Hard Spheres Yield Planar Euler Shocks of Small Variation

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/GQHGZ.NHFRC  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25736539  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25736537

## Abstract

Hilbert's sixth problem asks for the laws of gas dynamics from the mechanics of colliding particles. For compressible gases, the derivation of Deng, Hani and Ma (2025) from Newtonian hard spheres holds as long as the Euler flow is smooth, before the first shock forms. We carry it past shock formation, for planar flows near a constant state with small total variation. From deterministic hard spheres in three dimensions with random initial data, in a joint Boltzmann–Grad and small Knudsen number limit, we obtain entropy solutions of the one-dimensional full compressible Euler equations, including shocks that form from smooth compressions, interacting shocks and contact discontinuities, and localized Riemann problems. The result holds at a fixed small variation on periodic boxes whose side grows in proportion to the time $T$, and on the unit torus up to any finite $T$ if the variation is at most a small constant divided by $1+T$. We prove propagation of chaos across shocks for any fixed number of particles, and convergence in probability of the empirical mass, momentum and energy at each time. The particle dynamics is reversible in time. Nevertheless, on fixed boxes and time intervals the balance of the Boltzmann entropy of the truncated or coarse-grained one-particle density converges, in the sense of distributions, to the entropy produced by the Euler shocks plus an atom at time zero from the relaxation of non-equilibrium data. The proof rests on two recent preprints, the long-time Boltzmann–Grad theorem of Deng, Hani and Ma on the torus and the Boltzmann-to-Euler theory of Chen and Kim (2026) on the whole line, where a perturbed constant state has infinite mass. We connect them by a periodic Boltzmann theory with pointwise Gaussian bounds.

## Contents

- `paper/hard_spheres_euler_shocks_v1.pdf`: the paper (v1, 48 pages).
- `paper/hard_spheres_euler_shocks_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 03:18:00 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982103** (`2026-12-29 04:13:27 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
