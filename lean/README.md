<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

This partial formalization compares 11 statements. Five are direct and six are conditional on results from the literature. Theorem 1.4 is incomplete. Its supporting lemmas take steps of this paper’s own proof as hypotheses. Theorems 1.1 and 1.3 use different initial data hypotheses from the paper.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The proofs follow Lean’s kernel rules | Passed |
| nanoda | An independent kernel checked the 11 compared proofs | Passed |
| Comparator | The solution matches the declarations in RegistryChallenge.lean | 11 of 11 matched |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_hard_spheres_euler_shocks/
<!-- LIVE-LINKS-END -->

# Hilbert's (1900) Sixth Problem: Reversible 3D Hard Spheres Yield Small-Variation Planar Euler Shocks

Theorem numbers as in version 2 of the paper.

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_hard_spheres_euler_shocks).

## What the proof covers

Theorem 1.5 gives deterministic estimates for the Boltzmann equation on large periodic boxes and the unit torus. The proof handles both preparations of Maxwellian data and the non-equilibrium case, given the stated whole-line theory of Chen and Kim.

For Theorems 1.1 and 1.3, Lean proves quantitative bounds on particle distributions, one-particle moments and probabilities of deviations from the Euler fields. These results also take the hard-sphere estimates and ensemble properties of Deng, Hani and Ma as inputs. The library does not construct the underlying particle dynamics. The Euler solution is specified by the supplied whole-line solution map and its local periodic extensions.

The initial data hypotheses differ in two ways.

- For general non-equilibrium data the initial Gaussian bound holds at every point in the Lean hypotheses. The paper gives an essential bound.
- For the exact unmollified Maxwellian trace, Lean requires differentiability everywhere and bounds derivatives by the smallness threshold divided by the scale. The paper allows bounded weak derivatives and uses total variation divided by that scale. The paper permits profiles with corners. Conversely, its bound on the derivative can be smaller than the bound in Lean. Neither condition implies the other in general.

The entropy estimates for Theorem 1.4 assume proximity and convergence bounds needed in the paper’s argument. The complete passage to the microscopic entropy production measure, including the treatment of zeros, and the projected empirical entropy balance of Proposition 5.3(ii) remain open in Lean.

## The eleven compared statements

| Paper | Result in Lean | Outside inputs |
| --- | --- | --- |
| Lemma 3.1 | Exterior Gaussian decay | None |
| Corollary 3.2 | Interior-cone localization | None |
| Proposition 3.3 | Gaussian estimates for non-equilibrium data | Chen–Kim |
| Theorem 1.5(i) | Whole-line bounds for three preparations | Chen–Kim |
| Proposition 4.2 | Nonnegativity of small signed solutions | None |
| Theorem 4.1 | Periodic-slab contraction given the exterior estimate | None beyond the stated hypotheses |
| Lemma 4.3 | Unshifted Gaussian bounds | None |
| Theorem 4.4 | Gluing and uniqueness in the local periodic class | Chen–Kim |
| Theorem 1.5(i)–(iii) | Kinetic estimates in both domains | Chen–Kim |
| Theorem 1.1 | Large-box estimates under the data hypotheses above | Chen–Kim and Deng–Hani–Ma |
| Theorem 1.3 | Unit-torus estimates under the data hypotheses above | Chen–Kim and Deng–Hani–Ma |

The 11 comparisons include a separate statement of Theorem 1.5(i). They are part of [59 exported declarations](HardSphereEuler/Paper/Statements.lean). The other 48 include two lemmas proving convergence of numerical upper bounds. The [reading guide](WHAT_TO_READ.md) explains how the quantitative estimates combine with these numerical limits and lists the outstanding steps. See the [claim map](CLAIM_MAP.tsv) for the individual hypotheses. The proof library uses no custom axioms.

## How to verify

Install [Lean with elan](https://lean-lang.org/install/) and Git. The [toolchain](lean-toolchain) and [manifest](lake-manifest.json) specify the Lean and Mathlib versions. From this folder, with Bash and Python 3 available, run

```bash
bash scripts/check.sh
```

The script builds [the solution](RegistrySolution.lean), runs [the axiom checks](PrintAxioms.lean) and invokes `lake --no-cache comparator --config=comparator.json`. The axiom report should cover 59 declarations and the comparison should end with `Your solution is okay!`. The 11 open proof bodies in [the challenge](RegistryChallenge.lean) specify what the solution must prove. The independent nanoda check is separate from this command.

## Rights

New Lean work and documentation are copyright (C) Dave Goel 2026–now. All rights reserved. Material adapted from Google DeepMind’s Formal Papers retains its Apache License 2.0 terms. See [LICENSE](../LICENSE), [NOTICE](../NOTICE) and [the Apache License](licenses/Apache-2.0.txt).
