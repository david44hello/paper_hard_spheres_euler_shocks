# Reading the Lean proofs

Start with [the eleven statements](RegistryChallenge.lean) and [the claim map](CLAIM_MAP.tsv). The theorem numbers refer to version 2. The proofs use the [definitions](HardSphereEuler/Defs.lean) and [outside inputs](HardSphereEuler/ExternalInputs.lean). The [index](HardSphereEuler/Paper/Statements.lean) lists all 59 exported declarations.

## From the whole line to the periodic problem

1. [Exterior decay](HardSphereEuler/Proofs/ExteriorDecay.lean) proves Lemma 3.1 and Corollary 3.2. The exterior estimate controls a perturbation outside an expanding interval. The interior estimate compares solutions whose initial values agree on an interval.
2. [The Gaussian estimates](HardSphereEuler/Proofs/NonEqUpgrade.lean) give the outer bound in Proposition 3.3 and the gradient estimate with pointwise initial control. The proof uses the supplied whole-line theory. The separate intermediate norm estimate in the paper is outside the comparison. For Theorem 1.5(i), the three cases are smoothing a macroscopic state before forming its Maxwellian, smoothing a kinetic density, and using an exact Maxwellian.
3. [The periodic slab](HardSphereEuler/Proofs/PeriodicSlab.lean) gives the contraction in Theorem 4.1 under an exterior estimate and nonnegativity in Proposition 4.2. The summability estimate holds almost everywhere at each time. The stronger assertion of absolute convergence in a weighted essential-supremum norm on strips is outside the compared statement.
4. [The gluing argument](HardSphereEuler/Proofs/GaussLowerAndGluing.lean) proves the unshifted Gaussian estimate of Lemma 4.3 and the unit-torus results in Theorem 4.4. The [periodic Euler lemmas](HardSphereEuler/Proofs/V2BridgeHelpers.lean) prove uniqueness among small periodic states that agree locally with the supplied whole-line evolution on intervals of dependence after each restart. The definition includes the initial trace and time continuity. It does not separately express the weak Euler equations or entropy inequality.
5. In that same gluing file, `thm_kinetic_bridge` combines the three data cases on each of the two domains for Theorem 1.5. At zero smoothing width the proof derives the required kinetic smallness from the smallness and bounded variation of the state. This deterministic step needs no bound on its derivatives.

## From correlations to fluid fields

The main estimates appear in [Theorem 1.1](HardSphereEuler/Proofs/MainTheoremsLargeBox.lean) and [Theorem 1.3](HardSphereEuler/Proofs/MainTheoremsUnitTorus.lean). They use both outside inputs described below.

- For general data, the Gaussian bound on the chosen representative is pointwise. For the exact Maxwellian in these two theorems, each component of the initial state is differentiable everywhere. The sum of the absolute derivatives is bounded by the smallness threshold divided by the fixed scale r. The threshold is δ₀ for the large box and δ₀ divided by C∗(1 + T) for the unit torus. The paper uses the essential bound on the weak derivative with total variation in the numerator. A profile with a corner can meet the paper’s condition. A smooth profile may have total variation much smaller than the threshold. Neither condition implies the other in general.
- [The microscopic estimates](HardSphereEuler/Proofs/MainBridgeCore.lean) retain the exclusion of overlapping particles in the Boltzmann product for orders up to the absolute logarithm of the sphere diameter. [The physical product comparison](HardSphereEuler/Proofs/ProductAndTransverse.lean) removes this exclusion for a fixed order and compares with the Euler Maxwellian plus the initial layer. The sharp exclusion estimate assumes a spatial density bound of two. For a general bound R at least one the scaled estimate includes a factor R raised to the particle order.
- The physical product uses unit coordinates and a factor of mean mass for each particle. This gives the error divided by the box volume to the power of the particle order. In the transverse moment estimate only the two transverse coordinates are averaged. The integral over the longitudinal interval keeps the length factor. For fixed length the unnormalized consequences follow by restoring the corresponding volume factors.
- [The moment estimates](HardSphereEuler/Proofs/ProductAndMomentBounds.lean) and [phase-space estimates](HardSphereEuler/Proofs/MainTheoremsHelpers.lean) control integrals of the velocity distributions. The variance bounds include integrability of the squared errors. The resulting probability estimate uses an Euler target. In the large-box statement a common bound of one on the test functions makes the estimate uniform. The suprema in (1.20) are over probabilities.
- [The two scaling lemmas](HardSphereEuler/Proofs/MainTheorems.lean) give convergence to zero of the numerical upper bounds for products with the layer, products away from the initial time, physical moments and the Euler probability estimate. For each fixed order the logarithmic range eventually includes that order. Combine these limits with the quantitative inequalities. The large-box result permits the slowly growing intervals of Remark 1.2. The unit-torus result fixes the horizon.

## Outside inputs

[Chen and Kim](https://arxiv.org/abs/2612.37304v1) supply whole-line Boltzmann estimates and the Euler solution map through `CK2026WholeLine`. The inputs include Theorems 2.1 and 2.2, the prepared data estimates of Theorem 10.3 and the averaging estimates of Supplementary Theorems 2.5 and 2.6. Constants may depend on these inputs.

For the initial layer, Lemma 12.1 and (12.2) give a common map of the local state and microscopic data. The Lean hypothesis uses one measurable velocity representative of the output for the same local input, including a consistent extension outside the admissible range. This lets the proof compare truncated and periodic data at two positions with identical velocity profiles. The estimate after (2.44) allows the use of the raw layer for the smoothed kinetic evolution. The layer vanishes for Maxwellian data and decays exponentially for general data.

[Deng, Hani and Ma](https://arxiv.org/abs/2503.01800v1) supply the microscopic assumptions in `DHM2025Input`. These include the grand-canonical correlation law, first and second moment identities, measurability, conservation and the Boltzmann–Grad estimate of Theorem 1. The conclusions concern data satisfying these assumptions. The proof library does not build the hard-sphere flow.

## What remains of the entropy argument

[Entropy transfer](HardSphereEuler/Proofs/EntropyTransfer.lean) uses further whole-line results from Chen and Kim in `CK2026EntropyTheory`. For Corollary 4.5(ii) the unit-torus pairing uses periodic continuously differentiable tests, supplied estimates and the family prepared by kinetic convolution. Extending this result to all continuous tests and both preparations remains open here. The local distributional identity for periodic Euler states does not construct the global production measure.

[Theorem 1.4 components](HardSphereEuler/Proofs/MicroEntropy.lean) bound entropy and flux errors in terms of weighted distance, estimate regularized dissipation under Gaussian and proximity bounds, and derive a measure conclusion under convergence and level-set hypotheses. They leave steps of this paper’s own proof open. These include deriving the required convergence for the microscopic densities, the diagonal choice of scales when densities can vanish, and assembling the limiting measure with its initial-time contribution. The projected empirical entropy balance of Proposition 5.3(ii) is also outside the proof.

## Reading the checks

Lean checks the solution proofs. Comparator compares the eleven challenge declarations with the solution. The independent nanoda check uses exported proof terms. Matching a mathematical assertion in the paper to these declarations requires reading their definitions and hypotheses.

The comments introduce the results. Short descriptions, including file headings, may omit hypotheses. The Lean statement below each comment gives the exact assumptions and conclusion.

The [collision geometry](HardSphereEuler/External/BoltzmannCollision.lean) adapts work by the [Google DeepMind Formal Papers contributors](https://github.com/google-deepmind/formal-papers). See [NOTICE](../NOTICE) for the changes and [the Apache License](licenses/Apache-2.0.txt) for the terms.
