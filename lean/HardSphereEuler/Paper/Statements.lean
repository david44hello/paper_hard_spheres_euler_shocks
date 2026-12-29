-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Witness
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.KernelAndBoost
public import HardSphereEuler.Proofs.CollFreqAndQBounds
public import HardSphereEuler.Proofs.CarlemanK
public import HardSphereEuler.Proofs.MildEquivAndVUnique
public import HardSphereEuler.Proofs.ExteriorDecay
public import HardSphereEuler.Proofs.NonEqUpgrade
public import HardSphereEuler.Proofs.PeriodicSlab
public import HardSphereEuler.Proofs.GaussLowerAndGluing
public import HardSphereEuler.Proofs.EntropyTransfer
public import HardSphereEuler.Proofs.MaxwellianEntropy
public import HardSphereEuler.Proofs.MicroBridgeAndMoments
public import HardSphereEuler.Proofs.ProductAndTransverse
public import HardSphereEuler.Proofs.MainTheorems
public import HardSphereEuler.Proofs.XLogXAndRH
public import HardSphereEuler.Proofs.MicroEntropy
public import HardSphereEuler.Proofs.V2BridgeHelpers

/-!
# Master Statement Index (`HardSphereEuler.Paper.Statements`)

Maps the **59 exported declarations** (including **11 compared theorems** in
`RegistryChallenge.lean` and `comparator.json`) of *Hilbert's (1900) Sixth Problem: Reversible
3D Hard Spheres Yield Small-Variation Planar Euler Shocks*
(**Version 2**, December 29, 2026, `doi:10.5281/zenodo.25747536`; concept DOI
`doi:10.5281/zenodo.25736537`) to their Lean 4 declarations. Theorem numbers as in version 2 of
the paper.

All 59 exported declarations are proved without open placeholders or custom axioms:
- **Section 2 (15 declarations, unconditional):** collision normalization, Galilean boost, gluing
  commutator, collision-frequency bounds, Carleman–Grad bounds (including v2 Part (ii)), bilinear
  collision bounds (including v2 3rd conjunct), mild-exponential equivalence/restart (including v2
  $L^\infty_{t,x} L^1_v$ restart), and signed $V$-uniqueness.
- **Section 3 (4 declarations, all compared):** `lem_ext_decay`, `cor_int_cone`,
  `prop_noneq_gauss`, 3-case `thm_kinetic_bridge_part1`.
- **Section 4 (14 declarations; 5 compared):** `prop_nonneg` (Prop. 4.2),
  `thm_slab_contraction` (Thm. 4.1), `lem_gauss_lower` (Lem. 4.3), 3-case `thm_unit_gluing`
  (Thm. 4.4 with Thm. 4.4(ii) `IsPeriodicLocalEulerSol` existence & uniqueness), 6-branch
  `thm_kinetic_bridge` (Thm. 1.5(i)–(iii)), `cor_DH_transfer_slab` & `cor_DH_transfer_unit`
  (Cor. 4.5(i)–(ii), C¹ pairing with kinetic convolution and supplied estimates), plus 7
  periodic-Euler and Maxwellian BV-to-kinetic helpers.
- **Section 5 (26 declarations; 2 compared):** 3-branch `thm_large_box` (Main Thm. 1.1, v2
  eqs. 1.15–1.20) and `thm_unit_torus` (Main Thm. 1.3, v2 eqs. 1.21–1.24, subject to documented
  Branch 1/3 data-class qualifications), scalar upper-bound simultaneous scaling-limit corollaries
  (`thm_large_box_scaling_limits`, `thm_unit_torus_scaling_limits`), product/transverse/exclusion
  bridges (`micro_exclusion_bound_scaled`, `micro_dhm_euler_product_bound`,
  `micro_initLayer_zero_of_maxwellian`, `micro_physical_moments_and_transverse`), plus 18
  supporting Maxwellian, moment/empirical, $x \log x$/RH, and partial Theorem 1.4 component
  declarations.

The external preprints of Deng–Hani–Ma (`arXiv:2503.01800v1`) and Chen–Kim
(`arXiv:2612.37304v1`) enter as explicit structures (`DHM2025Input`, `CK2026WholeLine`,
`CK2026EntropyTheory`) bundling their constants and solution maps with their cited estimates.
See `CLAIM_MAP.tsv`, `README.md`, and `WHAT_TO_READ.md` for exact scope qualifications.
-/

@[expose] public section

namespace HardSphereEuler.Paper

-- Section 2: Normalization, Boost, Carleman-Grad, Mild Equivalence, V-Uniqueness (15)
export HardSphereEuler (
  boltzmannQ_eq_DHM
  weightQ_mul_elasticPostVel
  weightQ_equiv_unshifted
  collFreq_velShift
  boltzmannQ_velShift
  isTransverselyEven_velShift
  boltzmannQ_gluing_commutator
  lem_nu_bounds
  lem_nu_bounds_boosted
  lem_carleman_K
  lem_Q_bounds
  lem_mild_equiv
  lem_mild_restart
  lem_mild_restart_LinfL1
  lem_V_unique
)

-- Section 3: Exterior Decay, Interior Cone, Non-Equilibrium Gaussian Upgrade, Theorem 1.5(i) (4)
export HardSphereEuler (
  lem_ext_decay
  cor_int_cone
  prop_noneq_gauss
  thm_kinetic_bridge_part1
)

-- Section 4: Nonnegativity, Periodic-Slab Contraction, Gaussian Lower Bound, Unit Gluing, Kinetic Bridge, Entropy Transfer (14)
export HardSphereEuler (
  prop_nonneg
  thm_slab_contraction
  lem_gauss_lower
  thm_unit_gluing
  thm_kinetic_bridge
  cor_DH_transfer_slab
  cor_DH_transfer_unit
  truncInterval_smallBV
  periodic_local_euler_exists
  periodic_local_euler_unique
  periodic_local_euler_prod_measure
  maxwellian_small_bounds
  maxwellian_smallBV_to_kinetic
  maxwellian_smallPeriodicBV_to_kinetic
)

-- Section 5: Main Theorems 1.1 & 1.3, Scaling-Limit Corollaries, Product/Transverse Bridges, Maxwellian/Moment/Empirical/XLogX/RH/Micro-Entropy (26)
export HardSphereEuler (
  thm_large_box
  thm_unit_torus
  thm_large_box_scaling_limits
  thm_unit_torus_scaling_limits
  micro_exclusion_bound_scaled
  micro_dhm_euler_product_bound
  micro_initLayer_zero_of_maxwellian
  micro_physical_moments_and_transverse
  moments_localMaxwellian
  boltzmannH_localMaxwellian
  boltzmannJ_localMaxwellian
  boltzmannH_eq_eulerEntropy_add_initialRelEntropy
  prop_gc_initial_dominance
  prop_dhm_exclusion_bound
  prop_moment_upgrade
  prop_emp_fields_L2
  prop_emp_fields_chebyshev
  lem_xlogx_stab
  rhShockDissipation_cubic
  regDH_lipschitz
  heightTrunc_ceiling_and_L1
  coarseGrainedF1_ceiling
  cut_primitive_unif_bound
  thm_micro_entropy_part1
  thm_micro_entropy_part2_explicit
  thm_micro_entropy_part3_portmanteau
)

end HardSphereEuler.Paper
