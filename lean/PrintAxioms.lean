-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

import HardSphereEuler

-- Section 2 (15 declarations)
#check @HardSphereEuler.boltzmannQ_eq_DHM
#print axioms HardSphereEuler.boltzmannQ_eq_DHM

#check @HardSphereEuler.weightQ_mul_elasticPostVel
#print axioms HardSphereEuler.weightQ_mul_elasticPostVel

#check @HardSphereEuler.weightQ_equiv_unshifted
#print axioms HardSphereEuler.weightQ_equiv_unshifted

#check @HardSphereEuler.collFreq_velShift
#print axioms HardSphereEuler.collFreq_velShift

#check @HardSphereEuler.boltzmannQ_velShift
#print axioms HardSphereEuler.boltzmannQ_velShift

#check @HardSphereEuler.isTransverselyEven_velShift
#print axioms HardSphereEuler.isTransverselyEven_velShift

#check @HardSphereEuler.boltzmannQ_gluing_commutator
#print axioms HardSphereEuler.boltzmannQ_gluing_commutator

#check @HardSphereEuler.lem_nu_bounds
#print axioms HardSphereEuler.lem_nu_bounds

#check @HardSphereEuler.lem_nu_bounds_boosted
#print axioms HardSphereEuler.lem_nu_bounds_boosted

#check @HardSphereEuler.lem_carleman_K
#print axioms HardSphereEuler.lem_carleman_K

#check @HardSphereEuler.lem_Q_bounds
#print axioms HardSphereEuler.lem_Q_bounds

#check @HardSphereEuler.lem_mild_equiv
#print axioms HardSphereEuler.lem_mild_equiv

#check @HardSphereEuler.lem_mild_restart
#print axioms HardSphereEuler.lem_mild_restart

#check @HardSphereEuler.lem_mild_restart_LinfL1
#print axioms HardSphereEuler.lem_mild_restart_LinfL1

#check @HardSphereEuler.lem_V_unique
#print axioms HardSphereEuler.lem_V_unique

-- Section 3 (4 declarations, all compared)
#check @HardSphereEuler.lem_ext_decay
#print axioms HardSphereEuler.lem_ext_decay

#check @HardSphereEuler.cor_int_cone
#print axioms HardSphereEuler.cor_int_cone

#check @HardSphereEuler.prop_noneq_gauss
#print axioms HardSphereEuler.prop_noneq_gauss

#check @HardSphereEuler.thm_kinetic_bridge_part1
#print axioms HardSphereEuler.thm_kinetic_bridge_part1

-- Section 4 (14 declarations; 5 compared)
#check @HardSphereEuler.prop_nonneg
#print axioms HardSphereEuler.prop_nonneg

#check @HardSphereEuler.thm_slab_contraction
#print axioms HardSphereEuler.thm_slab_contraction

#check @HardSphereEuler.lem_gauss_lower
#print axioms HardSphereEuler.lem_gauss_lower

#check @HardSphereEuler.thm_unit_gluing
#print axioms HardSphereEuler.thm_unit_gluing

#check @HardSphereEuler.thm_kinetic_bridge
#print axioms HardSphereEuler.thm_kinetic_bridge

#check @HardSphereEuler.cor_DH_transfer_slab
#print axioms HardSphereEuler.cor_DH_transfer_slab

#check @HardSphereEuler.cor_DH_transfer_unit
#print axioms HardSphereEuler.cor_DH_transfer_unit

#check @HardSphereEuler.truncInterval_smallBV
#print axioms HardSphereEuler.truncInterval_smallBV

#check @HardSphereEuler.periodic_local_euler_exists
#print axioms HardSphereEuler.periodic_local_euler_exists

#check @HardSphereEuler.periodic_local_euler_unique
#print axioms HardSphereEuler.periodic_local_euler_unique

#check @HardSphereEuler.periodic_local_euler_prod_measure
#print axioms HardSphereEuler.periodic_local_euler_prod_measure

#check @HardSphereEuler.maxwellian_small_bounds
#print axioms HardSphereEuler.maxwellian_small_bounds

#check @HardSphereEuler.maxwellian_smallBV_to_kinetic
#print axioms HardSphereEuler.maxwellian_smallBV_to_kinetic

#check @HardSphereEuler.maxwellian_smallPeriodicBV_to_kinetic
#print axioms HardSphereEuler.maxwellian_smallPeriodicBV_to_kinetic

-- Section 5 (26 declarations; 2 compared: thm_large_box, thm_unit_torus)
#check @HardSphereEuler.thm_large_box
#print axioms HardSphereEuler.thm_large_box

#check @HardSphereEuler.thm_unit_torus
#print axioms HardSphereEuler.thm_unit_torus

#check @HardSphereEuler.thm_large_box_scaling_limits
#print axioms HardSphereEuler.thm_large_box_scaling_limits

#check @HardSphereEuler.thm_unit_torus_scaling_limits
#print axioms HardSphereEuler.thm_unit_torus_scaling_limits

#check @HardSphereEuler.micro_exclusion_bound_scaled
#print axioms HardSphereEuler.micro_exclusion_bound_scaled

#check @HardSphereEuler.micro_dhm_euler_product_bound
#print axioms HardSphereEuler.micro_dhm_euler_product_bound

#check @HardSphereEuler.micro_initLayer_zero_of_maxwellian
#print axioms HardSphereEuler.micro_initLayer_zero_of_maxwellian

#check @HardSphereEuler.micro_physical_moments_and_transverse
#print axioms HardSphereEuler.micro_physical_moments_and_transverse

#check @HardSphereEuler.moments_localMaxwellian
#print axioms HardSphereEuler.moments_localMaxwellian

#check @HardSphereEuler.boltzmannH_localMaxwellian
#print axioms HardSphereEuler.boltzmannH_localMaxwellian

#check @HardSphereEuler.boltzmannJ_localMaxwellian
#print axioms HardSphereEuler.boltzmannJ_localMaxwellian

#check @HardSphereEuler.boltzmannH_eq_eulerEntropy_add_initialRelEntropy
#print axioms HardSphereEuler.boltzmannH_eq_eulerEntropy_add_initialRelEntropy

#check @HardSphereEuler.prop_gc_initial_dominance
#print axioms HardSphereEuler.prop_gc_initial_dominance

#check @HardSphereEuler.prop_dhm_exclusion_bound
#print axioms HardSphereEuler.prop_dhm_exclusion_bound

#check @HardSphereEuler.prop_moment_upgrade
#print axioms HardSphereEuler.prop_moment_upgrade

#check @HardSphereEuler.prop_emp_fields_L2
#print axioms HardSphereEuler.prop_emp_fields_L2

#check @HardSphereEuler.prop_emp_fields_chebyshev
#print axioms HardSphereEuler.prop_emp_fields_chebyshev

#check @HardSphereEuler.lem_xlogx_stab
#print axioms HardSphereEuler.lem_xlogx_stab

#check @HardSphereEuler.rhShockDissipation_cubic
#print axioms HardSphereEuler.rhShockDissipation_cubic

#check @HardSphereEuler.regDH_lipschitz
#print axioms HardSphereEuler.regDH_lipschitz

#check @HardSphereEuler.heightTrunc_ceiling_and_L1
#print axioms HardSphereEuler.heightTrunc_ceiling_and_L1

#check @HardSphereEuler.coarseGrainedF1_ceiling
#print axioms HardSphereEuler.coarseGrainedF1_ceiling

#check @HardSphereEuler.cut_primitive_unif_bound
#print axioms HardSphereEuler.cut_primitive_unif_bound

#check @HardSphereEuler.thm_micro_entropy_part1
#print axioms HardSphereEuler.thm_micro_entropy_part1

#check @HardSphereEuler.thm_micro_entropy_part2_explicit
#print axioms HardSphereEuler.thm_micro_entropy_part2_explicit

#check @HardSphereEuler.thm_micro_entropy_part3_portmanteau
#print axioms HardSphereEuler.thm_micro_entropy_part3_portmanteau
