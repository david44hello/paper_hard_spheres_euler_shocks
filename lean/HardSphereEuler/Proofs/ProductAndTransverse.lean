-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.ProductAndMomentBounds
import Mathlib

/-!
# Section 5.1–5.2: Fixed-Order Euler + Initial-Layer Product Bounds and Transverse Physical Moments

Provides the quantitative analytical bridges used in the three-branch microscopic theorems
`thm_large_box` (Main Theorem 1.1, v2 eqs. 1.17, 1.19) and `thm_unit_torus` (Main Theorem 1.3,
v2 eq. 1.23 and physical `L^1(T^3)` moment convergence):
- `micro_wrapL_map_eq`: pushforward identity `Measure.map wrapL (volume.restrict unitCube3) = ENNReal.ofReal L⁻¹ • volume.restrict [-L/2, L/2]`.
- `micro_exclusion_bound_scaled`: general-$s$ hard-core exclusion removal for any unit-mass
  nonnegative density with spatial density ceiling $R \ge 1$ (via convex combination with
  the normalized background Maxwellian and `prop_dhm_exclusion_bound`).
- `micro_s_product_telescoping`: $L^1((\mathbb{T}^3 \times \mathbb{R}^3)^s)$ tensor-product
  telescoping $\|A^{\otimes s} - B^{\otimes s}\|_{L^1} \le s M^{s - 1} \|A - B\|_{L^1}$.
- `micro_dhm_euler_product_bound`: full quantitative fixed-order $s$-particle error against
  $(M_U + K_0)^{\otimes s}$ (and against $M_U^{\otimes s}$ alone).
- `micro_L1_phase_from_hyd`: converts periodic Boltzmann defect + Chen–Kim $L^1_x H$ bound
  into `unitCube3 × Vel` $L^1$ proximity.
- `micro_initLayer_zero_of_maxwellian`: vanishing of `initLayer` for exact local Maxwellian data
  (exponential $L^1$ decay is proved in `micro_initLayer_phase_L1` in `MainTheoremsHelpers`).
- `micro_physical_moments_and_transverse`: quantitative 3D `unitCube3` and transversely
  averaged `[-L/2, L/2]` physical one-particle moment error against Euler (v2 eq. 1.19 & Thm 1.3(ii)).
- `micro_bridge_uniform_full`: full uniform microscopic bridge exposing `D.Mbar ∈ [a, P]`,
  pointwise nonnegativity of `F'`, `MicroChaos`, `MicroWeighted`, and `MicroEmpirical`.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

universe u

/-! ### 1. Product-Measure and Pushforward Helpers -/

lemma micro_phase_integrable_of_prod {f : Vel × Vel → ℝ}
    (h : Integrable f microPhaseMeasure) :
    Integrable (fun p : Vel × Vel => if p.1 ∈ unitCube3 then f p else 0) := by
  have hi : Integrable (microPhaseSet.indicator f) volume := by
    rw [integrable_indicator_iff micro_phase_measurable]
    unfold IntegrableOn
    rw [← micro_phase_restrict]
    exact h
  exact hi.congr (Filter.Eventually.of_forall fun p => by
    dsimp only
    by_cases hp : p.1 ∈ unitCube3
    · have hm : p ∈ microPhaseSet := ⟨hp, Set.mem_univ _⟩
      rw [Set.indicator_of_mem hm, if_pos hp]
    · have hm : p ∉ microPhaseSet := fun h => hp h.1
      rw [Set.indicator_of_notMem hm, if_neg hp])

lemma micro_phase_integral_eq_ite {f : Vel × Vel → ℝ} :
    (∫ p : Vel × Vel, if p.1 ∈ unitCube3 then f p else 0) =
      ∫ p : Vel × Vel, f p ∂microPhaseMeasure := by
  rw [micro_phase_restrict, ← integral_indicator micro_phase_measurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  dsimp only
  by_cases hp : p.1 ∈ unitCube3
  · have hm : p ∈ microPhaseSet := ⟨hp, Set.mem_univ _⟩
    rw [Set.indicator_of_mem hm, if_pos hp]
  · have hm : p ∉ microPhaseSet := fun h => hp h.1
    rw [Set.indicator_of_notMem hm, if_neg hp]

lemma micro_wrapL_map_eq {L : ℝ} (hL : 0 < L) :
    Measure.map (fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L)
      (volume.restrict unitCube3) =
    ENNReal.ofReal L⁻¹ • volume.restrict (Set.Icc (-(L / 2)) (L / 2)) := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  let wrapL : Vel → ℝ := fun x => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
  let I : Set ℝ := Set.Icc (-(L / 2)) (L / 2)
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hwrap_m hs, Measure.smul_apply, smul_eq_mul]
  have hs_ind_m : Measurable (s.indicator (fun _ : ℝ => (1 : ℝ))) := measurable_const.indicator hs
  have hs_ind_I : IntegrableOn (s.indicator (fun _ : ℝ => (1 : ℝ))) I volume :=
    (integrableOn_const (C := (1 : ℝ)) (hs := by simp [I])).mono' hs_ind_m.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by by_cases hy : y ∈ s <;> simp [Set.indicator, hy])
  have hwrap_s : (volume.restrict unitCube3) (wrapL ⁻¹' s) =
      ENNReal.ofReal (∫ x in unitCube3, (s.indicator (fun _ : ℝ => (1 : ℝ))) (wrapL x)) := by
    have h1 : (fun x : Vel => (s.indicator (fun _ : ℝ => (1 : ℝ))) (wrapL x)) =
        (wrapL ⁻¹' s).indicator (fun _ : Vel => (1 : ℝ)) := by
      ext x; by_cases hx : wrapL x ∈ s <;> simp [Set.indicator, hx]
    rw [h1, integral_indicator (hwrap_m hs), setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top (volume.restrict unitCube3) _)]
  have hI_s : (volume.restrict I) s =
      ENNReal.ofReal (∫ y in I, s.indicator (fun _ : ℝ => (1 : ℝ)) y) := by
    have hfin : (volume.restrict I) s ≠ ⊤ := by
      rw [Measure.restrict_apply hs]
      exact ne_top_of_le_ne_top (by simp [I]) (measure_mono Set.inter_subset_right)
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_def, ENNReal.ofReal_toReal hfin]
  rw [hwrap_s, hI_s, micro_wrapL_integral hL hs_ind_m hs_ind_I,
    ENNReal.ofReal_mul (inv_nonneg.mpr hL.le)]

lemma micro_fintype_prod_phase :
    ∀ (s : ℕ) {h : Vel × Vel → ℝ},
      Integrable h microPhaseMeasure →
      Integrable (fun z : Fin s → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then ∏ i : Fin s, h (z i) else 0) ∧
      (∫ z : Fin s → Vel × Vel,
        if ∀ i, (z i).1 ∈ unitCube3 then ∏ i : Fin s, h (z i) else 0) =
        (∫ p : Vel × Vel, h p ∂microPhaseMeasure) ^ s
  | 0, h, _ => by
      haveI : IsFiniteMeasure (volume : Measure (Fin 0 → Vel × Vel)) := ⟨by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure (Vel × Vel))) Set.univ < ⊤
        simp [Measure.pi_univ]⟩
      have hvol : (volume : Measure (Fin 0 → Vel × Vel)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure (Vel × Vel))) Set.univ = 1
        simp [Measure.pi_univ]
      refine ⟨by simpa using (integrable_const (1 : ℝ)), ?_⟩
      simp [Measure.real, hvol]
  | s + 1, h, hh => by
      obtain ⟨ih_i, ih_eq⟩ := micro_fintype_prod_phase s hh
      have h0_i := micro_phase_integrable_of_prod hh
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0
      have hmp : MeasurePreserving e volume
          ((volume : Measure (Vel × Vel)).prod (volume : Measure (Fin s → Vel × Vel))) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0
      let g : (Vel × Vel) × (Fin s → Vel × Vel) → ℝ := fun q =>
        (if q.1.1 ∈ unitCube3 then h q.1 else 0) *
        (if ∀ j : Fin s, (q.2 j).1 ∈ unitCube3 then ∏ j : Fin s, h (q.2 j) else 0)
      have hg_int : Integrable g
          ((volume : Measure (Vel × Vel)).prod (volume : Measure (Fin s → Vel × Vel))) :=
        h0_i.mul_prod ih_i
      have hcomp_eq : ∀ z : Fin (s + 1) → Vel × Vel,
          g (e z) =
          (if ∀ i, (z i).1 ∈ unitCube3 then ∏ i : Fin (s + 1), h (z i) else 0) := by
        intro z
        have he1 : (e z).1 = z 0 := rfl
        have he2 : (e z).2 = fun j : Fin s => z j.succ := rfl
        dsimp only [g]
        rw [he1, he2]
        dsimp only
        by_cases hz : ∀ i : Fin (s + 1), (z i).1 ∈ unitCube3
        · rw [if_pos (hz 0), if_pos (fun j : Fin s => hz j.succ), if_pos hz, Fin.prod_univ_succ]
        · rw [if_neg hz]
          by_cases hz0 : (z 0).1 ∈ unitCube3
          · have hns : ¬ ∀ j : Fin s, (z j.succ).1 ∈ unitCube3 := by
              intro hs; apply hz; intro i; exact Fin.cases hz0 hs i
            rw [if_pos hz0, if_neg hns, mul_zero]
          · rw [if_neg hz0, zero_mul]
      have hint : Integrable (fun z : Fin (s + 1) → Vel × Vel =>
          if ∀ i, (z i).1 ∈ unitCube3 then ∏ i : Fin (s + 1), h (z i) else 0) := by
        have hc := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hg_int
        exact hc.congr (Filter.Eventually.of_forall hcomp_eq)
      refine ⟨hint, ?_⟩
      have heq : (∫ z : Fin (s + 1) → Vel × Vel,
          if ∀ i, (z i).1 ∈ unitCube3 then ∏ i : Fin (s + 1), h (z i) else 0) =
          ∫ q : (Vel × Vel) × (Fin s → Vel × Vel), g q
            ∂((volume : Measure (Vel × Vel)).prod (volume : Measure (Fin s → Vel × Vel))) := by
        rw [← hmp.integral_comp']
        exact integral_congr_ae (Filter.Eventually.of_forall fun z => (hcomp_eq z).symm)
      have : SigmaFinite (volume : Measure (Vel × Vel)) := by
        rw [Measure.volume_eq_prod]; infer_instance
      have : SigmaFinite (volume : Measure (Fin s → Vel × Vel)) := by
        change SigmaFinite (Measure.pi fun _ : Fin s => (volume : Measure (Vel × Vel)))
        infer_instance
      rw [heq, MeasureTheory.integral_prod g hg_int]
      simp_rw [g, integral_const_mul]
      rw [integral_mul_const, micro_phase_integral_eq_ite, ih_eq, pow_succ']

/-! ### 2. Scaled General-$s$ Exclusion Bound -/

lemma micro_exclusion_bound_scaled {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {n : Vel → Vel → ℝ} {εHS R : ℝ} {s : ℕ}
    (hε : 0 < εHS) (hε1 : εHS < 1 / 2) (hR : 1 ≤ R)
    (hn_nn : ∀ x v, 0 ≤ n x v)
    (hn_int : Integrable (Function.uncurry n) microPhaseMeasure)
    (hn_mass : (∫ x in unitCube3, ∫ v : Vel, n x v) = 1)
    (hn_rho : ∀ x ∈ unitCube3, (∫ v : Vel, n x v) ≤ R) :
    Integrable (fun z : Fin s → Vel × Vel =>
      if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      then ∏ i : Fin s, n (z i).1 (z i).2 else 0) ∧
    (∫ z : Fin s → Vel × Vel,
      if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      then ∏ i : Fin s, n (z i).1 (z i).2 else 0) ≤
      R ^ s * (5 * (s : ℝ) ^ 2 * εHS ^ 3) := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  have hRp : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let c : ℝ := R⁻¹
  have hc0 : 0 < c := inv_pos.mpr hRp
  have hc1 : c ≤ 1 := inv_le_one_of_one_le₀ hR
  let g0 : Vel → ℝ := fun v => Ubar.ρ⁻¹ * localMaxwellian Ubar v
  obtain ⟨hg0_i0, _, _⟩ := micro_maxwellian_moments_int hU
  have hg0_i : Integrable g0 := hg0_i0.const_mul Ubar.ρ⁻¹
  have hg0_nn : ∀ v, 0 ≤ g0 v := fun v => by
    have := hU.1; have := micro_temperature hU; dsimp [g0, localMaxwellian]; positivity
  have hg0_int1 : (∫ v : Vel, g0 v) = 1 := by
    have hμ_mass : (∫ v : Vel, localMaxwellian Ubar v) = Ubar.ρ :=
      congrArg EulerState.ρ (moments_localMaxwellian hU)
    dsimp [g0]; rw [integral_const_mul, hμ_mass, inv_mul_cancel₀ hU.1.ne']
  let m : Vel → Vel → ℝ := fun x v => c * n x v + (1 - c) * g0 v
  have hm_nn : ∀ x v, 0 ≤ m x v := fun x v =>
    add_nonneg (mul_nonneg hc0.le (hn_nn x v)) (mul_nonneg (sub_nonneg.mpr hc1) (hg0_nn v))
  have hg0_prod : Integrable (fun p : Vel × Vel => (1 - c) * g0 p.2) microPhaseMeasure := by
    have h := (integrable_const (μ := volume.restrict unitCube3) (1 - c)).mul_prod hg0_i
    simpa [microPhaseMeasure] using h
  have hm_int : Integrable (Function.uncurry m) microPhaseMeasure :=
    (hn_int.const_mul c).add hg0_prod
  have hm_mass : (∫ x in unitCube3, ∫ v : Vel, m x v) = 1 := by
    have hm_prod : (∫ p : Vel × Vel, m p.1 p.2 ∂((volume.restrict unitCube3).prod volume)) =
        ∫ x in unitCube3, ∫ v : Vel, m x v :=
      MeasureTheory.integral_prod (Function.uncurry m) hm_int
    have hn_prod : (∫ p : Vel × Vel, n p.1 p.2 ∂((volume.restrict unitCube3).prod volume)) =
        ∫ x in unitCube3, ∫ v : Vel, n x v :=
      MeasureTheory.integral_prod (Function.uncurry n) hn_int
    have hg_prod : (∫ p : Vel × Vel, (1 - c) * g0 p.2 ∂((volume.restrict unitCube3).prod volume)) =
        ∫ x in unitCube3, ∫ v : Vel, (1 - c) * g0 v :=
      MeasureTheory.integral_prod (fun p : Vel × Vel => (1 - c) * g0 p.2) hg0_prod
    have h1 : (∫ p : Vel × Vel, c * n p.1 p.2 ∂microPhaseMeasure) = c := by
      rw [integral_const_mul]
      change c * (∫ p : Vel × Vel, n p.1 p.2 ∂((volume.restrict unitCube3).prod volume)) = c
      rw [hn_prod, hn_mass, mul_one]
    have h2 : (∫ p : Vel × Vel, (1 - c) * g0 p.2 ∂microPhaseMeasure) = 1 - c := by
      change (∫ p : Vel × Vel, (1 - c) * g0 p.2 ∂((volume.restrict unitCube3).prod volume)) = 1 - c
      rw [hg_prod]
      have hinner : ∀ x : Vel, (∫ v : Vel, (1 - c) * g0 v) = 1 - c := fun _ => by
        rw [integral_const_mul, hg0_int1, mul_one]
      rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
      exact micro_cube_const (1 - c)
    rw [← hm_prod]
    have hadd := integral_add (hn_int.const_mul c) hg0_prod
    change (∫ p : Vel × Vel, c * n p.1 p.2 + (1 - c) * g0 p.2 ∂microPhaseMeasure) =
      (∫ p : Vel × Vel, c * n p.1 p.2 ∂microPhaseMeasure) +
      (∫ p : Vel × Vel, (1 - c) * g0 p.2 ∂microPhaseMeasure) at hadd
    change (∫ p : Vel × Vel, c * n p.1 p.2 + (1 - c) * g0 p.2 ∂microPhaseMeasure) = 1
    rw [hadd, h1, h2]; ring
  have hm_rho : ∀ x ∈ unitCube3, (∫ v : Vel, m x v) ≤ 2 := by
    intro x hx
    by_cases hnx : Integrable (n x)
    · dsimp only [m]
      rw [integral_add (hnx.const_mul c) (hg0_i.const_mul (1 - c)),
        integral_const_mul, integral_const_mul, hg0_int1, mul_one]
      have h1 : c * (∫ v : Vel, n x v) ≤ 1 := by
        calc c * (∫ v : Vel, n x v) ≤ c * R := mul_le_mul_of_nonneg_left (hn_rho x hx) hc0.le
          _ = 1 := inv_mul_cancel₀ hRp.ne'
      linarith
    · have hnot : ¬ Integrable (m x) := by
        intro hmi
        apply hnx
        have hsub : (fun v => c * n x v) = fun v => m x v - (1 - c) * g0 v := by
          funext v; dsimp only [m]; ring
        have hci : Integrable (fun v => c * n x v) := by
          rw [hsub]; exact hmi.sub (hg0_i.const_mul (1 - c))
        have heq : n x = fun v => c⁻¹ * (c * n x v) := by funext v; field_simp [hc0.ne']
        rw [heq]; exact hci.const_mul c⁻¹
      rw [integral_undef hnot]; norm_num
  have hdom_meas : MeasurableSet (hardSphereDomain s εHS) := micro_domain_measurable s εHS
  have hn_prod_int := (micro_fintype_prod_phase s hn_int).1
  have hm_prod_int := (micro_fintype_prod_phase s hm_int).1
  have hFn_int : Integrable (fun z : Fin s → Vel × Vel =>
      if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      then ∏ i : Fin s, n (z i).1 (z i).2 else 0) := by
    refine (hn_prod_int.indicator hdom_meas.compl).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hD : z ∈ hardSphereDomain s εHS
    · have hnc : z ∉ (hardSphereDomain s εHS)ᶜ := by simpa using hD
      rw [Set.indicator_of_notMem hnc, if_neg (fun h => h.2 hD)]
    · have hmc : z ∈ (hardSphereDomain s εHS)ᶜ := hD
      rw [Set.indicator_of_mem hmc]
      by_cases hC : ∀ i, (z i).1 ∈ unitCube3
      · rw [if_pos hC, if_pos ⟨hC, hD⟩]; rfl
      · simp only [hC, false_and, ite_false]
  have hFm_int : Integrable (fun z : Fin s → Vel × Vel =>
      if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      then ∏ i : Fin s, m (z i).1 (z i).2 else 0) := by
    refine (hm_prod_int.indicator hdom_meas.compl).congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    by_cases hD : z ∈ hardSphereDomain s εHS
    · have hnc : z ∉ (hardSphereDomain s εHS)ᶜ := by simpa using hD
      rw [Set.indicator_of_notMem hnc, if_neg (fun h => h.2 hD)]
    · have hmc : z ∈ (hardSphereDomain s εHS)ᶜ := hD
      rw [Set.indicator_of_mem hmc]
      by_cases hC : ∀ i, (z i).1 ∈ unitCube3
      · rw [if_pos hC, if_pos ⟨hC, hD⟩]; rfl
      · simp only [hC, false_and, ite_false]
  refine ⟨hFn_int, ?_⟩
  have hexcl := prop_dhm_exclusion_bound hε hε1 hm_nn hm_mass hm_rho (s := s)
  have hpt : ∀ z : Fin s → Vel × Vel,
      c ^ s * (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
        then ∏ i : Fin s, n (z i).1 (z i).2 else 0) ≤
      (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
        then ∏ i : Fin s, m (z i).1 (z i).2 else 0) := by
    intro z; split_ifs
    · have hprod_le : ∀ t : Finset (Fin s),
          ∏ i ∈ t, (c * n (z i).1 (z i).2) ≤ ∏ i ∈ t, m (z i).1 (z i).2 := by
        intro t; induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          exact mul_le_mul (by dsimp only [m]; linarith [mul_nonneg (sub_nonneg.mpr hc1) (hg0_nn (z a).2)])
            ih (Finset.prod_nonneg fun i _ => mul_nonneg hc0.le (hn_nn _ _)) (hm_nn _ _)
      calc c ^ s * ∏ i : Fin s, n (z i).1 (z i).2
          = (∏ _i : Fin s, c) * ∏ i : Fin s, n (z i).1 (z i).2 := by simp
        _ = ∏ i : Fin s, (c * n (z i).1 (z i).2) := (Finset.prod_mul_distrib).symm
        _ ≤ ∏ i : Fin s, m (z i).1 (z i).2 := hprod_le Finset.univ
    · simp
  have hle : c ^ s * (∫ z : Fin s → Vel × Vel,
      if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      then ∏ i : Fin s, n (z i).1 (z i).2 else 0) ≤ 5 * (s : ℝ) ^ 2 * εHS ^ 3 := by
    rw [← integral_const_mul]
    exact (integral_mono (hFn_int.const_mul (c ^ s)) hFm_int hpt).trans hexcl
  calc (∫ z : Fin s → Vel × Vel,
        if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
        then ∏ i : Fin s, n (z i).1 (z i).2 else 0)
      = R ^ s * (c ^ s * ∫ z : Fin s → Vel × Vel,
          if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
          then ∏ i : Fin s, n (z i).1 (z i).2 else 0) := by
        dsimp [c]; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hRp.ne', one_pow, one_mul]
    _ ≤ R ^ s * (5 * (s : ℝ) ^ 2 * εHS ^ 3) := mul_le_mul_of_nonneg_left hle (pow_nonneg hRp.le _)

/-! ### 3. Tensor-Product Telescoping on `(unitCube3 × Vel)^s` -/

lemma micro_s_product_telescoping :
    ∀ (s : ℕ) {A B : Vel × Vel → ℝ} {M E : ℝ},
      0 ≤ M → 0 ≤ E →
      Measurable A → Measurable B →
      Integrable A microPhaseMeasure → Integrable B microPhaseMeasure →
      (∫ p, |A p| ∂microPhaseMeasure) ≤ M →
      (∫ p, |B p| ∂microPhaseMeasure) ≤ M →
      (∫ p, |A p - B p| ∂microPhaseMeasure) ≤ E →
      Integrable (fun z : Fin s → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin s, A (z i) - ∏ i : Fin s, B (z i)| else 0) ∧
      (∫ z : Fin s → Vel × Vel,
        if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin s, A (z i) - ∏ i : Fin s, B (z i)| else 0) ≤
        (s : ℝ) * M ^ (s - 1) * E
  | 0, A, B, M, E, hM, hE, _, _, _, _, _, _, _ => by
      have hz : (fun z : Fin 0 → Vel × Vel =>
          if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin 0, A (z i) - ∏ i : Fin 0, B (z i)| else 0) =
          fun _ => 0 := by funext z; simp
      rw [hz]; exact ⟨integrable_zero _ _ _, by simp⟩
  | s + 1, A, B, M, E, hM, hE, hAm, hBm, hAi, hBi, hAM, hBM, hAE => by
      obtain ⟨ih_i, ih_le⟩ := micro_s_product_telescoping s hM hE hAm hBm hAi hBi hAM hBM hAE
      have hAi_abs : Integrable (fun p => |A p|) microPhaseMeasure := hAi.abs
      have hBi_abs : Integrable (fun p => |B p|) microPhaseMeasure := hBi.abs
      have hAB_abs : Integrable (fun p => |A p - B p|) microPhaseMeasure := (hAi.sub hBi).abs
      obtain ⟨hPA_i, hPA_eq⟩ := micro_fintype_prod_phase s hAi_abs
      have h0_AB := micro_phase_integrable_of_prod hAB_abs
      have h0_B := micro_phase_integrable_of_prod hBi_abs
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0
      let νprod : Measure ((Vel × Vel) × (Fin s → Vel × Vel)) :=
        (volume : Measure (Vel × Vel)).prod (volume : Measure (Fin s → Vel × Vel))
      have hmp : MeasurePreserving e volume νprod :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0
      let term1 : (Vel × Vel) × (Fin s → Vel × Vel) → ℝ := fun q =>
        (if q.1.1 ∈ unitCube3 then |A q.1 - B q.1| else 0) *
        (if ∀ j : Fin s, (q.2 j).1 ∈ unitCube3 then ∏ j : Fin s, |A (q.2 j)| else 0)
      let term2 : (Vel × Vel) × (Fin s → Vel × Vel) → ℝ := fun q =>
        (if q.1.1 ∈ unitCube3 then |B q.1| else 0) *
        (if ∀ j : Fin s, (q.2 j).1 ∈ unitCube3 then
          |∏ j : Fin s, A (q.2 j) - ∏ j : Fin s, B (q.2 j)| else 0)
      have ht1_int : Integrable term1 νprod := h0_AB.mul_prod hPA_i
      have ht2_int : Integrable term2 νprod := h0_B.mul_prod ih_i
      have hdom_int : Integrable (fun z : Fin (s + 1) → Vel × Vel => term1 (e z) + term2 (e z)) :=
        (hmp.integrable_comp_emb e.measurableEmbedding).mpr (ht1_int.add ht2_int)
      have hmeas_lhs : Measurable (fun z : Fin (s + 1) → Vel × Vel =>
          if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin (s + 1), A (z i) - ∏ i : Fin (s + 1), B (z i)| else 0) := by
        have hset : MeasurableSet {z : Fin (s + 1) → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} := by
          have : {z : Fin (s + 1) → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} =
              ⋂ i : Fin (s + 1), (fun z : Fin (s + 1) → Vel × Vel => (z i).1) ⁻¹' unitCube3 := by
            ext z; simp
          rw [this]
          exact MeasurableSet.iInter fun i =>
            micro_cube_measurable.preimage (measurable_fst.comp (measurable_pi_apply i))
        have hmA : Measurable (fun z : Fin (s + 1) → Vel × Vel => ∏ i : Fin (s + 1), A (z i)) :=
          Finset.measurable_prod _ fun i _ => hAm.comp (measurable_pi_apply i)
        have hmB : Measurable (fun z : Fin (s + 1) → Vel × Vel => ∏ i : Fin (s + 1), B (z i)) :=
          Finset.measurable_prod _ fun i _ => hBm.comp (measurable_pi_apply i)
        exact Measurable.ite hset (continuous_abs.measurable.comp (hmA.sub hmB)) measurable_const
      have hpt : ∀ z : Fin (s + 1) → Vel × Vel,
          (if ∀ i, (z i).1 ∈ unitCube3 then
            |∏ i : Fin (s + 1), A (z i) - ∏ i : Fin (s + 1), B (z i)| else 0) ≤
          term1 (e z) + term2 (e z) := by
        intro z
        have he1 : (e z).1 = z 0 := rfl
        have he2 : (e z).2 = fun j : Fin s => z j.succ := rfl
        by_cases hz : ∀ i : Fin (s + 1), (z i).1 ∈ unitCube3
        · rw [if_pos hz]
          dsimp only [term1, term2]
          rw [he1, he2]
          dsimp only
          rw [if_pos (hz 0), if_pos (fun j : Fin s => hz j.succ),
            if_pos (hz 0), if_pos (fun j : Fin s => hz j.succ)]
          rw [Fin.prod_univ_succ (fun i => A (z i)), Fin.prod_univ_succ (fun i => B (z i))]
          have htri : |A (z 0) * (∏ j : Fin s, A (z j.succ)) - B (z 0) * (∏ j : Fin s, B (z j.succ))| ≤
              |A (z 0) - B (z 0)| * |∏ j : Fin s, A (z j.succ)| +
              |B (z 0)| * |∏ j : Fin s, A (z j.succ) - ∏ j : Fin s, B (z j.succ)| := by
            have hid : A (z 0) * (∏ j : Fin s, A (z j.succ)) - B (z 0) * (∏ j : Fin s, B (z j.succ)) =
                (A (z 0) - B (z 0)) * (∏ j : Fin s, A (z j.succ)) +
                B (z 0) * ((∏ j : Fin s, A (z j.succ)) - (∏ j : Fin s, B (z j.succ))) := by ring
            rw [hid]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul])
          rw [Finset.abs_prod] at htri
          exact htri
        · rw [if_neg hz]
          have h1 : 0 ≤ term1 (e z) := by
            dsimp only [term1]
            exact mul_nonneg (by split_ifs; exact abs_nonneg _; rfl)
              (by split_ifs; exact Finset.prod_nonneg fun _ _ => abs_nonneg _; rfl)
          have h2 : 0 ≤ term2 (e z) := by
            dsimp only [term2]
            exact mul_nonneg (by split_ifs; exact abs_nonneg _; rfl)
              (by split_ifs; exact abs_nonneg _; rfl)
          linarith
      have hlhs_int : Integrable (fun z : Fin (s + 1) → Vel × Vel =>
          if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin (s + 1), A (z i) - ∏ i : Fin (s + 1), B (z i)| else 0) :=
        hdom_int.mono' hmeas_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
          rw [Real.norm_of_nonneg (by split_ifs; exact abs_nonneg _; rfl)]
          exact hpt z)
      refine ⟨hlhs_int, ?_⟩
      have : SigmaFinite (volume : Measure (Vel × Vel)) := by
        rw [Measure.volume_eq_prod]; infer_instance
      have : SigmaFinite (volume : Measure (Fin s → Vel × Vel)) := by
        change SigmaFinite (Measure.pi fun _ : Fin s => (volume : Measure (Vel × Vel)))
        infer_instance
      have hInt1 : (∫ q, term1 q ∂νprod) ≤ M ^ s * E := by
        rw [MeasureTheory.integral_prod term1 ht1_int]
        simp_rw [term1, integral_const_mul]
        rw [integral_mul_const, micro_phase_integral_eq_ite, hPA_eq, mul_comm]
        exact mul_le_mul (pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) hAM s)
          hAE (integral_nonneg fun _ => abs_nonneg _) (pow_nonneg hM _)
      have hInt2 : (∫ q, term2 q ∂νprod) ≤ (s : ℝ) * M ^ s * E := by
        rw [MeasureTheory.integral_prod term2 ht2_int]
        simp_rw [term2, integral_const_mul]
        rw [integral_mul_const, micro_phase_integral_eq_ite]
        have hnn : 0 ≤ ∫ z : Fin s → Vel × Vel,
            if ∀ j : Fin s, (z j).1 ∈ unitCube3 then |∏ j : Fin s, A (z j) - ∏ j : Fin s, B (z j)| else 0 :=
          integral_nonneg fun _ => by split_ifs; exact abs_nonneg _; rfl
        calc (∫ p, |B p| ∂microPhaseMeasure) *
              (∫ z : Fin s → Vel × Vel,
                if ∀ j : Fin s, (z j).1 ∈ unitCube3 then |∏ j : Fin s, A (z j) - ∏ j : Fin s, B (z j)| else 0)
            ≤ M * ((s : ℝ) * M ^ (s - 1) * E) := mul_le_mul hBM ih_le hnn hM
          _ = (s : ℝ) * M ^ s * E := by
              cases s with
              | zero => simp
              | succ k => simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
      have hsum : (∫ z : Fin (s + 1) → Vel × Vel, term1 (e z) + term2 (e z)) =
          (∫ q, term1 q ∂νprod) + (∫ q, term2 q ∂νprod) := by
        have h1 : (∫ z : Fin (s + 1) → Vel × Vel, (fun q => term1 q + term2 q) (e z)) =
            ∫ q, (term1 q + term2 q) ∂νprod := hmp.integral_comp' (fun q => term1 q + term2 q)
        exact h1.trans (integral_add ht1_int ht2_int)
      calc (∫ z : Fin (s + 1) → Vel × Vel,
            if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin (s + 1), A (z i) - ∏ i : Fin (s + 1), B (z i)| else 0)
          ≤ ∫ z : Fin (s + 1) → Vel × Vel, term1 (e z) + term2 (e z) := integral_mono hlhs_int hdom_int hpt
        _ = (∫ q, term1 q ∂νprod) + (∫ q, term2 q ∂νprod) := hsum
        _ ≤ M ^ s * E + (s : ℝ) * M ^ s * E := add_le_add hInt1 hInt2
        _ = ((s + 1 : ℕ) : ℝ) * M ^ ((s + 1) - 1) * E := by
            have hsub : (s + 1) - 1 = s := Nat.add_sub_cancel s 1
            rw [hsub]; push_cast; ring

/-! ### 4. Full Fixed-Order `s`-Particle Product Bound vs Limiting Profile `G_lim` -/

lemma micro_dhm_euler_product_bound {Ω : Type u} [MeasurableSpace Ω]
    {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {D : HardSphereData Ω} {F' : ℝ → ℝ → Vel → ℝ} {G_lim : ℝ → Vel → ℝ}
    {q B L t θ R M1 E1 : ℝ} {s : ℕ}
    (hL : 0 < L) (hM : 0 < D.Mbar) (hB : 0 ≤ B) (hq : 0 < q)
    (hehs : 0 < D.εHS) (hehs1 : D.εHS < 1 / 2)
    (hR : 1 ≤ R) (hM1 : 0 ≤ M1) (hE1 : 0 ≤ E1)
    (hf_m : Measurable (D.corrFn s (t / L)))
    (hF'm : Measurable (Function.uncurry (F' t)))
    (hF'p : IsPeriodic1D L (F' t))
    (hF'nn : ∀ x v, 0 ≤ F' t x v)
    (hF'b : ∀ x v, weightQ q Ubar.bulkVel v * |F' t x v - localMaxwellian Ubar v| ≤ B)
    (hF'mass : (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F' t x v) = L * D.Mbar)
    (hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R)
    (hGm : Measurable (Function.uncurry G_lim))
    (hG_int : Integrable (fun p : Vel × Vel =>
      G_lim (if p.1 0 < 1 / 2 then L * p.1 0 else L * p.1 0 - L) p.2) microPhaseMeasure)
    (hG_M1 : (∫ p : Vel × Vel,
      |G_lim (if p.1 0 < 1 / 2 then L * p.1 0 else L * p.1 0 - L) p.2| ∂microPhaseMeasure) ≤ M1)
    (hF_M1 : D.Mbar ≤ M1)
    (hFG_E1 : (∫ p : Vel × Vel,
      |F' t (if p.1 0 < 1 / 2 then L * p.1 0 else L * p.1 0 - L) p.2 -
       G_lim (if p.1 0 < 1 / 2 then L * p.1 0 else L * p.1 0 - L) p.2| ∂microPhaseMeasure) ≤ E1)
    (hchaos : (∫ z : Fin s → Vel × Vel,
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.corrFn s (t / L) z -
          (if z ∈ hardSphereDomain s D.εHS
           then ∏ i : Fin s, rescaledBoltzmann L D.Mbar F' (t / L) (z i).1 (z i).2 else 0)|
      else 0) ≤ D.εHS ^ θ)
    (hchaos_int : Integrable (fun z : Fin s → Vel × Vel =>
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.corrFn s (t / L) z -
          (if z ∈ hardSphereDomain s D.εHS
           then ∏ i : Fin s, rescaledBoltzmann L D.Mbar F' (t / L) (z i).1 (z i).2 else 0)|
      else 0)) :
    let wrapL := fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    (∫ z : Fin s → Vel × Vel,
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.Mbar ^ s * D.corrFn s (t / L) z -
          ∏ i : Fin s, G_lim (wrapL (z i).1) (z i).2|
      else 0) ≤
      D.Mbar ^ s * (D.εHS ^ θ + R ^ s * (5 * (s : ℝ) ^ 2 * D.εHS ^ 3)) +
      (s : ℝ) * M1 ^ (s - 1) * E1 := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL
  let n : Vel → Vel → ℝ := rescaledBoltzmann L D.Mbar F' (t / L)
  have hLt : L * (t / L) = t := mul_div_cancel₀ _ hL.ne'
  have hF_wrap : ∀ x : Vel, F' t (L * x 0) = F' t (wrapL x) := fun x => by
    dsimp only [wrapL]; split_ifs
    · rfl
    · have := hF'p (L * x 0 - L); simpa only [sub_add_cancel] using this
  have hn_eq : ∀ x v, n x v = D.Mbar⁻¹ * F' t (wrapL x) v := fun x v => by
    dsimp only [n, rescaledBoltzmann]; rw [hLt, hF_wrap x]
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  let A : Vel × Vel → ℝ := fun p => F' t (wrapL p.1) p.2
  let Bfn : Vel × Vel → ℝ := fun p => G_lim (wrapL p.1) p.2
  have hAm : Measurable A := hF'm.comp (hwrap_m.prodMap measurable_id)
  have hBm : Measurable Bfn := hGm.comp (hwrap_m.prodMap measurable_id)
  have hn_nn : ∀ x v, 0 ≤ n x v := fun x v => by
    rw [hn_eq]; exact mul_nonneg (inv_nonneg.mpr hM.le) (hF'nn _ _)
  obtain ⟨hμ1, _, _⟩ := micro_maxwellian_moments_int hU
  obtain ⟨hw1, _⟩ := micro_poly_weightQ_int hq Ubar.bulkVel
  have hdom_v : Integrable (fun v : Vel => localMaxwellian Ubar v + B * (weightQ q Ubar.bulkVel v)⁻¹) := by
    have hwinv : Integrable (fun v : Vel => (weightQ q Ubar.bulkVel v)⁻¹) :=
      hw1.mono' (Real.continuous_exp.measurable.comp (by fun_prop)).inv.aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          unfold weightQ
          rw [Real.norm_of_nonneg (inv_nonneg.mpr (Real.exp_pos _).le)]
          nlinarith [sq_nonneg ‖v‖, inv_nonneg.mpr (Real.exp_pos (q * ‖v - Ubar.bulkVel • e1‖ ^ 2)).le])
    exact hμ1.add (hwinv.const_mul B)
  have hAi : Integrable A microPhaseMeasure := by
    have hdom_p : Integrable (fun p : Vel × Vel =>
        localMaxwellian Ubar p.2 + B * (weightQ q Ubar.bulkVel p.2)⁻¹) microPhaseMeasure := by
      have h := (integrable_const (μ := volume.restrict unitCube3) (1 : ℝ)).mul_prod hdom_v
      simpa [microPhaseMeasure] using h
    refine hdom_p.mono' hAm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (hF'nn _ _)]
    have h1 := hF'b (wrapL p.1) p.2
    have hw : 0 < weightQ q Ubar.bulkVel p.2 := Real.exp_pos _
    have h2 : |F' t (wrapL p.1) p.2 - localMaxwellian Ubar p.2| ≤ B * (weightQ q Ubar.bulkVel p.2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]; exact h1
    linarith [(abs_le.mp h2).2]
  have hn_int : Integrable (Function.uncurry n) microPhaseMeasure := by
    have heq : Function.uncurry n = fun p => D.Mbar⁻¹ * A p := funext fun p => hn_eq p.1 p.2
    rw [heq]; exact hAi.const_mul D.Mbar⁻¹
  have hA_mass : (∫ p : Vel × Vel, |A p| ∂microPhaseMeasure) = D.Mbar := by
    have hnn : (fun p : Vel × Vel => |A p|) = A := funext fun p => abs_of_nonneg (hF'nn _ _)
    rw [hnn]
    change (∫ p : Vel × Vel, A p ∂((volume.restrict unitCube3).prod volume)) = D.Mbar
    rw [MeasureTheory.integral_prod A hAi]
    let f : ℝ → ℝ := fun y => ∫ v : Vel, F' t y v
    have hfm : Measurable f := hF'm.stronglyMeasurable.integral_prod_right'.measurable
    have hfi : IntegrableOn f (Set.Icc (-(L / 2)) (L / 2)) volume := by
      refine (integrableOn_const (C := D.Mbar * R) (hs := by simp)).mono'
        hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (integral_nonneg fun v => hF'nn y v)]
      exact hF'rho y
    have hwrap_eq := micro_wrapL_integral hL hfm hfi
    change (∫ x in unitCube3, f (wrapL x)) = D.Mbar
    rw [hwrap_eq, hF'mass]; field_simp [hL.ne']
  have hn_mass : (∫ x in unitCube3, ∫ v : Vel, n x v) = 1 := by
    have hprod_n : (∫ p : Vel × Vel, n p.1 p.2 ∂((volume.restrict unitCube3).prod volume)) =
        ∫ x in unitCube3, ∫ v : Vel, n x v :=
      MeasureTheory.integral_prod (Function.uncurry n) hn_int
    rw [← hprod_n]
    change (∫ p : Vel × Vel, n p.1 p.2 ∂microPhaseMeasure) = 1
    have heq : (fun p : Vel × Vel => n p.1 p.2) = fun p => D.Mbar⁻¹ * |A p| :=
      funext fun p => by rw [hn_eq, abs_of_nonneg (hF'nn _ _)]
    rw [heq, integral_const_mul, hA_mass, inv_mul_cancel₀ hM.ne']
  have hn_rho : ∀ x ∈ unitCube3, (∫ v : Vel, n x v) ≤ R := fun x _ => by
    have heq : n x = fun v => D.Mbar⁻¹ * F' t (wrapL x) v := funext fun v => hn_eq x v
    rw [heq, integral_const_mul]
    calc D.Mbar⁻¹ * (∫ v : Vel, F' t (wrapL x) v) ≤ D.Mbar⁻¹ * (D.Mbar * R) :=
          mul_le_mul_of_nonneg_left (hF'rho _) (inv_nonneg.mpr hM.le)
      _ = R := by field_simp [hM.ne']
  obtain ⟨hexcl_i, hexcl_le⟩ := micro_exclusion_bound_scaled hU hehs hehs1 hR hn_nn hn_int hn_mass hn_rho (s := s)
  obtain ⟨htel_i, htel_le⟩ := micro_s_product_telescoping s hM1 hE1 hAm hBm hAi hG_int
    (hA_mass.le.trans hF_M1) hG_M1 hFG_E1
  have hMpow_nn : 0 ≤ D.Mbar ^ s := pow_nonneg hM.le s
  let termC : (Fin s → Vel × Vel) → ℝ := fun z =>
    D.Mbar ^ s * (if ∀ i, (z i).1 ∈ unitCube3 then
      |D.corrFn s (t / L) z -
        (if z ∈ hardSphereDomain s D.εHS
         then ∏ i : Fin s, n (z i).1 (z i).2 else 0)|
    else 0)
  let termE : (Fin s → Vel × Vel) → ℝ := fun z =>
    D.Mbar ^ s * (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s D.εHS
      then ∏ i : Fin s, n (z i).1 (z i).2 else 0)
  let termT : (Fin s → Vel × Vel) → ℝ := fun z =>
    if ∀ i, (z i).1 ∈ unitCube3 then |∏ i : Fin s, A (z i) - ∏ i : Fin s, Bfn (z i)| else 0
  have hC_i : Integrable termC := hchaos_int.const_mul (D.Mbar ^ s)
  have hE_i : Integrable termE := hexcl_i.const_mul (D.Mbar ^ s)
  have hdom_int : Integrable (fun z => termC z + termE z + termT z) :=
    (hC_i.add hE_i).add htel_i
  have hmeas_lhs : Measurable (fun z : Fin s → Vel × Vel =>
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, Bfn (z i)| else 0) := by
    have hset : MeasurableSet {z : Fin s → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} := by
      have : {z : Fin s → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} =
          ⋂ i : Fin s, (fun z : Fin s → Vel × Vel => (z i).1) ⁻¹' unitCube3 := by ext z; simp
      rw [this]
      exact MeasurableSet.iInter fun i =>
        micro_cube_measurable.preimage (measurable_fst.comp (measurable_pi_apply i))
    have hmB : Measurable (fun z : Fin s → Vel × Vel => ∏ i : Fin s, Bfn (z i)) :=
      Finset.measurable_prod _ fun i _ => hBm.comp (measurable_pi_apply i)
    exact Measurable.ite hset (continuous_abs.measurable.comp ((measurable_const.mul hf_m).sub hmB)) measurable_const
  have hpt : ∀ z : Fin s → Vel × Vel,
      (if ∀ i, (z i).1 ∈ unitCube3 then
        |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, Bfn (z i)| else 0) ≤
      termC z + termE z + termT z := by
    intro z
    dsimp only [termC, termE, termT]
    by_cases hz : ∀ i, (z i).1 ∈ unitCube3
    · rw [if_pos hz, if_pos hz, if_pos hz]
      have hprod_scale : D.Mbar ^ s * (∏ i : Fin s, n (z i).1 (z i).2) = ∏ i : Fin s, A (z i) := by
        calc D.Mbar ^ s * ∏ i : Fin s, n (z i).1 (z i).2
            = (∏ _i : Fin s, D.Mbar) * ∏ i : Fin s, n (z i).1 (z i).2 := by simp
          _ = ∏ i : Fin s, (D.Mbar * n (z i).1 (z i).2) := (Finset.prod_mul_distrib).symm
          _ = ∏ i : Fin s, A (z i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              rw [hn_eq]; dsimp only [A]; field_simp [hM.ne']
      by_cases hD : z ∈ hardSphereDomain s D.εHS
      · rw [if_pos hD, if_neg (fun h => h.2 hD), mul_zero, add_zero]
        have h1 : D.Mbar ^ s * |D.corrFn s (t / L) z - ∏ i : Fin s, n (z i).1 (z i).2| =
            |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, A (z i)| := by
          calc D.Mbar ^ s * |D.corrFn s (t / L) z - ∏ i : Fin s, n (z i).1 (z i).2|
              = |D.Mbar ^ s| * |D.corrFn s (t / L) z - ∏ i : Fin s, n (z i).1 (z i).2| := by
                rw [abs_of_nonneg hMpow_nn]
            _ = |D.Mbar ^ s * (D.corrFn s (t / L) z - ∏ i : Fin s, n (z i).1 (z i).2)| := (abs_mul _ _).symm
            _ = |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, A (z i)| := by rw [mul_sub, hprod_scale]
        rw [h1]
        exact abs_sub_le _ (∏ i : Fin s, A (z i)) _
      · rw [if_neg hD, if_pos ⟨hz, hD⟩, sub_zero]
        have h1 : D.Mbar ^ s * |D.corrFn s (t / L) z| = |D.Mbar ^ s * D.corrFn s (t / L) z| := by
          calc D.Mbar ^ s * |D.corrFn s (t / L) z|
              = |D.Mbar ^ s| * |D.corrFn s (t / L) z| := by rw [abs_of_nonneg hMpow_nn]
            _ = |D.Mbar ^ s * D.corrFn s (t / L) z| := (abs_mul _ _).symm
        have h2 : D.Mbar ^ s * ∏ i : Fin s, n (z i).1 (z i).2 = |∏ i : Fin s, A (z i)| := by
          rw [hprod_scale, abs_of_nonneg (Finset.prod_nonneg fun i _ => hF'nn _ _)]
        rw [h1, h2]
        have htri1 := abs_sub_le (D.Mbar ^ s * D.corrFn s (t / L) z) (∏ i : Fin s, A (z i)) (∏ i : Fin s, Bfn (z i))
        have htri2 := abs_sub_le (D.Mbar ^ s * D.corrFn s (t / L) z) 0 (∏ i : Fin s, A (z i))
        simp only [sub_zero, zero_sub, abs_neg] at htri2
        linarith
    · rw [if_neg hz, if_neg hz, if_neg (fun h => hz h.1), if_neg hz]; simp
  have hlhs_int : Integrable (fun z : Fin s → Vel × Vel =>
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, Bfn (z i)| else 0) :=
    hdom_int.mono' hmeas_lhs.aestronglyMeasurable (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_of_nonneg (by split_ifs; exact abs_nonneg _; rfl)]
      exact hpt z)
  have hint_split : (∫ z, (termC z + termE z + termT z)) =
      (∫ z, termC z) + (∫ z, termE z) + (∫ z, termT z) := by
    have hCE_i : Integrable (fun z => termC z + termE z) := hC_i.add hE_i
    have h1 := integral_add hCE_i htel_i
    have h2 := integral_add hC_i hE_i
    exact h1.trans (congrArg (· + ∫ z, termT z) h2)
  have hC_le : (∫ z, termC z) ≤ D.Mbar ^ s * D.εHS ^ θ := by
    dsimp only [termC]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hchaos hMpow_nn
  have hE_le : (∫ z, termE z) ≤ D.Mbar ^ s * (R ^ s * (5 * (s : ℝ) ^ 2 * D.εHS ^ 3)) := by
    dsimp only [termE]; rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hexcl_le hMpow_nn
  calc (∫ z : Fin s → Vel × Vel,
        if ∀ i, (z i).1 ∈ unitCube3 then
          |D.Mbar ^ s * D.corrFn s (t / L) z - ∏ i : Fin s, Bfn (z i)| else 0)
      ≤ ∫ z, (termC z + termE z + termT z) := integral_mono hlhs_int hdom_int hpt
    _ = (∫ z, termC z) + (∫ z, termE z) + (∫ z, termT z) := hint_split
    _ ≤ D.Mbar ^ s * D.εHS ^ θ + D.Mbar ^ s * (R ^ s * (5 * (s : ℝ) ^ 2 * D.εHS ^ 3)) +
        (s : ℝ) * M1 ^ (s - 1) * E1 := add_le_add (add_le_add hC_le hE_le) htel_le
    _ = _ := by ring

/-! ### 5. Hydrodynamic `L^1` Distance on `unitCube3 × Vel` & Initial-Layer Helpers -/

lemma micro_L1_phase_from_hyd {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q L E_def E_ck : ℝ} (hL : 0 < L) (hE_def : 0 ≤ E_def) (hE_ck : 0 ≤ E_ck)
    (Cw CH : ℝ) (hCH : 0 < CH)
    (hCw_pf : ∀ {f : Vel → ℝ} {B' : ℝ}, 0 ≤ B' → Measurable f →
      (∀ᵐ v : Vel, weightQ q Ubar.bulkVel v * |f v| ≤ B') →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ Cw * B')
    (hCH_pf : ∀ {f : Vel → ℝ}, Measurable f →
      Integrable (fun v : Vel => (f v) ^ 2 / localMaxwellian Ubar v) →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ CH * normH (localMaxwellian Ubar) f)
    {F' FR G_lim : ℝ → Vel → ℝ}
    (hF'm : Measurable (Function.uncurry F'))
    (hFRm : Measurable (Function.uncurry FR))
    (hGm : Measurable (Function.uncurry G_lim))
    (hdef : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 → weightQ q Ubar.bulkVel p.2 * |F' p.1 p.2 - FR p.1 p.2| ≤ E_def)
    (hH_int : ∀ᵐ x : ℝ, Integrable (fun v : Vel =>
      (FR x v - G_lim x v) ^ 2 / localMaxwellian Ubar v))
    (hH_L1_int : Integrable (fun x : ℝ => normH (localMaxwellian Ubar) (fun v => FR x v - G_lim x v)))
    (hH_L1 : normL1XH Set.univ (localMaxwellian Ubar) (fun x v => FR x v - G_lim x v) ≤ E_ck) :
    let wrapL := fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    Integrable (fun p : Vel × Vel => F' (wrapL p.1) p.2 - G_lim (wrapL p.1) p.2) microPhaseMeasure ∧
    (∫ p : Vel × Vel, |F' (wrapL p.1) p.2 - G_lim (wrapL p.1) p.2| ∂microPhaseMeasure) ≤
      Cw * E_def + CH * L⁻¹ * E_ck := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL
  let μ := localMaxwellian Ubar
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  have hF'x_m : ∀ x, Measurable (F' x) := fun x =>
    hF'm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hFRx_m : ∀ x, Measurable (FR x) := fun x =>
    hFRm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hGx_m : ∀ x, Measurable (G_lim x) := fun x =>
    hGm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hdef_ae : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      |x| ≤ L / 2 → weightQ q Ubar.bulkVel v * |F' x v - FR x v| ≤ E_def :=
    Measure.ae_ae_of_ae_prod hdef
  have hslice : ∀ᵐ x : ℝ, x ∈ Set.Icc (-(L / 2)) (L / 2) →
      Integrable (fun v : Vel => |F' x v - G_lim x v|) ∧
      (∫ v : Vel, |F' x v - G_lim x v|) ≤
        Cw * E_def + CH * normH μ (fun v => FR x v - G_lim x v) := by
    filter_upwards [hdef_ae, hH_int] with x hx_def hx_H hxI
    have hx_abs : |x| ≤ L / 2 := abs_le.mpr hxI
    have hdef_v : ∀ᵐ v : Vel, weightQ q Ubar.bulkVel v * |(|F' x v - FR x v|)| ≤ E_def :=
      hx_def.mono fun v hv => by rw [abs_abs]; exact hv hx_abs
    obtain ⟨hd1, _, _, hdn⟩ := hCw_pf hE_def
      (continuous_abs.measurable.comp ((hF'x_m x).sub (hFRx_m x))) hdef_v
    have hH_abs : Integrable (fun v : Vel => (|FR x v - G_lim x v|) ^ 2 / μ v) := by
      simpa only [sq_abs] using hx_H
    obtain ⟨hr1, _, _, hrn⟩ := hCH_pf (continuous_abs.measurable.comp ((hFRx_m x).sub (hGx_m x))) hH_abs
    change (moments (fun v => |FR x v - G_lim x v|)).norm ≤ CH * normH μ (fun v => |FR x v - G_lim x v|) at hrn
    have hnorm_H_eq : normH μ (fun v => |FR x v - G_lim x v|) = normH μ (fun v => FR x v - G_lim x v) := by
      unfold normH normHsq; simp only [sq_abs]
    rw [hnorm_H_eq] at hrn
    have hd1_le : (∫ v : Vel, |F' x v - FR x v|) ≤ Cw * E_def := by
      have hρ : |(moments (fun v => |F' x v - FR x v|)).ρ| ≤ (moments (fun v => |F' x v - FR x v|)).norm := by
        unfold EulerState.norm; linarith [abs_nonneg (moments (fun v => |F' x v - FR x v|)).m,
          abs_nonneg (moments (fun v => |F' x v - FR x v|)).E]
      have hnn : 0 ≤ (moments (fun v => |F' x v - FR x v|)).ρ := integral_nonneg fun _ => abs_nonneg _
      rw [abs_of_nonneg hnn] at hρ
      exact hρ.trans hdn
    have hr1_le : (∫ v : Vel, |FR x v - G_lim x v|) ≤ CH * normH μ (fun v => FR x v - G_lim x v) := by
      have hρ : |(moments (fun v => |FR x v - G_lim x v|)).ρ| ≤ (moments (fun v => |FR x v - G_lim x v|)).norm := by
        unfold EulerState.norm; linarith [abs_nonneg (moments (fun v => |FR x v - G_lim x v|)).m,
          abs_nonneg (moments (fun v => |FR x v - G_lim x v|)).E]
      have hnn : 0 ≤ (moments (fun v => |FR x v - G_lim x v|)).ρ := integral_nonneg fun _ => abs_nonneg _
      rw [abs_of_nonneg hnn] at hρ
      exact hρ.trans hrn
    have htri_i : Integrable (fun v : Vel => |F' x v - G_lim x v|) :=
      (hd1.add hr1).mono' (continuous_abs.measurable.comp ((hF'x_m x).sub (hGx_m x))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact abs_sub_le _ (FR x v) _)
    refine ⟨htri_i, ?_⟩
    calc (∫ v : Vel, |F' x v - G_lim x v|)
        ≤ ∫ v : Vel, (|F' x v - FR x v| + |FR x v - G_lim x v|) :=
          integral_mono htri_i (hd1.add hr1) fun v => abs_sub_le _ (FR x v) _
      _ = (∫ v : Vel, |F' x v - FR x v|) + (∫ v : Vel, |FR x v - G_lim x v|) := integral_add hd1 hr1
      _ ≤ Cw * E_def + CH * normH μ (fun v => FR x v - G_lim x v) := add_le_add hd1_le hr1_le
  let d : ℝ → ℝ := fun y => ∫ v : Vel, |F' y v - G_lim y v|
  have hdm : Measurable d :=
    (continuous_abs.measurable.comp (hF'm.sub hGm)).stronglyMeasurable.integral_prod_right'.measurable
  let I := Set.Icc (-(L / 2)) (L / 2)
  have hdom : IntegrableOn (fun y => Cw * E_def + CH * normH μ (fun v => FR y v - G_lim y v)) I volume :=
    (integrableOn_const (by simp [I])).add (hH_L1_int.const_mul CH).integrableOn
  have hdi : IntegrableOn d I volume :=
    hdom.mono' hdm.aestronglyMeasurable (by
      filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem measurableSet_Icc] with y hy hyI
      rw [Real.norm_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
      exact (hy hyI).2)
  have hd_le : (∫ y in I, d y) ≤ Cw * L * E_def + CH * E_ck := by
    have hle := integral_mono_ae hdi hdom (by
      filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem measurableSet_Icc] with y hy hyI
      exact (hy hyI).2)
    rw [integral_add (integrableOn_const (by simp [I])) (hH_L1_int.const_mul CH).integrableOn,
      setIntegral_const, smul_eq_mul, integral_const_mul] at hle
    have hvol : volume.real I = L := by
      simp only [I, measureReal_def, Real.volume_Icc, show L / 2 - -(L / 2) = L by ring,
        ENNReal.toReal_ofReal hL.le]
    rw [hvol] at hle
    have hL1_sub : (∫ y in I, normH μ (fun v => FR y v - G_lim y v)) ≤ E_ck := by
      calc (∫ y in I, normH μ (fun v => FR y v - G_lim y v))
          ≤ ∫ y, normH μ (fun v => FR y v - G_lim y v) :=
            setIntegral_le_integral hH_L1_int (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
        _ = normL1XH Set.univ μ (fun y v => FR y v - G_lim y v) := by
            unfold normL1XH; rw [Measure.restrict_univ]
        _ ≤ E_ck := hH_L1
    nlinarith
  have hwrap_map := micro_wrapL_map_eq hL
  have hdiff_m : Measurable (fun p : Vel × Vel => F' (wrapL p.1) p.2 - G_lim (wrapL p.1) p.2) :=
    (hF'm.comp (hwrap_m.prodMap measurable_id)).sub (hGm.comp (hwrap_m.prodMap measurable_id))
  have hwrap_slice : ∀ᵐ x ∂(volume.restrict unitCube3),
      Integrable (fun v : Vel => F' (wrapL x) v - G_lim (wrapL x) v) := by
    have hae_I : ∀ᵐ y ∂(volume.restrict I), Integrable (fun v : Vel => |F' y v - G_lim y v|) := by
      filter_upwards [ae_restrict_of_ae hslice, ae_restrict_mem measurableSet_Icc] with y hy hyI
      exact (hy hyI).1
    have hae_map : ∀ᵐ y ∂(Measure.map wrapL (volume.restrict unitCube3)),
        Integrable (fun v : Vel => |F' y v - G_lim y v|) := by
      rw [hwrap_map]; exact Measure.ae_smul_measure hae_I _
    filter_upwards [ae_of_ae_map hwrap_m.aemeasurable hae_map] with x hx
    exact hx.mono' ((hF'x_m (wrapL x)).sub (hGx_m (wrapL x))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by rw [Real.norm_eq_abs])
  have hd_wrap_int : Integrable (fun x : Vel => ∫ v : Vel, ‖F' (wrapL x) v - G_lim (wrapL x) v‖)
      (volume.restrict unitCube3) := by
    have heq : (fun x : Vel => ∫ v : Vel, ‖F' (wrapL x) v - G_lim (wrapL x) v‖) =
        fun x : Vel => d (wrapL x) := funext fun x => by simp only [d, Real.norm_eq_abs]
    rw [heq]
    have hdi_smul : Integrable d (Measure.map wrapL (volume.restrict unitCube3)) := by
      rw [hwrap_map]
      exact hdi.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hdm.aestronglyMeasurable hwrap_m.aemeasurable).mp hdi_smul
  have hprod_int : Integrable (fun p : Vel × Vel => F' (wrapL p.1) p.2 - G_lim (wrapL p.1) p.2) microPhaseMeasure :=
    (MeasureTheory.integrable_prod_iff hdiff_m.aestronglyMeasurable).mpr ⟨hwrap_slice, hd_wrap_int⟩
  refine ⟨hprod_int, ?_⟩
  change (∫ p : Vel × Vel, |F' (wrapL p.1) p.2 - G_lim (wrapL p.1) p.2|
    ∂((volume.restrict unitCube3).prod volume)) ≤ _
  rw [MeasureTheory.integral_prod _ hprod_int.abs]
  change (∫ x in unitCube3, d (wrapL x)) ≤ _
  rw [micro_wrapL_integral hL hdm hdi]
  calc L⁻¹ * ∫ y in I, d y ≤ L⁻¹ * (Cw * L * E_def + CH * E_ck) :=
        mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr hL.le)
    _ = Cw * E_def + CH * L⁻¹ * E_ck := by field_simp [hL.ne']

/-! ### 6. Initial-Layer Vanishing for Exact Maxwellians & Exponential `L^1` Decay -/

lemma micro_initLayer_zero_of_maxwellian {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ} (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    {U0 : ℝ → EulerState} {δ : ℝ}
    (hδ : 0 ≤ δ) (hδck : δ ≤ ck.δCK)
    (hU_phys : ∀ x, (U0 x).IsPhysical)
    (hG0_m : Measurable (Function.uncurry (fun x v => localMaxwellian (U0 x) v)))
    (hG0_ev : ∀ x, IsTransverselyEven (fun v => localMaxwellian (U0 x) v))
    (hG0_nn : ∀ x v, 0 ≤ localMaxwellian (U0 x) v)
    (hG0_K : HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2)
      (fun x v => localMaxwellian (U0 x) v) δ)
    {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ∀ᵐ v : Vel, ck.initLayer (fun y w => localMaxwellian (U0 y) w) s x v = 0 := by
  let G0 : ℝ → Vel → ℝ := fun y w => localMaxwellian (U0 y) w
  have hlay := (ck.thm2_1_layer hδ hδck hG0_m hG0_ev hG0_nn hG0_K s hs).2 x
  have hmom : moments (G0 x) = U0 x := moments_localMaxwellian (hU_phys x)
  have hdiff0 : (fun v => G0 x v - localMaxwellian (moments (G0 x)) v) = fun _ => 0 := by
    funext v; rw [hmom]; dsimp [G0]; ring
  have hnorm0 : normHbeta (localMaxwellian Ubar) (3 * ϱ / 2)
      (fun v => G0 x v - localMaxwellian (moments (G0 x)) v) = 0 := by
    rw [hdiff0]; unfold normHbeta; simp
  have hle0 : normHbeta (localMaxwellian Ubar) (3 * ϱ / 2) (ck.initLayer G0 s x) ≤ 0 := by
    have := hlay.2.2.2; rw [hnorm0, mul_zero] at this; exact this
  have hsq0 : (∫ v : Vel, Real.exp (3 * ϱ * ‖v‖ ^ 2) *
      (ck.initLayer G0 s x v) ^ 2 / localMaxwellian Ubar v) = 0 := by
    have hnn : 0 ≤ ∫ v : Vel, Real.exp (3 * ϱ * ‖v‖ ^ 2) *
        (ck.initLayer G0 s x v) ^ 2 / localMaxwellian Ubar v :=
      integral_nonneg fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [localMaxwellian]; positivity
    have hsqrt0 : Real.sqrt (∫ v : Vel, Real.exp (2 * (3 * ϱ / 2) * ‖v‖ ^ 2) *
        (ck.initLayer G0 s x v) ^ 2 / localMaxwellian Ubar v) ≤ 0 := hle0
    have h2 : (2 : ℝ) * (3 * ϱ / 2) = 3 * ϱ := by ring
    rw [h2] at hsqrt0
    exact le_antisymm (Real.sqrt_eq_zero'.mp (le_antisymm hsqrt0 (Real.sqrt_nonneg _))) hnn
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun v => by
    have := hU.1; have := micro_temperature hU; dsimp [localMaxwellian]; positivity)
    hlay.2.2.1).mp hsq0
  filter_upwards [hae0] with v hv
  have hμp : 0 < localMaxwellian Ubar v := by
    have := hU.1; have := micro_temperature hU; dsimp [localMaxwellian]; positivity
  have hexp : 0 < Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.exp_pos _
  have hsqv : (ck.initLayer G0 s x v) ^ 2 = 0 := by
    have h1 := (div_eq_zero_iff.mp hv).resolve_right hμp.ne'
    exact (mul_eq_zero.mp h1).resolve_left hexp.ne'
  exact sq_eq_zero_iff.mp hsqv

/-! ### 7. 3D Physical Moments and Transversely Averaged Physical Moments (v2 eq. 1.19 & Thm 1.3(ii)) -/

lemma micro_physical_moments_and_transverse {Ω : Type u} [MeasurableSpace Ω]
    {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {D : HardSphereData Ω} {F' : ℝ → ℝ → Vel → ℝ} {U : ℝ → EulerState}
    {q B L t E_mom E_hyd δM : ℝ}
    (hL : 0 < L) (hM : 0 < D.Mbar) (hB : 0 ≤ B) (hq : 0 < q)
    (hEmom : 0 ≤ E_mom) (hEhyd : 0 ≤ E_hyd) (hδM : 0 ≤ δM)
    (hF'm : Measurable (Function.uncurry (F' t)))
    (hF'p : IsPeriodic1D L (F' t))
    (hF'b : ∀ x v, weightQ q Ubar.bulkVel v * |F' t x v - localMaxwellian Ubar v| ≤ B)
    (hUm : Measurable (fun x => (U x).ρ) ∧ Measurable (fun x => (U x).m) ∧ Measurable (fun x => (U x).E))
    (hU_ball : ∀ x, (U x - Ubar).norm ≤ δM)
    (hf1_m : Measurable (D.corrFn 1 (t / L)))
    (hmom1_int : Integrable (fun p : Vel × Vel =>
      (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => p) - rescaledBoltzmann L D.Mbar F' (t / L) p.1 p.2|)
      microPhaseMeasure)
    (hmom1 : (∫ x in unitCube3, ∫ v : Vel,
      (1 + ‖v‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => (x, v)) -
        rescaledBoltzmann L D.Mbar F' (t / L) x v|) ≤ E_mom)
    (hL1_int : IntegrableOn (fun x => (moments (F' t x) - U x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume)
    (hL1 : (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' t x) - U x).norm) ≤ E_hyd) :
    let wrapL := fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    let unwrapL := fun x1 : ℝ => if 0 ≤ x1 then x1 / L else x1 / L + 1
    let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))
    let mTrans := fun x1 : ℝ =>
      (⟨∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).ρ,
        ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).m,
        ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).E⟩ : EulerState)
    L * (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm) ≤ 2 * D.Mbar * L * E_mom + E_hyd ∧
    (∫ x1 in Set.Icc (-(L / 2)) (L / 2), (mTrans x1 - U x1).norm) ≤
      2 * D.Mbar * L * E_mom + E_hyd := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL unwrapL mPhys mTrans
  have hLt : L * (t / L) = t := mul_div_cancel₀ _ hL.ne'
  have hF_wrap : ∀ x : Vel, F' t (L * x 0) = F' t (wrapL x) := fun x => by
    dsimp only [wrapL]; split_ifs
    · rfl
    · have := hF'p (L * x 0 - L); simpa only [sub_add_cancel] using this
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  obtain ⟨Cw, hCw, hCw_pf⟩ := micro_weightQ_moments_const hU hq
  obtain ⟨hμ1, hμ2, hμ3⟩ := micro_maxwellian_moments_int hU
  have hF'x_int : ∀ y, Integrable (F' t y) ∧ Integrable (fun v => v 0 * F' t y v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' t y v) := fun y => by
    have hmy : Measurable (F' t y) := hF'm.comp (show Measurable (fun v : Vel => (y, v)) by fun_prop)
    have hd := hCw_pf hB (hmy.sub (micro_maxwellian_meas Ubar))
      (Filter.Eventually.of_forall fun v => hF'b y v)
    have h1 : F' t y = fun v => (F' t y v - localMaxwellian Ubar v) + localMaxwellian Ubar v := by funext v; ring
    have h2 : (fun v => v 0 * F' t y v) =
        fun v => v 0 * (F' t y v - localMaxwellian Ubar v) + v 0 * localMaxwellian Ubar v := by funext v; ring
    have h3 : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' t y v) =
        fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (F' t y v - localMaxwellian Ubar v) +
          (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian Ubar v := by funext v; ring
    exact ⟨by rw [h1]; exact hd.1.add hμ1, by rw [h2]; exact hd.2.1.add hμ2,
      by rw [h3]; exact hd.2.2.1.add hμ3⟩
  have hf1_p_m : Measurable (fun p : Vel × Vel => D.Mbar * D.corrFn 1 (t / L) (fun _ => p)) := by
    have hconst_pi : Measurable (fun (p : Vel × Vel) (_ : Fin 1) => p) :=
      measurable_pi_iff.mpr fun _ => measurable_id
    exact measurable_const.mul (hf1_m.comp hconst_pi)
  have hmPhys_m : Measurable (fun x => (mPhys x).ρ) ∧ Measurable (fun x => (mPhys x).m) ∧
      Measurable (fun x => (mPhys x).E) := by
    refine ⟨hf1_p_m.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
    · have h : Measurable (fun p : Vel × Vel => p.2 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => p))) :=
        (((EuclideanSpace.proj 0).continuous.measurable).comp measurable_snd).mul hf1_p_m
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    · have h : Measurable (fun p : Vel × Vel => (1 / 2 : ℝ) * ‖p.2‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => p))) :=
        (measurable_const.mul (measurable_snd.norm.pow_const 2)).mul hf1_p_m
      exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hmomF_m : Measurable (fun y => (moments (F' t y)).ρ) ∧
      Measurable (fun y => (moments (F' t y)).m) ∧
      Measurable (fun y => (moments (F' t y)).E) := by
    refine ⟨hF'm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
    · have h : Measurable (fun p : ℝ × Vel => p.2 0 * F' t p.1 p.2) :=
        (((EuclideanSpace.proj 0).continuous.measurable).comp measurable_snd).mul hF'm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    · have h : Measurable (fun p : ℝ × Vel => (1 / 2 : ℝ) * ‖p.2‖ ^ 2 * F' t p.1 p.2) :=
        (measurable_const.mul (measurable_snd.norm.pow_const 2)).mul hF'm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hslice_mom : ∀ᵐ x ∂(volume.restrict unitCube3),
      (mPhys x - moments (F' t (wrapL x))).norm ≤
        2 * D.Mbar * ∫ v : Vel, (1 + ‖v‖ ^ 2) *
          |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v| := by
    filter_upwards [hmom1_int.prod_right_ae] with x hx
    have hdiff_i : Integrable (fun v : Vel => (1 + ‖v‖ ^ 2) *
        |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) := by
      have heq : (fun v : Vel => (1 + ‖v‖ ^ 2) *
          |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) =
          fun v => D.Mbar * ((1 + ‖v‖ ^ 2) *
            |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v|) := by
        funext v
        dsimp only [rescaledBoltzmann]; rw [hLt, hF_wrap x]
        have : D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v =
            D.Mbar * (D.corrFn 1 (t / L) (fun _ => (x, v)) - D.Mbar⁻¹ * F' t (wrapL x) v) := by
          field_simp [hM.ne']
        rw [this, abs_mul, abs_of_pos hM]; ring
      rw [heq]; exact hx.const_mul D.Mbar
    have hpm : Measurable (fun v : Vel => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v))) :=
      hf1_p_m.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
    have hfm : Measurable (F' t (wrapL x)) :=
      hF'm.comp (show Measurable (fun v : Vel => (wrapL x, v)) by fun_prop)
    have hd1 : Integrable (fun v : Vel => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v) :=
      hdiff_i.mono' (hpm.sub hfm).aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs]; nlinarith [sq_nonneg ‖v‖, abs_nonneg (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)])
    have hd2 : Integrable (fun v : Vel => v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)) :=
      hdiff_i.mono' (((EuclideanSpace.proj 0).continuous.measurable).mul (hpm.sub hfm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_mul]
          have hv : |v 0| ≤ 1 + ‖v‖ ^ 2 := (micro_vel_coord_le v).1
          exact mul_le_mul_of_nonneg_right hv (abs_nonneg _))
    have hd3 : Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)) :=
      hdiff_i.mono' ((measurable_const.mul (continuous_norm.measurable.pow_const 2)).mul (hpm.sub hfm)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2)]
          exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖v‖]) (abs_nonneg _))
    have hf1_int1 : Integrable (fun v : Vel => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v))) := by
      have : (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v))) =
          fun v => (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v) + F' t (wrapL x) v := by funext v; ring
      rw [this]; exact hd1.add (hF'x_int (wrapL x)).1
    have hf1_int2 : Integrable (fun v : Vel => v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))) := by
      have : (fun v => v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))) =
          fun v => v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v) + v 0 * F' t (wrapL x) v := by funext v; ring
      rw [this]; exact hd2.add (hF'x_int (wrapL x)).2.1
    have hf1_int3 : Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))) := by
      have : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))) =
          fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v) +
            (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' t (wrapL x) v := by funext v; ring
      rw [this]; exact hd3.add (hF'x_int (wrapL x)).2.2
    have hsub := micro_moments_sub hf1_int1 hf1_int2 hf1_int3
      (hF'x_int (wrapL x)).1 (hF'x_int (wrapL x)).2.1 (hF'x_int (wrapL x)).2.2
    have hmeq : mPhys x - moments (F' t (wrapL x)) =
        moments (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v) := hsub.symm
    rw [hmeq]
    unfold EulerState.norm moments
    dsimp only
    have h1 : |∫ v : Vel, (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)| ≤
        ∫ v : Vel, |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| :=
      abs_integral_le_integral_abs
    have h2 : |∫ v : Vel, v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)| ≤
        ∫ v : Vel, |v 0| * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| :=
      abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun v => abs_mul _ _))
    have h3 : |∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)| ≤
        ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| :=
      abs_integral_le_integral_abs.trans_eq (integral_congr_ae (Filter.Eventually.of_forall fun v => by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 by positivity)]))
    have hi2' : Integrable (fun v : Vel => |v 0| * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) := by
      simpa only [abs_mul] using hd2.abs
    have hi3' : Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) :=
      hd3.abs.congr (Filter.Eventually.of_forall fun v => by
        simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 by positivity)])
    have h12_i : Integrable (fun v : Vel =>
        |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| +
        |v 0| * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) :=
      hd1.abs.add hi2'
    have hsum_v :
        (∫ v : Vel, |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) +
        (∫ v : Vel, |v 0| * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) +
        (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) =
        ∫ v : Vel, (1 + |v 0| + (1 / 2 : ℝ) * ‖v‖ ^ 2) *
          |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| := by
      rw [← integral_add hd1.abs hi2', ← integral_add h12_i hi3']
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => by ring)
    have hsum_i : Integrable (fun v : Vel => (1 + |v 0| + (1 / 2 : ℝ) * ‖v‖ ^ 2) *
        |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) :=
      (h12_i.add hi3').congr (Filter.Eventually.of_forall fun v => by dsimp only [Pi.add_apply]; ring)
    calc |∫ v : Vel, (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)| +
          |∫ v : Vel, v 0 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)| +
          |∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)|
        ≤ (∫ v : Vel, |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) +
          (∫ v : Vel, |v 0| * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) +
          (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) :=
          add_le_add (add_le_add h1 h2) h3
      _ = ∫ v : Vel, (1 + |v 0| + (1 / 2 : ℝ) * ‖v‖ ^ 2) *
            |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v| := hsum_v
      _ ≤ ∫ v : Vel, 2 * ((1 + ‖v‖ ^ 2) *
            |D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v|) := by
          refine integral_mono hsum_i (hdiff_i.const_mul 2) fun v => ?_
          have hv0 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
          have hv : |v 0| ≤ (1 / 2 : ℝ) + (1 / 2 : ℝ) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg (‖v‖ - 1)]
          nlinarith [abs_nonneg (D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v)]
      _ = 2 * D.Mbar * ∫ v : Vel, (1 + ‖v‖ ^ 2) *
            |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v| := by
          rw [integral_const_mul, mul_assoc]
          congr 1
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only [rescaledBoltzmann]; rw [hLt, hF_wrap x]
          have : D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)) - F' t (wrapL x) v =
              D.Mbar * (D.corrFn 1 (t / L) (fun _ => (x, v)) - D.Mbar⁻¹ * F' t (wrapL x) v) := by
            field_simp [hM.ne']
          rw [this, abs_mul, abs_of_pos hM]; ring
  have hnorm_FU_m : Measurable (fun y => (moments (F' t y) - U y).norm) := by
    unfold EulerState.norm
    exact (((hmomF_m.1.sub hUm.1).abs).add ((hmomF_m.2.1.sub hUm.2.1).abs)).add
      ((hmomF_m.2.2.sub hUm.2.2).abs)
  have hnorm_PU_m : Measurable (fun x => (mPhys x - U (wrapL x)).norm) := by
    unfold EulerState.norm
    exact (((hmPhys_m.1.sub (hUm.1.comp hwrap_m)).abs).add
      ((hmPhys_m.2.1.sub (hUm.2.1.comp hwrap_m)).abs)).add
      ((hmPhys_m.2.2.sub (hUm.2.2.comp hwrap_m)).abs)
  have hFU_bd : ∀ y, (moments (F' t y) - U y).norm ≤ Cw * B + δM := fun y => by
    have hmy : Measurable (F' t y) := hF'm.comp (show Measurable (fun v : Vel => (y, v)) by fun_prop)
    have hd := hCw_pf hB (hmy.sub (micro_maxwellian_meas Ubar))
      (Filter.Eventually.of_forall fun v => hF'b y v)
    have hsub : moments (F' t y) - Ubar = moments (fun v => F' t y v - localMaxwellian Ubar v) := by
      have hm_eq := micro_moments_sub (hF'x_int y).1 (hF'x_int y).2.1 (hF'x_int y).2.2 hμ1 hμ2 hμ3
      rw [moments_localMaxwellian hU] at hm_eq; exact hm_eq.symm
    have htri := eulerState_norm_triangle (moments (F' t y)) Ubar (U y)
    have hsym : (Ubar - U y).norm = (U y - Ubar).norm := by
      unfold EulerState.norm; change |Ubar.ρ - _| + |Ubar.m - _| + |Ubar.E - _| = _
      rw [abs_sub_comm Ubar.ρ, abs_sub_comm Ubar.m, abs_sub_comm Ubar.E]; rfl
    rw [hsub, hsym] at htri
    exact htri.trans (add_le_add hd.2.2.2 (hU_ball y))
  have hFU_cube_int : IntegrableOn (fun x => (moments (F' t (wrapL x)) - U (wrapL x)).norm) unitCube3 volume :=
    (integrable_const (Cw * B + δM)).mono' (hnorm_FU_m.comp hwrap_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (eulerState_norm_nonneg _)]; exact hFU_bd _)
  have hmom_left_int : IntegrableOn (fun x : Vel =>
      2 * D.Mbar * ∫ v : Vel, (1 + ‖v‖ ^ 2) *
        |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v|)
      unitCube3 volume :=
    hmom1_int.integral_prod_left.const_mul (2 * D.Mbar)
  have hPU_cube_int : IntegrableOn (fun x => (mPhys x - U (wrapL x)).norm) unitCube3 volume :=
    (hmom_left_int.add hFU_cube_int).mono' hnorm_PU_m.aestronglyMeasurable (by
      filter_upwards [hslice_mom] with x hx
      rw [Real.norm_of_nonneg (eulerState_norm_nonneg _)]
      exact (eulerState_norm_triangle (mPhys x) (moments (F' t (wrapL x))) (U (wrapL x))).trans
        (add_le_add hx le_rfl))
  have h3D_bound : L * (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm) ≤ 2 * D.Mbar * L * E_mom + E_hyd := by
    have hcube_le : (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm) ≤
        2 * D.Mbar * E_mom + L⁻¹ * E_hyd := by
      calc (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm)
          ≤ ∫ x in unitCube3,
              ((2 * D.Mbar * ∫ v : Vel, (1 + ‖v‖ ^ 2) *
                |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v|) +
               (moments (F' t (wrapL x)) - U (wrapL x)).norm) :=
            integral_mono_ae hPU_cube_int (hmom_left_int.add hFU_cube_int) (by
              filter_upwards [hslice_mom] with x hx
              exact (eulerState_norm_triangle (mPhys x) (moments (F' t (wrapL x))) (U (wrapL x))).trans
                (add_le_add hx le_rfl))
        _ = 2 * D.Mbar * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 2) *
              |D.corrFn 1 (t / L) (fun _ => (x, v)) - rescaledBoltzmann L D.Mbar F' (t / L) x v|) +
            (∫ x in unitCube3, (moments (F' t (wrapL x)) - U (wrapL x)).norm) := by
            rw [integral_add hmom_left_int hFU_cube_int, integral_const_mul]
        _ ≤ 2 * D.Mbar * E_mom + L⁻¹ * E_hyd := by
            rw [micro_wrapL_integral hL hnorm_FU_m hL1_int]
            exact add_le_add (mul_le_mul_of_nonneg_left hmom1 (by positivity))
              (mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr hL.le))
    calc L * (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm)
        ≤ L * (2 * D.Mbar * E_mom + L⁻¹ * E_hyd) := mul_le_mul_of_nonneg_left hcube_le hL.le
      _ = 2 * D.Mbar * L * E_mom + E_hyd := by field_simp [hL.ne']
  refine ⟨h3D_bound, ?_⟩
  let μ01 : Measure ℝ := volume.restrict (Set.Ico (0 : ℝ) 1)
  haveI : IsFiniteMeasure μ01 := ⟨by simp [μ01, Real.volume_Ico]⟩
  have hμ01_vol : (μ01 Set.univ).toReal = 1 := by simp [μ01, Real.volume_Ico]
  let mkVel : ℝ × (ℝ × ℝ) → Vel := fun p => WithLp.toLp 2 ![p.1, p.2.1, p.2.2]
  have hmk_meas : Measurable mkVel := by
    have hcont : Continuous mkVel :=
      (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        (continuous_pi fun i => by fin_cases i <;> dsimp <;> fun_prop)
    exact hcont.measurable
  have hmk_map : Measure.map mkVel (μ01.prod (μ01.prod μ01)) = volume.restrict unitCube3 := by
    let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
              (MeasurableEquiv.funUnique (Fin 1) ℝ))))
    have hmp1 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have hmp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
    have hmp3 := volume_preserving_funUnique (Fin 1) ℝ
    have hmp23 : MeasurePreserving
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) (MeasurableEquiv.funUnique (Fin 1) ℝ)))
        (volume : Measure (Fin 2 → ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      ((MeasurePreserving.id (volume : Measure ℝ)).prod hmp3).comp hmp2
    have hmp_e3 : MeasurePreserving e3 (volume : Measure (Fin 3 → ℝ))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
      ((MeasurePreserving.id (volume : Measure ℝ)).prod hmp23).comp hmp1
    have hinv : ∀ p : ℝ × (ℝ × ℝ), e3 (WithLp.ofLp (mkVel p)) = p := fun p => by
      rcases p with ⟨a, b, c⟩
      change (![a, b, c] 0, (![b, c] 0, ![c] 0)) = (a, (b, c))
      simp
    have hmp_mk : MeasurePreserving mkVel
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) volume := by
      have hto : MeasurePreserving (fun v : Fin 3 → ℝ => WithLp.toLp 2 v)
          (volume : Measure (Fin 3 → ℝ)) (volume : Measure Vel) :=
        PiLp.volume_preserving_toLp (Fin 3)
      have hsym : MeasurePreserving (fun p : ℝ × (ℝ × ℝ) => WithLp.toLp 2 (e3.symm p))
          ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) volume :=
        hto.comp hmp_e3.symm
      have heq_f : (fun p : ℝ × (ℝ × ℝ) => WithLp.toLp 2 (e3.symm p)) = mkVel := by
        funext p
        apply WithLp.ofLp_injective
        apply e3.injective
        simp [hinv p]
      rwa [heq_f] at hsym
    have hprod_res : μ01.prod (μ01.prod μ01) =
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))).restrict
          (Set.Ico 0 1 ×ˢ (Set.Ico 0 1 ×ˢ Set.Ico 0 1)) := by
      dsimp only [μ01]
      rw [Measure.prod_restrict, Measure.prod_restrict]
    rw [hprod_res]
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmk_meas hs, Measure.restrict_apply (hmk_meas hs), Measure.restrict_apply hs]
    have hpre : mkVel ⁻¹' s ∩ (Set.Ico 0 1 ×ˢ (Set.Ico 0 1 ×ˢ Set.Ico 0 1)) =
        mkVel ⁻¹' (s ∩ unitCube3) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Ico]
      constructor
      · rintro ⟨hps, ⟨h0, h1, h2⟩⟩
        refine ⟨hps, fun i => ?_⟩
        fin_cases i <;> simp [mkVel, h0, h1, h2]
      · rintro ⟨hps, hc⟩
        exact ⟨hps, ⟨by simpa [mkVel] using hc 0, by simpa [mkVel] using hc 1, by simpa [mkVel] using hc 2⟩⟩
    rw [hpre, ← Measure.map_apply hmp_mk.measurable (hs.inter micro_cube_measurable), hmp_mk.map_eq]
  have hPU_prod_int : Integrable (fun p : ℝ × (ℝ × ℝ) => (mPhys (mkVel p) - U (wrapL (mkVel p))).norm)
      (μ01.prod (μ01.prod μ01)) := by
    have h1 : Integrable (fun x => (mPhys x - U (wrapL x)).norm) (volume.restrict unitCube3) := hPU_cube_int
    rw [← hmk_map] at h1
    exact (integrable_map_measure hnorm_PU_m.aestronglyMeasurable hmk_meas.aemeasurable).mp h1
  have hPU_fubini : (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm) =
      ∫ u0 in Set.Ico (0 : ℝ) 1, ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
        (mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (if u0 < 1 / 2 then L * u0 else L * u0 - L)).norm := by
    rw [← hmk_map, integral_map hmk_meas.aemeasurable hnorm_PU_m.aestronglyMeasurable,
      MeasureTheory.integral_prod _ hPU_prod_int]
    refine integral_congr_ae ?_
    filter_upwards [hPU_prod_int.prod_right_ae] with u0 hu0
    rw [MeasureTheory.integral_prod _ hu0]
    rfl
  have hunwrap_m : Measurable unwrapL := by
    dsimp only [unwrapL]
    exact Measurable.ite (measurableSet_le measurable_const measurable_id)
      (measurable_id.div_const L) ((measurable_id.div_const L).add measurable_const)
  have hmTrans_m : Measurable (fun x1 => (mTrans x1).ρ) ∧ Measurable (fun x1 => (mTrans x1).m) ∧
      Measurable (fun x1 => (mTrans x1).E) := by
    have hmk_comp : ∀ (proj : EulerState → ℝ), Measurable (fun x => proj (mPhys x)) →
        Measurable (fun x1 : ℝ => ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          proj (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3]))) := by
      intro proj hp
      have h1 : Measurable (fun p : ℝ × (ℝ × ℝ) => proj (mPhys (mkVel p))) := hp.comp hmk_meas
      have h2 : Measurable (fun p : (ℝ × ℝ) × ℝ => proj (mPhys (mkVel (p.1.1, (p.1.2, p.2))))) :=
        h1.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      have h3 : Measurable (fun q : ℝ × ℝ => ∫ y3 in Set.Ico (0 : ℝ) 1,
          proj (mPhys (WithLp.toLp 2 ![q.1, q.2, y3]))) :=
        h2.stronglyMeasurable.integral_prod_right'.measurable
      have h4 : Measurable (fun u0 : ℝ => ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          proj (mPhys (WithLp.toLp 2 ![u0, y2, y3]))) :=
        h3.stronglyMeasurable.integral_prod_right'.measurable
      exact h4.comp hunwrap_m
    exact ⟨hmk_comp EulerState.ρ hmPhys_m.1, hmk_comp EulerState.m hmPhys_m.2.1,
      hmk_comp EulerState.E hmPhys_m.2.2⟩
  have hnorm_TU_m : Measurable (fun x1 => (mTrans x1 - U x1).norm) := by
    unfold EulerState.norm
    exact (((hmTrans_m.1.sub hUm.1).abs).add ((hmTrans_m.2.1.sub hUm.2.1).abs)).add
      ((hmTrans_m.2.2.sub hUm.2.2).abs)
  let wrap0 : ℝ → ℝ := fun u0 => if u0 < 1 / 2 then L * u0 else L * u0 - L
  have hunwrap_wrap0 : ∀ u0 ∈ Set.Ico (0 : ℝ) 1, unwrapL (wrap0 u0) = u0 := fun u0 hu0 => by
    dsimp only [unwrapL, wrap0]
    by_cases hlt : u0 < 1 / 2
    · rw [if_pos hlt, if_pos (mul_nonneg hL.le hu0.1)]; field_simp [hL.ne']
    · rw [if_neg hlt, if_neg (by nlinarith [hu0.2])]; field_simp [hL.ne']; ring
  have hae_trans : ∀ᵐ u0 ∂μ01,
      (mTrans (wrap0 u0) - U (wrap0 u0)).norm ≤
        ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
          (mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).norm := by
    filter_upwards [hPU_prod_int.prod_right_ae, ae_restrict_mem measurableSet_Ico] with u0 hu0 hu0_mem
    have hcomp_le : ∀ (proj : EulerState → ℝ),
        Measurable (fun x => proj (mPhys x)) →
        (∀ a : EulerState, |proj a| ≤ a.norm) →
        (∀ a b : EulerState, proj (a - b) = proj a - proj b) →
        |(∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
            proj (mPhys (WithLp.toLp 2 ![u0, y2, y3]))) - proj (U (wrap0 u0))| ≤
          ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
            |proj (mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0))| := by
      intro proj hp hple hpsub
      have hdiff_int : Integrable (fun q : ℝ × ℝ =>
          proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0))) (μ01.prod μ01) := by
        have hm1 : Measurable (fun q : ℝ × ℝ => proj (mPhys (mkVel (u0, q))) - proj (U (wrap0 u0))) :=
          ((hp.comp hmk_meas).comp (measurable_const.prodMk measurable_id)).sub measurable_const
        have heq : (fun q : ℝ × ℝ => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0))) =
            fun q => proj (mPhys (mkVel (u0, q))) - proj (U (wrap0 u0)) := funext fun q => hpsub _ _
        rw [heq]
        refine hu0.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, ← hpsub]; exact hple _
      have hprod_p : Integrable (fun q : ℝ × ℝ => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]))) (μ01.prod μ01) := by
        have heq : (fun q : ℝ × ℝ => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]))) =
            fun q => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)) + proj (U (wrap0 u0)) :=
          funext fun q => by rw [hpsub]; ring
        rw [heq]; exact hdiff_int.add (integrable_const _)
      have hconst_eq : proj (U (wrap0 u0)) =
          ∫ q : ℝ × ℝ, proj (U (wrap0 u0)) ∂(μ01.prod μ01) := by
        rw [integral_const, smul_eq_mul, measureReal_def,
          show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
          Measure.prod_prod, ENNReal.toReal_mul, hμ01_vol]; ring
      rw [← MeasureTheory.integral_prod _ hprod_p, hconst_eq, ← integral_sub hprod_p (integrable_const _)]
      have heq_sub : (fun q : ℝ × ℝ => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2])) - proj (U (wrap0 u0))) =
          fun q => proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)) :=
        funext fun q => (hpsub _ _).symm
      rw [heq_sub, ← MeasureTheory.integral_prod _ hdiff_int.abs]
      exact abs_integral_le_integral_abs
    have hρ := hcomp_le EulerState.ρ hmPhys_m.1
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.m, abs_nonneg a.E]) (fun _ _ => rfl)
    have hm := hcomp_le EulerState.m hmPhys_m.2.1
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.E]) (fun _ _ => rfl)
    have hE := hcomp_le EulerState.E hmPhys_m.2.2
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.m]) (fun _ _ => rfl)
    have hi_c : ∀ (proj : EulerState → ℝ), Measurable (fun x => proj (mPhys x)) →
        (∀ a : EulerState, |proj a| ≤ a.norm) →
        (∀ a b : EulerState, proj (a - b) = proj a - proj b) →
        Integrable (fun q : ℝ × ℝ => |proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0))|)
          (μ01.prod μ01) := by
      intro proj hp hple hpsub
      have hm1 : Measurable (fun q : ℝ × ℝ => |proj (mPhys (mkVel (u0, q))) - proj (U (wrap0 u0))|) :=
        (((hp.comp hmk_meas).comp (measurable_const.prodMk measurable_id)).sub measurable_const).abs
      have heq : (fun q : ℝ × ℝ => |proj (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0))|) =
          fun q => |proj (mPhys (mkVel (u0, q))) - proj (U (wrap0 u0))| :=
        funext fun q => by rw [hpsub]
      rw [heq]
      refine hu0.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), ← hpsub]; exact hple _
    have hiρ := hi_c EulerState.ρ hmPhys_m.1
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.m, abs_nonneg a.E]) (fun _ _ => rfl)
    have him := hi_c EulerState.m hmPhys_m.2.1
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.E]) (fun _ _ => rfl)
    have hiE := hi_c EulerState.E hmPhys_m.2.2
      (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.m]) (fun _ _ => rfl)
    have hnorm_sum : (mTrans (wrap0 u0) - U (wrap0 u0)).norm =
        |(mTrans (wrap0 u0)).ρ - (U (wrap0 u0)).ρ| +
        |(mTrans (wrap0 u0)).m - (U (wrap0 u0)).m| +
        |(mTrans (wrap0 u0)).E - (U (wrap0 u0)).E| := rfl
    rw [hnorm_sum]
    simp only [mTrans, hunwrap_wrap0 u0 hu0_mem]
    have hadd_q :
        (∫ q : ℝ × ℝ, |(mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).ρ| ∂(μ01.prod μ01)) +
        (∫ q : ℝ × ℝ, |(mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).m| ∂(μ01.prod μ01)) +
        (∫ q : ℝ × ℝ, |(mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).E| ∂(μ01.prod μ01)) =
        ∫ q : ℝ × ℝ, (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).norm ∂(μ01.prod μ01) := by
      have hiρm : Integrable (fun q : ℝ × ℝ =>
          |(mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).ρ| +
          |(mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).m|) (μ01.prod μ01) := hiρ.add him
      rw [← integral_add hiρ him, ← integral_add hiρm hiE]
      rfl
    calc _ ≤ (∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                |(mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).ρ|) +
              (∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                |(mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).m|) +
              (∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                |(mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).E|) :=
          add_le_add (add_le_add hρ hm) hE
      _ = ∫ q : ℝ × ℝ, (mPhys (WithLp.toLp 2 ![u0, q.1, q.2]) - U (wrap0 u0)).norm ∂(μ01.prod μ01) := by
          rw [← MeasureTheory.integral_prod _ hiρ, ← MeasureTheory.integral_prod _ him,
            ← MeasureTheory.integral_prod _ hiE, hadd_q]
      _ = ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
            (mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).norm :=
          MeasureTheory.integral_prod _ hu0
  have houter_int : Integrable (fun u0 : ℝ =>
      ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
        (mPhys (WithLp.toLp 2 ![u0, y2, y3]) - U (wrap0 u0)).norm) μ01 := by
    refine hPU_prod_int.integral_prod_left.congr ?_
    filter_upwards [hPU_prod_int.prod_right_ae] with u0 hu0
    exact MeasureTheory.integral_prod _ hu0
  have hwrap0_m : Measurable wrap0 :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul measurable_id) ((measurable_const.mul measurable_id).sub measurable_const)
  have hTU_u0_int : Integrable (fun u0 : ℝ => (mTrans (wrap0 u0) - U (wrap0 u0)).norm) μ01 :=
    houter_int.mono' (hnorm_TU_m.comp hwrap0_m).aestronglyMeasurable (by
      filter_upwards [hae_trans] with u0 hu0
      rw [Real.norm_of_nonneg (eulerState_norm_nonneg _)]; exact hu0)
  have hTU_cube_int : IntegrableOn (fun x : Vel => (mTrans (wrapL x) - U (wrapL x)).norm) unitCube3 volume := by
    have heq : (fun x : Vel => (mTrans (wrapL x) - U (wrapL x)).norm) =
        fun x => (fun u0 => (mTrans (wrap0 u0) - U (wrap0 u0)).norm) (x 0) := rfl
    rw [heq]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    have hi : Integrable (fun u0 => (mTrans (wrap0 u0) - U (wrap0 u0)).norm)
        (Measure.map (fun x : Vel => x 0) (volume.restrict unitCube3)) := by
      rw [micro_cube_map]; exact hTU_u0_int
    exact (integrable_map_measure (hnorm_TU_m.comp hwrap0_m).aestronglyMeasurable hx0.aemeasurable).mp hi
  let I := Set.Icc (-(L / 2)) (L / 2)
  have hwrap_map := micro_wrapL_map_eq hL
  have hTU_I_int : IntegrableOn (fun x1 => (mTrans x1 - U x1).norm) I volume := by
    have h1 : Integrable (fun x1 => (mTrans x1 - U x1).norm) (Measure.map wrapL (volume.restrict unitCube3)) :=
      (integrable_map_measure hnorm_TU_m.aestronglyMeasurable hwrap_m.aemeasurable).mpr hTU_cube_int
    rw [hwrap_map] at h1
    have hpos : ENNReal.ofReal L⁻¹ ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hL)).ne'
    have hne : ENNReal.ofReal L⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
    have h2 := h1.smul_measure (c := (ENNReal.ofReal L⁻¹)⁻¹) (ENNReal.inv_ne_top.mpr hpos)
    rwa [smul_smul, ENNReal.inv_mul_cancel hpos hne, one_smul] at h2
  have hle_u0 : (∫ u0 in Set.Ico (0 : ℝ) 1, (mTrans (wrap0 u0) - U (wrap0 u0)).norm) ≤
      ∫ x in unitCube3, (mPhys x - U (wrapL x)).norm := by
    rw [hPU_fubini]
    exact integral_mono_ae hTU_u0_int houter_int hae_trans
  have hEq_I : L⁻¹ * (∫ x1 in I, (mTrans x1 - U x1).norm) =
      ∫ u0 in Set.Ico (0 : ℝ) 1, (mTrans (wrap0 u0) - U (wrap0 u0)).norm := by
    rw [← micro_wrapL_integral hL hnorm_TU_m hTU_I_int,
      micro_cube_projection (fun u0 => (mTrans (wrap0 u0) - U (wrap0 u0)).norm) (hnorm_TU_m.comp hwrap0_m)]
  have hmul : (∫ x1 in I, (mTrans x1 - U x1).norm) ≤
      L * (∫ x in unitCube3, (mPhys x - U (wrapL x)).norm) := by
    have h1 := mul_le_mul_of_nonneg_left (hEq_I.symm ▸ hle_u0) hL.le
    rwa [← mul_assoc, mul_inv_cancel₀ hL.ne', one_mul] at h1
  exact hmul.trans h3D_bound

/-! ### 8. Full Uniform Microscopic Bridge (Exposing Mass Bounds, Nonnegativity, Chaos & Weighted Integrability) -/

lemma micro_bridge_uniform_full (_Ω : Type u) {U : EulerState} (hU : U.IsPhysical)
    {q b B J : ℝ} (hb : 0 < b) (hbq : 2 * b < q)
    (hq : q < 1 / (2 * U.temp)) (hB : 0 < B) (hJ : 0 < J) :
    ∃ d0 > 0, ∃ K0 > 0, ∃ a > 0, ∃ P : ℝ, 1 ≤ P ∧ ∃ Cm > 0, ∃ Ce > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω]
        {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ}
        {L ε ℓ T S d K : ℝ}
        {G : ℝ → Vel → ℝ} {F : ℝ → ℝ → Vel → ℝ}
        (dhm : DHM2025Input D n0 S),
        1 ≤ L → 0 < ε → ε ≤ 1 → 0 < ℓ → ℓ ≤ 1 → 0 < T →
        d ≤ d0 → K0 ≤ K →
        D.L = L →
        D.Mbar = L⁻¹ * (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, G x v) →
        D.α = D.Mbar * L / ε →
        S = T / L →
        n0 = (fun x v => D.Mbar⁻¹ * G (L * x 0) v) →
        0 < D.εHS → D.εHS < 1 / 2 →
        L ^ 2 * max 1 (T / L) / (ε * ℓ) ≤
          dhm.cDHM b / K * Real.sqrt (Real.log |Real.log D.εHS|) →
        MicroTrace U q L ℓ J d G →
        MicroFlow U q B L ε T G F →
        ∃ F' : ℝ → ℝ → Vel → ℝ,
          MicroFlow U q B L ε T G F' ∧
          a ≤ D.Mbar ∧ D.Mbar ≤ P ∧
          (∀ t ∈ Set.Icc 0 T, ∀ x v, 0 ≤ F' t x v) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2) ∧
          (∀ t x v, weightQ q U.bulkVel v * |F' t x v - localMaxwellian U v| ≤ B) ∧
          MicroChaos D (rescaledBoltzmann L D.Mbar F') S dhm.θ ∧
          MicroWeighted D (rescaledBoltzmann L D.Mbar F') S dhm.θ Cm ∧
          MicroEmpirical D (rescaledBoltzmann L D.Mbar F') L T dhm.θ Ce := by
  have hqp : 0 < q := by linarith
  obtain ⟨d, hd, a, ha, P, hP, hcal⟩ := micro_mass_calibration hU hqp
  obtain ⟨N, hN, hlift⟩ := micro_rescale_solution hU hb hbq hq hB hJ ha
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hPp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨Cm, hCm, Ce, hCe, hmom⟩ := micro_uniform_moments.{u} hb hNp ha hPp
  refine ⟨min d B, lt_min hd hB, P * N, mul_pos hPp hNp, a, ha, P, hP, Cm, hCm, Ce, hCe, ?_⟩
  intro Ω inst D n0 L ε ℓ T S d' K G F dhm hL he he1 hl hl1 hT hd' hK
    hDL hM hα hS hn0 hehs hehs1 hw hG hF
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hdd : d' ≤ d := hd'.trans (min_le_left _ _)
  have hdB : d' ≤ B := hd'.trans (min_le_right _ _)
  have hcal' := hcal (L := L) (G := G) hLp hG.meas hG.nn
    (fun x v => (hG.bound x v).trans hdd)
  have hMa : a ≤ D.Mbar := by rw [hM]; exact hcal'.1
  have hMP : D.Mbar ≤ P := by rw [hM]; exact hcal'.2
  have hMp : 0 < D.Mbar := ha.trans_le hMa
  have hαa : a ≤ D.α := by rw [hα]; exact micro_alpha_lower ha hMa hL he he1
  have hSp : 0 < S := by rw [hS]; exact div_pos hT hLp
  obtain ⟨F', hF', hF'eq, hF'pt, hn'⟩ :=
    hlift hL he hl hl1 hT hMa hdB hM hG hF
  let n := rescaledBoltzmann L D.Mbar F'
  have hn : MicroDensity n0 n S b N (N * L / ℓ) D.α := by rw [hn0, hS, hα]; exact hn'
  have hNA : N ≤ N * L / ℓ := micro_alpha_lower hNp le_rfl hL hl hl1
  have hAp : 0 < N * L / ℓ := hNp.trans_le hNA
  have hwindow : max 1 D.α * max 1 (N * L / ℓ) * max 1 S ≤
      dhm.cDHM b * Real.sqrt (Real.log |Real.log D.εHS|) := by
    conv_lhs => rw [hα, hS]
    exact micro_window hL he he1 hl hl1 hMP hP hN hK
      (dhm.hcDHM b hb) (Real.sqrt_nonneg _) hw
  have hchaos := micro_dhm_apply dhm hb hAp hNA hn hwindow
  obtain ⟨hweighted, hemp⟩ :=
    hmom (n := n) dhm hSp hehs hehs1 hαa hLp hDL hS hMp hMP hn hchaos
  have hF'nn : ∀ t ∈ Set.Icc 0 T, ∀ x v, 0 ≤ F' t x v := by
    intro t ht x v
    have htt : t / L ∈ Set.Icc 0 S := by rw [hS]; exact micro_time hLp ht
    have hnn_n := hn.nn (t / L) htt (WithLp.toLp 2 ![x / L, 0, 0]) v
    dsimp only [n, rescaledBoltzmann] at hnn_n
    have hLt : L * (t / L) = t := mul_div_cancel₀ _ hLp.ne'
    have hLx : L * (WithLp.toLp 2 ![x / L, 0, 0] : Vel) 0 = x := by
      simp [mul_div_cancel₀ _ hLp.ne']
    rw [hLt, hLx] at hnn_n
    have hmul := mul_nonneg hMp.le hnn_n
    rwa [← mul_assoc, mul_inv_cancel₀ hMp.ne', one_mul] at hmul
  exact ⟨F', hF', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩

end HardSphereEuler
