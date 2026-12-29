-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.ProductAndTransverse
import Mathlib

/-!
# Shared Phase-Space & Product-Bound Helpers for Main Theorems 1.1 and 1.3

Provides the phase-space `L^1(unitCube3 × Vel)` bounds for local Maxwellians and the
Chen–Kim initial layer `K_0`, the a.e. `H_{3ϱ/2}` bound for small kinetic data, the
pointwise spatial density ceiling from `weightQ`, and the algebraic collapse of the
`s`-particle product error into `Cprod ^ s * (...)`.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

lemma micro_maxwellian_phase_L1 {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {L δM : ℝ} (_hL : 0 < L) (_hδM : 0 ≤ δM)
    (hU_phys : ∀ U : EulerState, (U - Ubar).norm ≤ δM → U.IsPhysical)
    {U : ℝ → EulerState}
    (hUm : Measurable (fun x => (U x).ρ) ∧ Measurable (fun x => (U x).m) ∧ Measurable (fun x => (U x).E))
    (hU_ball : ∀ x, (U x - Ubar).norm ≤ δM) :
    let wrapL := fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    Measurable (Function.uncurry (fun x v => localMaxwellian (U x) v)) ∧
    Integrable (fun p : Vel × Vel => localMaxwellian (U (wrapL p.1)) p.2) microPhaseMeasure ∧
    (∫ p : Vel × Vel, |localMaxwellian (U (wrapL p.1)) p.2| ∂microPhaseMeasure) ≤ Ubar.ρ + δM := by
  have : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  have hMm : Measurable (Function.uncurry (fun x v => localMaxwellian (U x) v)) :=
    micro_localMaxwellian_comp_meas hUm.1 hUm.2.1 hUm.2.2
  have hMnn : ∀ x v, 0 ≤ localMaxwellian (U x) v := fun x v => by
    have hp := hU_phys (U x) (hU_ball x)
    have := hp.1; have := micro_temperature hp; dsimp [localMaxwellian]; positivity
  have hMint_x : ∀ x, Integrable (fun v : Vel => localMaxwellian (U x) v) := fun x =>
    (micro_maxwellian_moments_int (hU_phys (U x) (hU_ball x))).1
  have hMrho_x : ∀ x, (∫ v : Vel, localMaxwellian (U x) v) = (U x).ρ := fun x =>
    congrArg EulerState.ρ (moments_localMaxwellian (hU_phys (U x) (hU_ball x)))
  have hρ_le : ∀ x, (U x).ρ ≤ Ubar.ρ + δM := fun x => by
    have h1 := hU_ball x
    have h2 : |(U x).ρ - Ubar.ρ| ≤ (U x - Ubar).norm := by
      unfold EulerState.norm; change |(U x).ρ - Ubar.ρ| ≤ |(U x).ρ - Ubar.ρ| + _ + _
      linarith [abs_nonneg ((U x - Ubar).m), abs_nonneg ((U x - Ubar).E)]
    linarith [(abs_le.mp (h2.trans h1)).2]
  have hnorm_slice : ∀ x : Vel, (∫ v : Vel, ‖localMaxwellian (U (wrapL x)) v‖) = (U (wrapL x)).ρ :=
    fun x => by
      simp_rw [Real.norm_of_nonneg (hMnn (wrapL x) _)]
      exact hMrho_x (wrapL x)
  have houter_int : Integrable (fun x : Vel => ∫ v : Vel, ‖localMaxwellian (U (wrapL x)) v‖)
      (volume.restrict unitCube3) := by
    simp_rw [hnorm_slice]
    refine (integrable_const (Ubar.ρ + δM)).mono' (hUm.1.comp hwrap_m).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hU_phys (U (wrapL x)) (hU_ball (wrapL x))).1.le]
    exact hρ_le (wrapL x)
  have hprod_int : Integrable (fun p : Vel × Vel => localMaxwellian (U (wrapL p.1)) p.2) microPhaseMeasure :=
    (MeasureTheory.integrable_prod_iff
      (hMm.comp (hwrap_m.prodMap measurable_id)).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun x => hMint_x (wrapL x), houter_int⟩
  refine ⟨hMm, hprod_int, ?_⟩
  have habs_eq : (fun p : Vel × Vel => |localMaxwellian (U (wrapL p.1)) p.2|) =
      fun p => localMaxwellian (U (wrapL p.1)) p.2 :=
    funext fun p => abs_of_nonneg (hMnn (wrapL p.1) p.2)
  rw [habs_eq]
  change (∫ p : Vel × Vel, localMaxwellian (U (wrapL p.1)) p.2 ∂((volume.restrict unitCube3).prod volume)) ≤ _
  rw [MeasureTheory.integral_prod _ hprod_int]
  simp_rw [hMrho_x]
  have hvol : (volume.restrict unitCube3 Set.univ).toReal = 1 := by
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    have h1 : (volume.restrict unitCube3) Set.univ =
        Measure.map (fun x : Vel => x 0) (volume.restrict unitCube3) Set.univ := by
      rw [Measure.map_apply hx0 MeasurableSet.univ]; rfl
    rw [h1, micro_cube_map, Measure.restrict_apply_univ, Real.volume_Ico]; norm_num
  calc (∫ x in unitCube3, (U (wrapL x)).ρ)
      ≤ ∫ _x in unitCube3, (Ubar.ρ + δM) := by
        refine integral_mono ?_ (integrable_const _) fun x => hρ_le (wrapL x)
        simpa only [hnorm_slice] using houter_int
    _ = Ubar.ρ + δM := by rw [integral_const, smul_eq_mul, measureReal_def, hvol, one_mul]

lemma micro_normHbeta_sub_le {μ : Vel → ℝ} {β : ℝ} {f g : Vel → ℝ}
    (hμp : ∀ v, 0 < μ v) (hμm : Measurable μ)
    (hf : Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / μ v))
    (hg : Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v))
    (hfg_m : Measurable (fun v => f v - g v)) :
    normHbeta μ β (fun v => f v - g v) ≤ 2 * (normHbeta μ β f + normHbeta μ β g) := by
  unfold normHbeta
  set A := ∫ v : Vel, Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / μ v
  set B := ∫ v : Vel, Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v
  have hA : 0 ≤ A := integral_nonneg fun v => div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hμp v).le
  have hB : 0 ≤ B := integral_nonneg fun v => div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hμp v).le
  have hdom : Integrable (fun v : Vel =>
      2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / μ v) +
      2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v)) :=
    (hf.const_mul 2).add (hg.const_mul 2)
  have hpt : ∀ v : Vel,
      Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v ≤
      2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / μ v) +
      2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) := fun v => by
    have hsq : (f v - g v) ^ 2 ≤ 2 * (f v) ^ 2 + 2 * (g v) ^ 2 := by nlinarith [sq_nonneg (f v + g v)]
    have he : 0 ≤ Real.exp (2 * β * ‖v‖ ^ 2) := (Real.exp_pos _).le
    have hm : 0 < μ v := hμp v
    have h1 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq he) hm.le
    calc Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v
        ≤ Real.exp (2 * β * ‖v‖ ^ 2) * (2 * (f v) ^ 2 + 2 * (g v) ^ 2) / μ v := h1
      _ = _ := by ring
  have hsub_i : Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v) := by
    have hm1 : Measurable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v) :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul (continuous_norm.measurable.pow_const 2))).mul
        (hfg_m.pow_const 2)).div hμm
    exact hdom.mono' hm1.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
      rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hμp v).le)]
      exact hpt v)
  have hint_le : (∫ v : Vel, Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v) ≤ 2 * A + 2 * B := by
    calc _ ≤ ∫ v : Vel, (2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / μ v) +
              2 * (Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v)) := integral_mono hsub_i hdom hpt
      _ = 2 * A + 2 * B := by rw [integral_add (hf.const_mul 2) (hg.const_mul 2), integral_const_mul, integral_const_mul]
  have hrhs : 2 * A + 2 * B ≤ (2 * (Real.sqrt A + Real.sqrt B)) ^ 2 := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt hA
    have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB
    nlinarith [mul_nonneg (Real.sqrt_nonneg A) (Real.sqrt_nonneg B)]
  exact (Real.sqrt_le_sqrt (hint_le.trans hrhs)).trans_eq
    (Real.sqrt_sq (by positivity))

lemma micro_smallKineticData_ae_normHbeta {μ : Vel → ℝ} {β δ : ℝ} {F0 : ℝ → Vel → ℝ}
    (hF0_m : Measurable (Function.uncurry F0)) (hμ_m : Measurable μ)
    (hK : HasSmallKineticData μ β F0 δ) :
    ∀ᵐ x : ℝ, normHbeta μ β (fun v => F0 x v - μ v) ≤ δ := by
  have hmeas : Measurable (fun y : ℝ => normHbeta μ β (fun v => F0 y v - μ v)) := by
    unfold normHbeta
    have hm_int : Measurable (fun p : ℝ × Vel =>
        Real.exp (2 * β * ‖p.2‖ ^ 2) * (F0 p.1 p.2 - μ p.2) ^ 2 / μ p.2) :=
      ((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_snd.norm.pow_const 2))).mul
        ((hF0_m.sub (hμ_m.comp measurable_snd)).pow_const 2)).div
        (hμ_m.comp measurable_snd)
    exact Real.continuous_sqrt.measurable.comp
      hm_int.stronglyMeasurable.integral_prod_right'.measurable
  have hae := ae_le_eLpNormEssSup (f := fun x : ℝ => normHbeta μ β (fun v => F0 x v - μ v)) (μ := volume)
  have hfin : eLpNorm (fun x : ℝ => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume ≠ ⊤ := hK.2.2.1
  have hle : (eLpNorm (fun x : ℝ => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume).toReal ≤ δ :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hK.2.2.2.2
  filter_upwards [hae] with x hx
  have hnn : 0 ≤ normHbeta μ β (fun v => F0 x v - μ v) := Real.sqrt_nonneg _
  have h1 : ENNReal.ofReal (normHbeta μ β (fun v => F0 x v - μ v)) ≤
      eLpNorm (fun y : ℝ => normHbeta μ β (fun v => F0 y v - μ v)) ⊤ volume := by
    rw [eLpNorm_exponent_top]
    · simpa only [Real.eNorm_eq_ofReal hnn] using hx
    · exact hmeas.aestronglyMeasurable
  have h2 := ENNReal.toReal_mono hfin h1
  rw [ENNReal.toReal_ofReal hnn] at h2
  exact h2.trans hle

lemma micro_initLayer_phase_L1 {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ} (hϱ : 0 < ϱ) (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    {F0 : ℝ → Vel → ℝ} {L s δ B0 CH : ℝ}
    (hL : 0 < L) (hs : 0 ≤ s) (hδ : 0 ≤ δ) (hδck : δ ≤ ck.δCK)
    (_hB0 : 0 ≤ B0) (hCH : 0 < CH)
    (hCH_pf : ∀ {f : Vel → ℝ}, Measurable f →
      Integrable (fun v : Vel => (f v) ^ 2 / localMaxwellian Ubar v) →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ CH * normH (localMaxwellian Ubar) f)
    (hF0_m : Measurable (Function.uncurry F0))
    (hF0_ev : ∀ x, IsTransverselyEven (F0 x))
    (hF0_nn : ∀ x v, 0 ≤ F0 x v)
    (hF0_K : HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2) F0 δ)
    (hK0_bd : ∀ᵐ x : ℝ, normHbeta (localMaxwellian Ubar) (3 * ϱ / 2)
      (fun v => F0 x v - localMaxwellian (moments (F0 x)) v) ≤ B0) :
    let wrapL := fun x : Vel => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    Measurable (Function.uncurry (ck.initLayer F0 s)) ∧
    Integrable (fun p : Vel × Vel => ck.initLayer F0 s (wrapL p.1) p.2) microPhaseMeasure ∧
    (∫ p : Vel × Vel, |ck.initLayer F0 s (wrapL p.1) p.2| ∂microPhaseMeasure) ≤
      CH * ck.C0 * Real.exp (-(ck.clay * s)) * B0 := by
  have : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL
  let μ := localMaxwellian Ubar
  have hμp : ∀ v, 0 < μ v := fun v => by
    have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  obtain ⟨hKm, hKx⟩ := ck.thm2_1_layer hδ hδck hF0_m hF0_ev hF0_nn hF0_K s hs
  have hslice_int : ∀ x : ℝ, Integrable (ck.initLayer F0 s x) ∧
      (∫ v : Vel, |ck.initLayer F0 s x v|) ≤
        CH * ck.C0 * Real.exp (-(ck.clay * s)) *
          normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - localMaxwellian (moments (F0 x)) v) := by
    intro x
    have hH_i : Integrable (fun v : Vel => (ck.initLayer F0 s x v) ^ 2 / μ v) := by
      refine (hKx x).2.2.1.mono' (((hKx x).1.pow_const 2).div (micro_maxwellian_meas Ubar)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
      apply div_le_div_of_nonneg_right _ (hμp v).le
      have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by
        have := ck.hC0; positivity)
      nlinarith [sq_nonneg (ck.initLayer F0 s x v)]
    have hH_abs : Integrable (fun v : Vel => (|ck.initLayer F0 s x v|) ^ 2 / μ v) := by
      simpa only [sq_abs] using hH_i
    obtain ⟨hi_f, _, _, _⟩ := hCH_pf (hKx x).1 hH_i
    obtain ⟨_, _, _, hmom_abs⟩ := hCH_pf (continuous_abs.measurable.comp (hKx x).1) hH_abs
    have hnorm_H_le : normH μ (fun v => |ck.initLayer F0 s x v|) ≤
        normHbeta μ (3 * ϱ / 2) (ck.initLayer F0 s x) := by
      unfold normH normHsq normHbeta
      apply Real.sqrt_le_sqrt
      have h2 : (2 : ℝ) * (3 * ϱ / 2) = 3 * ϱ := by ring
      rw [h2]
      refine integral_mono hH_abs (hKx x).2.2.1 fun v => ?_
      rw [sq_abs]
      apply div_le_div_of_nonneg_right _ (hμp v).le
      have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
      nlinarith [sq_nonneg (ck.initLayer F0 s x v)]
    have hρ : (∫ v : Vel, |ck.initLayer F0 s x v|) ≤
        (moments (fun v => |ck.initLayer F0 s x v|)).norm := by
      have hnn : 0 ≤ (moments (fun v => |ck.initLayer F0 s x v|)).ρ := integral_nonneg fun _ => abs_nonneg _
      have h1 : |(moments (fun v => |ck.initLayer F0 s x v|)).ρ| ≤
          (moments (fun v => |ck.initLayer F0 s x v|)).norm := by
        unfold EulerState.norm
        linarith [abs_nonneg (moments (fun v => |ck.initLayer F0 s x v|)).m,
          abs_nonneg (moments (fun v => |ck.initLayer F0 s x v|)).E]
      rwa [abs_of_nonneg hnn] at h1
    refine ⟨hi_f, ?_⟩
    calc (∫ v : Vel, |ck.initLayer F0 s x v|)
        ≤ CH * normH μ (fun v => |ck.initLayer F0 s x v|) := hρ.trans hmom_abs
      _ ≤ CH * normHbeta μ (3 * ϱ / 2) (ck.initLayer F0 s x) := mul_le_mul_of_nonneg_left hnorm_H_le hCH.le
      _ ≤ CH * (ck.C0 * Real.exp (-(ck.clay * s)) *
            normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - localMaxwellian (moments (F0 x)) v)) :=
          mul_le_mul_of_nonneg_left (hKx x).2.2.2 hCH.le
      _ = _ := by ring
  have hae_wrap : ∀ᵐ x ∂(volume.restrict unitCube3),
      normHbeta μ (3 * ϱ / 2) (fun v => F0 (wrapL x) v - localMaxwellian (moments (F0 (wrapL x))) v) ≤ B0 := by
    have hmap := micro_wrapL_map_eq hL
    have hae_I : ∀ᵐ y ∂(volume.restrict (Set.Icc (-(L / 2)) (L / 2))),
        normHbeta μ (3 * ϱ / 2) (fun v => F0 y v - localMaxwellian (moments (F0 y)) v) ≤ B0 :=
      ae_restrict_of_ae hK0_bd
    have hae_map : ∀ᵐ y ∂(Measure.map wrapL (volume.restrict unitCube3)),
        normHbeta μ (3 * ϱ / 2) (fun v => F0 y v - localMaxwellian (moments (F0 y)) v) ≤ B0 := by
      rw [hmap]; exact Measure.ae_smul_measure hae_I _
    exact ae_of_ae_map hwrap_m.aemeasurable hae_map
  have houter_m : Measurable (fun x : Vel => ∫ v : Vel, ‖ck.initLayer F0 s (wrapL x) v‖) :=
    (continuous_norm.measurable.comp (hKm.comp (hwrap_m.prodMap measurable_id))).stronglyMeasurable.integral_prod_right'.measurable
  have houter_int : Integrable (fun x : Vel => ∫ v : Vel, ‖ck.initLayer F0 s (wrapL x) v‖)
      (volume.restrict unitCube3) := by
    refine (integrable_const (CH * ck.C0 * Real.exp (-(ck.clay * s)) * B0)).mono'
      houter_m.aestronglyMeasurable ?_
    filter_upwards [hae_wrap] with x hx
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp_rw [Real.norm_eq_abs]
    exact (hslice_int (wrapL x)).2.trans (mul_le_mul_of_nonneg_left hx (by have := ck.hC0; positivity))
  have hprod_int : Integrable (fun p : Vel × Vel => ck.initLayer F0 s (wrapL p.1) p.2) microPhaseMeasure :=
    (MeasureTheory.integrable_prod_iff
      (hKm.comp (hwrap_m.prodMap measurable_id)).aestronglyMeasurable).mpr
      ⟨Filter.Eventually.of_forall fun x => (hslice_int (wrapL x)).1, houter_int⟩
  refine ⟨hKm, hprod_int, ?_⟩
  change (∫ p : Vel × Vel, |ck.initLayer F0 s (wrapL p.1) p.2| ∂((volume.restrict unitCube3).prod volume)) ≤ _
  rw [MeasureTheory.integral_prod _ hprod_int.abs]
  have hvol : (volume.restrict unitCube3 Set.univ).toReal = 1 := by
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    have h1 : (volume.restrict unitCube3) Set.univ =
        Measure.map (fun x : Vel => x 0) (volume.restrict unitCube3) Set.univ := by
      rw [Measure.map_apply hx0 MeasurableSet.univ]; rfl
    rw [h1, micro_cube_map, Measure.restrict_apply_univ, Real.volume_Ico]; norm_num
  calc (∫ x in unitCube3, ∫ v : Vel, |ck.initLayer F0 s (wrapL x) v|)
      ≤ ∫ _x in unitCube3, (CH * ck.C0 * Real.exp (-(ck.clay * s)) * B0) := by
        refine integral_mono_ae ?_ (integrable_const _) ?_
        · simpa only [Real.norm_eq_abs] using houter_int
        · filter_upwards [hae_wrap] with x hx
          exact (hslice_int (wrapL x)).2.trans (mul_le_mul_of_nonneg_left hx (by have := ck.hC0; positivity))
    _ = CH * ck.C0 * Real.exp (-(ck.clay * s)) * B0 := by
        rw [integral_const, smul_eq_mul, measureReal_def, hvol, one_mul]

lemma micro_dhm_product_collapse {Mbar P R M1 E1 C1 E_err εHS θ : ℝ} {s : ℕ}
    (hs : 1 ≤ s) (hM : 0 < Mbar) (hMP : Mbar ≤ P) (_hP : 1 ≤ P) (hR : 1 ≤ R)
    (hM1 : 1 ≤ M1) (_hE1 : 0 ≤ E1) (hC1 : 0 ≤ C1) (hEerr : 0 ≤ E_err)
    (hE_le : E1 ≤ C1 * E_err) (hehs : 0 < εHS) :
    let Cprod := max (5 * P * R) (max 1 C1 * M1)
    Mbar ^ s * (εHS ^ θ + R ^ s * (5 * (s : ℝ) ^ 2 * εHS ^ 3)) + (s : ℝ) * M1 ^ (s - 1) * E1 ≤
      Cprod ^ s * (εHS ^ θ + (s : ℝ) ^ 2 * εHS ^ 3 + (s : ℝ) * E_err) := by
  intro Cprod
  have h5PR : 5 * P * R ≤ Cprod := le_max_left _ _
  have hCM1 : max 1 C1 * M1 ≤ Cprod := le_max_right _ _
  have hCprod_ge1 : 1 ≤ Cprod := by
    have : 1 ≤ 5 * P * R := by nlinarith
    exact this.trans h5PR
  have h1 : Mbar ^ s ≤ Cprod ^ s :=
    pow_le_pow_left₀ hM.le (hMP.trans (by nlinarith : P ≤ 5 * P * R) |>.trans h5PR) s
  have h2 : Mbar ^ s * (R ^ s * 5) ≤ Cprod ^ s := by
    have h5s : (5 : ℝ) ≤ 5 ^ s :=
      le_self_pow₀ (show (1 : ℝ) ≤ 5 by norm_num) (by omega : s ≠ 0)
    calc Mbar ^ s * (R ^ s * 5) = 5 * (Mbar * R) ^ s := by rw [mul_pow]; ring
      _ ≤ 5 ^ s * (P * R) ^ s :=
          mul_le_mul h5s (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hMP (by positivity)) s)
            (by positivity) (by positivity)
      _ = (5 * P * R) ^ s := by rw [← mul_pow]; ring_nf
      _ ≤ Cprod ^ s := pow_le_pow_left₀ (by positivity) h5PR s
  have h3 : M1 ^ (s - 1) * C1 ≤ Cprod ^ s := by
    have hC1_le : C1 ≤ (max 1 C1) ^ s :=
      (le_max_right 1 C1).trans (le_self_pow₀ (le_max_left 1 C1) (by omega : s ≠ 0))
    have hM1_le : M1 ^ (s - 1) ≤ M1 ^ s := pow_le_pow_right₀ hM1 (Nat.sub_le s 1)
    calc M1 ^ (s - 1) * C1 ≤ M1 ^ s * (max 1 C1) ^ s :=
          mul_le_mul hM1_le hC1_le hC1 (by positivity)
      _ = (max 1 C1 * M1) ^ s := by rw [← mul_pow, mul_comm]
      _ ≤ Cprod ^ s := pow_le_pow_left₀ (by positivity) hCM1 s
  have hterm1 : Mbar ^ s * εHS ^ θ ≤ Cprod ^ s * εHS ^ θ :=
    mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hehs.le θ)
  have hterm2 : Mbar ^ s * (R ^ s * (5 * (s : ℝ) ^ 2 * εHS ^ 3)) ≤ Cprod ^ s * ((s : ℝ) ^ 2 * εHS ^ 3) := by
    have heq : Mbar ^ s * (R ^ s * (5 * (s : ℝ) ^ 2 * εHS ^ 3)) =
        (Mbar ^ s * (R ^ s * 5)) * ((s : ℝ) ^ 2 * εHS ^ 3) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have hterm3 : (s : ℝ) * M1 ^ (s - 1) * E1 ≤ Cprod ^ s * ((s : ℝ) * E_err) := by
    calc (s : ℝ) * M1 ^ (s - 1) * E1
        ≤ (s : ℝ) * M1 ^ (s - 1) * (C1 * E_err) :=
          mul_le_mul_of_nonneg_left hE_le (by positivity)
      _ = (M1 ^ (s - 1) * C1) * ((s : ℝ) * E_err) := by ring
      _ ≤ Cprod ^ s * ((s : ℝ) * E_err) := mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

lemma micro_F_rho_bound {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q B Cw a Mbar R_rho : ℝ} (hB : 0 ≤ B) (ha : 0 < a) (hMa : a ≤ Mbar)
    (hR : (Ubar.ρ + Cw * B) / a ≤ R_rho) (hR_nn : 0 ≤ R_rho)
    (hCw_pf : ∀ {f : Vel → ℝ} {B' : ℝ}, 0 ≤ B' → Measurable f →
      (∀ᵐ v : Vel, weightQ q Ubar.bulkVel v * |f v| ≤ B') →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ Cw * B')
    {f : Vel → ℝ} (hfm : Measurable f)
    (hfb : ∀ v : Vel, weightQ q Ubar.bulkVel v * |f v - localMaxwellian Ubar v| ≤ B) :
    (∫ v : Vel, f v) ≤ Mbar * R_rho := by
  let μ := localMaxwellian Ubar
  obtain ⟨hμ1, _, _⟩ := micro_maxwellian_moments_int hU
  obtain ⟨hd1, _, _, hdn⟩ := hCw_pf hB (hfm.sub (micro_maxwellian_meas Ubar))
    (Eventually.of_forall hfb)
  have hd1' : Integrable (fun v : Vel => f v - μ v) := hd1
  have hsplit : f = fun v => (f v - μ v) + μ v := funext fun v => by ring
  rw [hsplit, integral_add hd1' hμ1]
  have hμ_rho : (∫ v : Vel, μ v) = Ubar.ρ := congrArg EulerState.ρ (moments_localMaxwellian hU)
  have hd_rho : (∫ v : Vel, (f v - μ v)) ≤ Cw * B := by
    have h1 : |(moments (fun v => f v - μ v)).ρ| ≤ (moments (fun v => f v - μ v)).norm := by
      unfold EulerState.norm
      linarith [abs_nonneg (moments (fun v => f v - μ v)).m,
        abs_nonneg (moments (fun v => f v - μ v)).E]
    exact (le_abs_self _).trans (h1.trans hdn)
  rw [hμ_rho]
  have h1 : Ubar.ρ + Cw * B ≤ a * R_rho := by
    have := mul_le_mul_of_nonneg_left hR ha.le
    rwa [mul_div_cancel₀ _ ha.ne'] at this
  have h2 : a * R_rho ≤ Mbar * R_rho := mul_le_mul_of_nonneg_right hMa hR_nn
  linarith

end HardSphereEuler
