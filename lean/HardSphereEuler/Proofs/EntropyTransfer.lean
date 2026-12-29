-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.GaussLowerAndGluing
public import HardSphereEuler.Proofs.V2BridgeHelpers
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import HardSphereEuler.Proofs.MaxwellianEntropy

import Mathlib

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace HardSphereEuler

open MeasureTheory.Measure

private abbrev ETField := ℝ → ℝ → Vel → ℝ

private noncomputable def etScale (k : ℝ) (F : ETField) : ETField :=
  fun t x v => k * F t x v

private noncomputable def etD (ε : ℝ) (F : ETField) (t x : ℝ) : ℝ :=
  ε⁻¹ * (exactCollisionDissipation (F t x)).toReal

private noncomputable def etE (μ : Vel → ℝ) (F : ETField) (t x : ℝ) : ℝ :=
  relEntDensity μ (F t x)

private noncomputable def etJ (μ : Vel → ℝ) (F : ETField) (t x : ℝ) : ℝ :=
  relEntFlux μ (F t x)

private noncomputable def etBulk (μ : Vel → ℝ) (F : ETField)
    (ψ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => ψ s x) t * etE μ F t x +
    deriv (fun y => ψ t y) x * etJ μ F t x

private noncomputable def etFull (ε T : ℝ) (F : ETField) (ψ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Icc 0 T, ∫ x : ℝ, ψ t x * etD ε F t x

private noncomputable def etSlab (ε T R : ℝ) (F : ETField)
    (χ : ℝ → ℝ → ℝ) : ℝ :=
  ∫ t in Icc 0 T, ∫ x in Icc (-R) R, χ t x * etD ε F t x

private def ETBalance (μ : Vel → ℝ) (ε T : ℝ) (F : ETField)
    (ψ : ℝ → ℝ → ℝ) : Prop :=
  (∫ x : ℝ, ψ T x * etE μ F T x) -
    (∫ x : ℝ, ψ 0 x * etE μ F 0 x) -
    (∫ t in Icc 0 T, ∫ x : ℝ, etBulk μ F ψ t x) +
    etFull ε T F ψ = 0

private lemma et_Q_scale (k : ℝ) (f : Vel → ℝ) (v : Vel) :
    boltzmannQ (fun w => k * f w) (fun w => k * f w) v =
      k ^ 2 * boltzmannQ f f v := by
  unfold boltzmannQ
  rw [mul_left_comm (k ^ 2) (1 / 4 : ℝ)]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

private lemma et_scale_mild {k ε T : ℝ} (hk : 0 < k)
    {F : ETField} (hF : IsMildSolOn ε 0 T F) :
    IsMildSolOn (k * ε) 0 T (etScale k F) := by
  constructor
  · intro t ht
    filter_upwards [hF.1 t ht] with p hp
    exact mul_nonneg hk.le hp
  · intro t ht
    filter_upwards [hF.2 t ht] with p hp
    have hq (s y : ℝ) :
        boltzmannQ (etScale k F s y) (etScale k F s y) p.2 =
          k ^ 2 * boltzmannQ (F s y) (F s y) p.2 :=
      et_Q_scale k (F s y) p.2
    simp only [hq, intervalIntegral.integral_const_mul]
    unfold etScale
    rw [hp, mul_inv_rev]
    have he (a b : ℝ) :
        k * (a + ε⁻¹ * b) = k * a + ε⁻¹ * k⁻¹ * (k ^ 2 * b) := by
      field_simp
      <;> ring
    exact he _ _

private lemma et_phi_scale {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    phiZero (k ^ 2 * a) (k ^ 2 * b) =
      ENNReal.ofReal (k ^ 2) * phiZero a b := by
  have hk2 : 0 < k ^ 2 := sq_pos_of_pos hk
  have hn : ENNReal.ofReal (k ^ 2) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hk2
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · simp [phiZero, ha, hb]
    · simp [phiZero, ha, hb, hk2.ne', ENNReal.mul_top hn]
  · by_cases hb : b = 0
    · simp [phiZero, ha, hb, hk2.ne', ENNReal.mul_top hn]
    · simp only [phiZero, mul_eq_zero, hk2.ne', ha, hb, false_or, false_and,
        ↓reduceIte]
      rw [mul_div_mul_left _ _ hk2.ne', ← mul_sub, mul_assoc,
        ENNReal.ofReal_mul hk2.le]

private lemma et_exact_scale {k : ℝ} (hk : 0 < k) (f : Vel → ℝ) :
    exactCollisionDissipation (fun v => k * f v) =
      ENNReal.ofReal (k ^ 2) * exactCollisionDissipation f := by
  have he (a b : ℝ) : k * a * (k * b) = k ^ 2 * (a * b) := by ring
  unfold exactCollisionDissipation
  rw [mul_left_comm (ENNReal.ofReal (k ^ 2)) (ENNReal.ofReal (1 / 8 : ℝ))]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards with v
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards with w
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr_ae
  filter_upwards with σ
  rw [he, he, et_phi_scale hk, mul_left_comm]

private lemma et_D_scale {k : ℝ} (hk : 0 < k) (ε : ℝ)
    (F : ETField) (t x : ℝ) :
    etD (k * ε) (etScale k F) t x = k * etD ε F t x := by
  unfold etD etScale
  rw [et_exact_scale hk, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg k),
    mul_inv_rev]
  field_simp
  <;> ring

private lemma et_slab_scale {k : ℝ} (hk : 0 < k) (ε T R : ℝ)
    (F : ETField) (χ : ℝ → ℝ → ℝ) :
    etSlab (k * ε) T R (etScale k F) χ = k * etSlab ε T R F χ := by
  unfold etSlab
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [et_D_scale hk]
  ring

private lemma et_log_bound {a m : ℝ} (ha : 0 < a) (hm : 0 < m) :
    |Real.log (a / m)| ≤
      2 * (Real.sqrt a / Real.sqrt m + Real.sqrt m / Real.sqrt a) := by
  have hsa := Real.sqrt_pos.2 ha
  have hsm := Real.sqrt_pos.2 hm
  have hp : 0 < Real.sqrt a / Real.sqrt m := div_pos hsa hsm
  have hq : 0 < Real.sqrt m / Real.sqrt a := div_pos hsm hsa
  have he : a / m = (Real.sqrt a / Real.sqrt m) ^ 2 := by
    rw [div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hm.le]
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos hq
  have hi : Real.log (Real.sqrt m / Real.sqrt a) =
      -Real.log (Real.sqrt a / Real.sqrt m) := by
    rw [← Real.log_inv, inv_div]
  rw [hi] at h₂
  rw [he, Real.log_pow, Nat.cast_ofNat]
  apply abs_le.mpr
  constructor <;> linarith

private lemma et_rel_ordered {a b m : ℝ} (hm : 0 < m)
    (hb : 0 ≤ b) (hba : b ≤ a) :
    |relEntIntegrand m a - relEntIntegrand m b| ≤
      (a - b) * (1 + |Real.log (a / m)|) := by
  have hd := sub_nonneg.mpr hba
  have hu := mul_le_mul_of_nonneg_left (le_abs_self (Real.log (a / m))) hd
  have hl := mul_le_mul_of_nonneg_left (neg_le_abs (Real.log (a / m))) hd
  rcases hb.eq_or_lt with hb | hb
  · subst b
    unfold relEntIntegrand
    simp only [zero_div, Real.log_zero, zero_mul, sub_zero] at *
    apply abs_le.mpr
    constructor <;> nlinarith
  · have ha := lt_of_lt_of_le hb hba
    have hlog : Real.log (a / m) - Real.log (b / m) = Real.log (a / b) := by
      rw [Real.log_div ha.ne' hm.ne', Real.log_div hb.ne' hm.ne',
        Real.log_div ha.ne' hb.ne']
      ring
    have h₁ : 0 ≤ b * Real.log (a / b) :=
      mul_nonneg hb.le (Real.log_nonneg ((one_le_div hb).mpr hba))
    have h₂ : b * Real.log (a / b) ≤ a - b := by
      calc
        _ ≤ b * (a / b - 1) :=
          mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos ha hb)) hb.le
        _ = a - b := by field_simp <;> ring
    have he :
        relEntIntegrand m a - relEntIntegrand m b =
          (a - b) * Real.log (a / m) - (a - b) + b * Real.log (a / b) := by
      unfold relEntIntegrand
      rw [← hlog]
      ring
    rw [he]
    apply abs_le.mpr
    constructor <;> nlinarith

private lemma et_rel_half_ordered {a b m S d : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hba : b ≤ a)
    (hmS : m ≤ S * Real.sqrt m) (haS : a ≤ S * Real.sqrt m)
    (hd : 0 ≤ d) (hab : a - b ≤ d ^ 2) :
    |relEntIntegrand m a - relEntIntegrand m b| ≤ d * (5 * S) := by
  have hsm := Real.sqrt_pos.2 hm
  have hms : Real.sqrt m ≤ S := by
    apply (mul_le_mul_iff_left₀ hsm).mp
    rw [← sq, Real.sq_sqrt hm.le]
    exact hmS
  have hS := hsm.le.trans hms
  rcases (hb.trans hba).eq_or_lt with ha | ha
  · have hb0 : b = 0 := le_antisymm (by linarith) hb
    rw [← ha, hb0, sub_self, abs_zero]
    positivity
  have hsa := Real.sqrt_pos.2 ha
  have has : Real.sqrt a ≤ S := by
    have h₁ : a ≤ S ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hms hS]
    nlinarith [Real.sq_sqrt ha.le]
  have hdiff : a - b ≤ d * Real.sqrt a := by
    have hab0 := sub_nonneg.mpr hba
    have h₁ := Real.sqrt_le_sqrt hab
    rw [Real.sqrt_sq hd] at h₁
    have h₂ := Real.sqrt_le_sqrt (show a - b ≤ a by linarith)
    calc
      a - b = Real.sqrt (a - b) * Real.sqrt (a - b) := by
        rw [← sq, Real.sq_sqrt hab0]
      _ ≤ d * Real.sqrt a :=
        mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hd
  have hratio : a / Real.sqrt m ≤ S := (div_le_iff₀ hsm).mpr haS
  have h₃ :
      Real.sqrt a *
        (1 + 2 * (Real.sqrt a / Real.sqrt m + Real.sqrt m / Real.sqrt a)) =
        Real.sqrt a + 2 * (a / Real.sqrt m + Real.sqrt m) := by
    have he : Real.sqrt a * (Real.sqrt a / Real.sqrt m) = a / Real.sqrt m := by
      rw [← mul_div_assoc, ← sq, Real.sq_sqrt ha.le]
    have hf : Real.sqrt a * (Real.sqrt m / Real.sqrt a) = Real.sqrt m := by
      field_simp
    rw [mul_add, mul_one, mul_left_comm (Real.sqrt a) 2, mul_add, he, hf]
  calc
    _ ≤ (a - b) * (1 + |Real.log (a / m)|) :=
      et_rel_ordered hm hb hba
    _ ≤ (d * Real.sqrt a) *
        (1 + 2 * (Real.sqrt a / Real.sqrt m + Real.sqrt m / Real.sqrt a)) := by
      exact mul_le_mul hdiff (add_le_add le_rfl (et_log_bound ha hm))
        (by positivity) (by positivity)
    _ = d * (Real.sqrt a + 2 * (a / Real.sqrt m + Real.sqrt m)) := by
      rw [mul_assoc, h₃]
    _ ≤ d * (5 * S) := by
      apply mul_le_mul_of_nonneg_left _ hd
      linarith

private lemma et_rel_half {a b m S d : ℝ}
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hmS : m ≤ S * Real.sqrt m)
    (haS : a ≤ S * Real.sqrt m) (hbS : b ≤ S * Real.sqrt m)
    (hd : 0 ≤ d) (hab : |a - b| ≤ d ^ 2) :
    |relEntIntegrand m a - relEntIntegrand m b| ≤ d * (5 * S) := by
  rcases le_total b a with h | h
  · exact et_rel_half_ordered hm hb h hmS haS hd
      ((le_abs_self _).trans hab)
  · rw [abs_sub_comm]
    exact et_rel_half_ordered hm ha h hmS hbS hd
      (by rw [abs_sub_comm] at hab; exact (le_abs_self _).trans hab)

private structure ETPair (d B a b : ℝ) : Prop where
  left : |a| ≤ B
  right : |b| ≤ B
  diff : |a - b| ≤ d * B

private lemma ETPair.enlarge {d B B' a b : ℝ} (h : ETPair d B a b)
    (hd : 0 ≤ d) (hB : B ≤ B') : ETPair d B' a b :=
  ⟨h.left.trans hB, h.right.trans hB,
    h.diff.trans (mul_le_mul_of_nonneg_left hB hd)⟩

private lemma ETPair.mul {d B a b : ℝ} (h : ETPair d B a b) (c : ℝ) :
    ETPair d (|c| * B) (c * a) (c * b) := by
  constructor
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.left (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left h.right (abs_nonneg _)
  · rw [← mul_sub, abs_mul, mul_left_comm d]
    exact mul_le_mul_of_nonneg_left h.diff (abs_nonneg _)

private lemma ETPair.add {d B C a b a' b' : ℝ}
    (h : ETPair d B a b) (h' : ETPair d C a' b') :
    ETPair d (B + C) (a + a') (b + b') := by
  constructor
  · exact (abs_add_le _ _).trans (add_le_add h.left h'.left)
  · exact (abs_add_le _ _).trans (add_le_add h.right h'.right)
  · rw [add_sub_add_comm, mul_add]
    exact (abs_add_le _ _).trans (add_le_add h.diff h'.diff)

private lemma et_pair_integral {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {d : ℝ} {B f g : α → ℝ}
    (hB : Integrable B ν) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ x ∂ν, ETPair d (B x) (f x) (g x)) :
    ETPair d (∫ x, B x ∂ν) (∫ x, f x ∂ν) (∫ x, g x ∂ν) := by
  have h₁ : ∀ᵐ x ∂ν, ‖f x‖ ≤ B x := by
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs] using hx.left
  have h₂ : ∀ᵐ x ∂ν, ‖g x‖ ≤ B x := by
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs] using hx.right
  have hfi := hB.mono' hf.aestronglyMeasurable h₁
  have hgi := hB.mono' hg.aestronglyMeasurable h₂
  constructor
  · simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hB h₁
  · simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le hB h₂
  · rw [← integral_sub hfi hgi, ← integral_const_mul]
    rw [← Real.norm_eq_abs]
    apply norm_integral_le_of_norm_le (hB.const_mul d)
    filter_upwards [h] with x hx
    simpa only [Real.norm_eq_abs] using hx.diff

private lemma et_temp_pos {U : EulerState} (hU : U.IsPhysical) :
    0 < U.temp := by
  exact div_pos (sub_pos.mpr hU.2) (mul_pos (by norm_num) (sq_pos_of_pos hU.1))

private noncomputable def etG (b : ℝ) (z v : Vel) : ℝ :=
  Real.exp (-b * ‖v - z‖ ^ 2)

private lemma et_gauss_integrable {b : ℝ} (hb : 0 < b) (z : Vel) :
    Integrable (etG b z) := by
  let r := Real.sqrt (2 * b)
  let c := (2 * Real.pi * 1) ^ (-(3 : ℝ) / 2)
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hc : 0 < c := by unfold c; positivity
  have hs : Integrable (standardMaxwellian 3) volume :=
    integrable_standardMaxwellian 3
  have hp (v : Vel) : 0 < standardMaxwellian 3 v :=
    globalMaxwellian_pos zero_lt_one zero_lt_one 0 v
  have hn : (∫ v : Vel, standardMaxwellian 3 v) ≠ 0 := by
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun v => (hp v).le) hs).mp he
    obtain ⟨v, hv⟩ := hz.exists
    exact (hp v).ne' hv
  have he (v : Vel) :
      standardMaxwellian 3 (r • v) = c * Real.exp (-b * ‖v‖ ^ 2) := by
    unfold standardMaxwellian globalMaxwellian c
    rw [sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow]
    have hr₂ : r ^ 2 = 2 * b := Real.sq_sqrt (by positivity)
    rw [hr₂]
    push_cast
    ring_nf
  have h : Integrable (fun v : Vel => Real.exp (-b * ‖v‖ ^ 2)) := by
    by_contra hbad
    have hz : (∫ v : Vel, standardMaxwellian 3 (r • v)) = 0 := by
      simp_rw [he]
      rw [integral_const_mul, integral_undef hbad, mul_zero]
    rw [Measure.integral_comp_smul, smul_eq_mul] at hz
    exact (mul_ne_zero (by positivity) hn) hz
  change Integrable (fun v : Vel => Real.exp (-b * ‖v - z‖ ^ 2))
  simpa only [sub_eq_add_neg] using h.comp_add_right (-z)

private lemma et_gauss_norm {b : ℝ} (hb : 0 < b) (z : Vel) :
    Integrable (fun v : Vel => (1 + ‖v‖) * etG b z v) := by
  let r := b / 2
  have hr : 0 < r := by unfold r; positivity
  have hi := (et_gauss_integrable hr z).const_mul (2 + ‖z‖ + r⁻¹)
  apply hi.mono'
  · unfold etG
    exact (by fun_prop : Measurable
      (fun v : Vel => (1 + ‖v‖) * Real.exp (-b * ‖v - z‖ ^ 2))).aestronglyMeasurable
  · filter_upwards with v
    have hv' : ‖v‖ ≤ ‖v - z‖ + ‖z‖ := norm_le_norm_sub_add v z
    have he : 1 ≤ Real.exp (r * ‖v - z‖ ^ 2) :=
      Real.one_le_exp (by positivity)
    have he' : r * ‖v - z‖ ^ 2 ≤ Real.exp (r * ‖v - z‖ ^ 2) :=
      (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
    have hs : ‖v - z‖ ^ 2 ≤ r⁻¹ * Real.exp (r * ‖v - z‖ ^ 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
      exact he'
    have h₁ : 1 + ‖v‖ ≤
        (2 + ‖z‖ + r⁻¹) * Real.exp (r * ‖v - z‖ ^ 2) := by
      have hz := mul_le_mul_of_nonneg_left he (show 0 ≤ 2 + ‖z‖ by positivity)
      nlinarith [sq_nonneg (‖v - z‖ - 1)]
    change ‖(1 + ‖v‖) * etG b z v‖ ≤ (2 + ‖z‖ + r⁻¹) * etG r z v
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold etG; positivity)]
    unfold etG
    calc
      _ ≤ ((2 + ‖z‖ + r⁻¹) * Real.exp (r * ‖v - z‖ ^ 2)) *
          Real.exp (-b * ‖v - z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        unfold r
        ring

private lemma et_gauss_flux {b : ℝ} (hb : 0 < b) (z : Vel) :
    Integrable (fun v : Vel => (1 + |v 0|) * etG b z v) := by
  apply (et_gauss_norm hb z).mono'
  · unfold etG
    exact (by fun_prop : Measurable
      (fun v : Vel => (1 + |v 0|) * Real.exp (-b * ‖v - z‖ ^ 2))).aestronglyMeasurable
  · filter_upwards with v
    have hv : |v 0| ≤ ‖v‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    change ‖(1 + |v 0|) * etG b z v‖ ≤ (1 + ‖v‖) * etG b z v
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold etG; positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

private structure ETProfile (μ : Vel → ℝ) (q u D : ℝ) (S : Vel → ℝ) : Prop where
  cap : 1 ≤ D
  pos : ∀ v, 0 < μ v
  meas : Measurable μ
  nonneg : ∀ v, 0 ≤ S v
  upper : ∀ v, S v ≤ D
  sqint : Integrable (fun v => S v ^ 2)
  fluxint : Integrable (fun v => (1 + |v 0|) * S v)
  envelope : ∀ v, μ v + (weightQ q u v)⁻¹ ≤ S v * Real.sqrt (μ v)

private lemma et_profile {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq₁ : 1 / (4 * U.temp) < q) (hq₂ : q < 1 / (2 * U.temp)) :
    ∃ D : ℝ, ∃ S : Vel → ℝ, ETProfile (localMaxwellian U) q U.bulkVel D S := by
  let z := U.bulkVel • e1
  let a := 1 / (4 * U.temp)
  let b := q - a
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  let c := (A + 1) / Real.sqrt A
  have ht := et_temp_pos hU
  have hρ := hU.1
  have hA : 0 < A := by unfold A; positivity
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := sub_pos.mpr hq₁
  have hq : q < 2 * a := by
    unfold a
    convert hq₂ using 1
    ring
  have hμ (v : Vel) :
      localMaxwellian U v = A * Real.exp (-(2 * a) * ‖v - z‖ ^ 2) := by
    unfold localMaxwellian A a z
    congr 2
    ring
  have hsqrt (v : Vel) :
      Real.sqrt (localMaxwellian U v) =
        Real.sqrt A * Real.exp (-a * ‖v - z‖ ^ 2) := by
    rw [hμ, Real.sqrt_mul hA.le]
    have he : Real.exp (-(2 * a) * ‖v - z‖ ^ 2) =
        Real.exp (-a * ‖v - z‖ ^ 2) ^ 2 := by
      rw [sq (Real.exp _), ← Real.exp_add]
      congr 1
      ring
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  refine ⟨1 + c, fun v => c * etG b z v, ?_⟩
  constructor
  · linarith
  · intro v
    rw [hμ]
    positivity
  · unfold localMaxwellian
    fun_prop
  · intro v
    unfold etG
    positivity
  · intro v
    have he : Real.exp (-b * ‖v - z‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hb.le) (sq_nonneg _))
    unfold etG
    nlinarith
  · have hi := (et_gauss_integrable (show 0 < 2 * b by positivity) z).const_mul (c ^ 2)
    apply hi.congr
    filter_upwards with v
    change c ^ 2 * etG (2 * b) z v = (c * etG b z v) ^ 2
    unfold etG
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add]
    congr 2
    ring
  · apply ((et_gauss_flux hb z).const_mul c).congr
    filter_upwards with v
    change c * ((1 + |v 0|) * etG b z v) = (1 + |v 0|) * (c * etG b z v)
    ring
  · intro v
    have hw : (weightQ q U.bulkVel v)⁻¹ = Real.exp (-q * ‖v - z‖ ^ 2) := by
      unfold weightQ z
      rw [← Real.exp_neg, neg_mul]
    have hcA : c * Real.sqrt A = A + 1 := by
      unfold c
      exact div_mul_cancel₀ _ (Real.sqrt_pos.2 hA).ne'
    have hsmall :
        Real.exp (-(2 * a) * ‖v - z‖ ^ 2) ≤ Real.exp (-q * ‖v - z‖ ^ 2) :=
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hq.le) (sq_nonneg _))
    rw [hsqrt, hμ, hw]
    change _ ≤ c * Real.exp (-b * ‖v - z‖ ^ 2) *
      (Real.sqrt A * Real.exp (-a * ‖v - z‖ ^ 2))
    rw [mul_mul_mul_comm, hcA, ← Real.exp_add]
    have he : -b * ‖v - z‖ ^ 2 + -a * ‖v - z‖ ^ 2 = -q * ‖v - z‖ ^ 2 := by
      unfold b
      ring
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hsmall hA.le]

private def ETBound (μ : Vel → ℝ) (q u T : ℝ) (F : ETField) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
    0 ≤ F t p.1 p.2 ∧ F t p.1 p.2 ≤ μ p.2 + (weightQ q u p.2)⁻¹

private lemma et_slices {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (t x : ℝ) : Measurable (F t x) := by
  exact hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma et_H_bound {μ : Vel → ℝ} {q u D T : ℝ} {S : Vel → ℝ}
    (hP : ETProfile μ q u D S) {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hB : ETBound μ q u T F) :
    ∃ M > 0, ∀ t ∈ Icc 0 T, ∀ᵐ x : ℝ,
      Integrable (fun v : Vel => (F t x v) ^ 2 / μ v) ∧ normH μ (F t x) ≤ M := by
  refine ⟨1 + Real.sqrt (∫ v, S v ^ 2), by positivity, ?_⟩
  intro t ht
  filter_upwards [ae_ae_of_ae_prod (hB t ht)] with x hx
  have hle : ∀ᵐ v : Vel, (F t x v) ^ 2 / μ v ≤ S v ^ 2 := by
    filter_upwards [hx] with v hv
    have hm := hP.pos v
    have hfv : F t x v ≤ S v * Real.sqrt (μ v) :=
      hv.2.trans (hP.envelope v)
    apply (div_le_iff₀ hm).mpr
    have hsq := pow_le_pow_left₀ hv.1 hfv 2
    rw [mul_pow, Real.sq_sqrt hm.le] at hsq
    exact hsq
  have hi : Integrable (fun v : Vel => (F t x v) ^ 2 / μ v) := by
    apply hP.sqint.mono' (((et_slices hF t x).pow_const 2).div hP.meas).aestronglyMeasurable
    filter_upwards [hle] with v hv
    have hm := hP.pos v
    change ‖F t x v ^ 2 / μ v‖ ≤ S v ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hm.le)]
    exact hv
  refine ⟨hi, ?_⟩
  unfold normH normHsq
  have h := Real.sqrt_le_sqrt (integral_mono_ae hi hP.sqint hle)
  linarith

private lemma et_prod_ae {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} [SFinite ξ]
    {P : α × β → Prop} (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ a ∂ν, ∀ᵐ b ∂ξ, P (a, b)) :
    ∀ᵐ p ∂ν.prod ξ, P p := by
  rw [ae_iff]
  change ν.prod ξ {p | P p}ᶜ = 0
  rw [Measure.prod_apply hm.compl]
  calc
    _ = ∫⁻ _a, (0 : ℝ≥0∞) ∂ν := by
      apply lintegral_congr_ae
      filter_upwards [h] with a ha
      exact ae_iff.mp ha
    _ = 0 := by simp

private lemma et_ae_refine {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {P : α → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∃ Q : α → Prop, MeasurableSet {x | Q x} ∧
      (∀ᵐ x ∂ν, Q x) ∧ ∀ x, Q x → P x := by
  let s := {x | ¬ P x}
  have hs : ν (toMeasurable ν s) = 0 := by
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  refine ⟨fun x => x ∉ toMeasurable ν s,
    (measurableSet_toMeasurable ν s).compl, ?_, ?_⟩
  · rw [ae_iff]
    simpa using hs
  · intro x hx
    by_contra hp
    exact hx (subset_toMeasurable ν s hp)

private lemma et_pres_ae {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} {f : α → β}
    (hf : MeasurePreserving f ν ξ) {P : β → Prop}
    (h : ∀ᵐ y ∂ξ, P y) :
    ∀ᵐ x ∂ν, P (f x) := by
  obtain ⟨Q, hm, hQ, hi⟩ := et_ae_refine h
  have hq : ∀ᵐ x ∂ν, Q (f x) := by
    rw [ae_iff]
    change ν (f ⁻¹' {y | Q y}ᶜ) = 0
    rw [← Measure.map_apply hf.measurable hm.compl, hf.map_eq]
    exact ae_iff.mp hQ
  filter_upwards [hq] with x hx
  exact hi _ hx

private lemma et_ae_fst {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} [SFinite ξ]
    {P : α → Prop} (h : ∀ᵐ x ∂ν, P x) :
    ∀ᵐ p ∂ν.prod ξ, P p.1 := by
  obtain ⟨Q, hm, hQ, hi⟩ := et_ae_refine h
  have hp : ∀ᵐ p ∂ν.prod ξ, Q p.1 := by
    apply et_prod_ae (P := fun p : α × β => Q p.1)
      (hm.preimage measurable_fst)
    filter_upwards [hQ] with x hx
    exact Eventually.of_forall fun _ => hx
  filter_upwards [hp] with p hq
  exact hi _ hq

private lemma et_ae_snd {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} [SFinite ξ]
    {P : β → Prop} (h : ∀ᵐ y ∂ξ, P y) :
    ∀ᵐ p ∂ν.prod ξ, P p.2 := by
  obtain ⟨Q, hm, hQ, hi⟩ := et_ae_refine h
  have hp : ∀ᵐ p ∂ν.prod ξ, Q p.2 := by
    apply et_prod_ae (P := fun p : α × β => Q p.2)
      (hm.preimage measurable_snd)
    exact Eventually.of_forall fun _ => hQ
  filter_upwards [hp] with p hq
  exact hi _ hq

private lemma et_prod_reverse {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {ν : Measure α} {ξ : Measure β} [SFinite ν] [SFinite ξ]
    {P : α × β → Prop} (h : ∀ᵐ p ∂ν.prod ξ, P p) :
    ∀ᵐ b ∂ξ, ∀ᵐ a ∂ν, P (a, b) := by
  have hs : MeasurePreserving (@Prod.swap β α) (ξ.prod ν) (ν.prod ξ) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  have hp : ∀ᵐ p ∂ξ.prod ν, P p.swap := et_pres_ae hs h
  exact ae_ae_of_ae_prod hp

private lemma et_shift_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (a : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - a * p.2 0, p.2) := by
  obtain ⟨Q, hm, hQ, hi⟩ := et_ae_refine h
  have h' : ∀ᵐ p : Vel × ℝ, Q (p.2 - a * p.1 0, p.1) := by
    apply et_prod_ae
    · exact hm.preimage (by fun_prop :
        Measurable (fun p : Vel × ℝ => (p.2 - a * p.1 0, p.1)))
    · filter_upwards [et_prod_reverse hQ] with v hv
      have hv' := et_pres_ae
        (measurePreserving_add_right volume (-(a * v 0))) hv
      simpa only [sub_eq_add_neg] using hv'
  have hs : MeasurePreserving (@Prod.swap ℝ Vel)
      (volume.prod volume) (volume.prod volume) :=
    ⟨measurable_swap, Measure.prod_swap⟩
  filter_upwards [et_pres_ae hs h'] with p hp
  exact hi _ hp

set_option maxHeartbeats 1000000 in
private lemma et_Q_meas {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel =>
      boltzmannQ (F p.1 p.2.1) (F p.1 p.2.1) p.2.2) := by
  have hcomp {v : ((ℝ × ℝ × Vel) × Vel) × Vel → Vel}
      (hv : Measurable v) :
      Measurable (fun p => F p.1.1.1 p.1.1.2.1 (v p)) :=
    hF.comp (measurable_fst.fst.fst.prodMk
      (measurable_fst.fst.snd.fst.prodMk hv))
  let I := fun (p : ((ℝ × ℝ × Vel) × Vel) × Vel) =>
    let t := p.1.1.1
    let x := p.1.1.2.1
    let v := p.1.1.2.2
    let w := p.1.2
    let σ := p.2
    |inner ℝ (v - w) σ| *
      (F t x (elasticPostVel v w σ) * F t x (elasticPostVelStar v w σ) +
       F t x (elasticPostVel v w σ) * F t x (elasticPostVelStar v w σ) -
       F t x v * F t x w - F t x v * F t x w)
  have hi : Measurable I := by
    unfold I
    dsimp only
    apply Measurable.mul
    · fun_prop
    · apply Measurable.sub
      · apply Measurable.sub
        · apply Measurable.add
          · apply Measurable.mul
            · apply hcomp <;> unfold elasticPostVel <;> fun_prop
            · apply hcomp <;> unfold elasticPostVelStar <;> fun_prop
          · apply Measurable.mul
            · apply hcomp <;> unfold elasticPostVel <;> fun_prop
            · apply hcomp <;> unfold elasticPostVelStar <;> fun_prop
        · apply Measurable.mul <;> apply hcomp <;> fun_prop
      · apply Measurable.mul <;> apply hcomp <;> fun_prop
  have hi' : Measurable (fun p : (ℝ × ℝ × Vel) × Vel =>
      ∫ σ, I (p, σ) ∂sphereSurfaceMeasure 3) :=
    hi.stronglyMeasurable.integral_prod_right'.measurable
  have hi'' : Measurable (fun p : ℝ × ℝ × Vel =>
      ∫ w : Vel, ∫ σ, I ((p, w), σ) ∂sphereSurfaceMeasure 3) :=
    hi'.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul hi''

private lemma et_gauss_collision {q : ℝ} (z v w σ : Vel)
    (hσ : ‖σ‖ = 1) :
    etG q z (elasticPostVel v w σ) *
      etG q z (elasticPostVelStar v w σ) =
      etG q z v * etG q z w := by
  have h₁ : elasticPostVel v w σ - z = elasticPostVel (v - z) (w - z) σ := by
    simp only [elasticPostVel, sub_sub_sub_cancel_right]
    abel
  have h₂ : elasticPostVelStar v w σ - z =
      elasticPostVelStar (v - z) (w - z) σ := by
    simp only [elasticPostVelStar, sub_sub_sub_cancel_right]
    abel
  unfold etG
  rw [h₁, h₂, ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
    norm_sq_elasticPostVel_add_norm_sq _ _ hσ]

set_option maxHeartbeats 1500000 in
private lemma et_collision_cap {q : ℝ} (hq : 0 < q) (z : Vel)
    {A : ℝ} (hA : 0 < A) :
    ∃ B : Vel → ℝ, Measurable B ∧ (∀ v, 0 ≤ B v) ∧
      ∀ f : Vel → ℝ, Measurable f →
        (∀ᵐ v : Vel, |f v| ≤ A * etG q z v) →
        ∀ᵐ v : Vel, |boltzmannQ f f v| ≤ B v := by
  let H := fun v => A * etG q z v
  let C := fun v : Vel => (1 + ‖v‖) * (4 * H v * A)
  let W := fun w : Vel => (1 + ‖w‖) * etG q z w
  let m := (sphereSurfaceMeasure 3).real univ
  have hm : 0 ≤ m := measureReal_nonneg
  have hH (v : Vel) : 0 ≤ H v := by unfold H etG; positivity
  have hC (v : Vel) : 0 ≤ C v := by
    have := hH v
    unfold C
    positivity
  have hW (v : Vel) : 0 ≤ W v := by unfold W etG; positivity
  have hi : Integrable W := et_gauss_norm hq z
  have hwi : 0 ≤ ∫ w, W w := integral_nonneg hW
  refine ⟨fun v => (1 / 4 : ℝ) * (m * C v * ∫ w, W w), ?_, ?_, ?_⟩
  · unfold C H etG
    fun_prop
  · intro v
    have := hC v
    positivity
  intro f hf hb
  have hpair : ∀ᵐ p : Vel × Vel,
      |f p.1| ≤ H p.1 ∧ |f p.2| ≤ H p.2 := by
    filter_upwards [et_ae_fst (ξ := (volume : Measure Vel)) hb,
      et_ae_snd (ν := (volume : Measure Vel)) hb] with p hp hp'
    exact ⟨hp, hp'⟩
  have hHmeas : Measurable H := by
    unfold H etG
    fun_prop
  have hpairm : MeasurableSet {p : Vel × Vel |
      |f p.1| ≤ H p.1 ∧ |f p.2| ≤ H p.2} := by
    have h₁ : MeasurableSet {p : Vel × Vel | |f p.1| ≤ H p.1} :=
      (measurableSet_le hf.abs hHmeas).preimage measurable_fst
    have h₂ : MeasurableSet {p : Vel × Vel | |f p.2| ≤ H p.2} :=
      (measurableSet_le hf.abs hHmeas).preimage measurable_snd
    exact h₁.inter h₂
  have hpost : ∀ᵐ p : Vel × Vel, ∀ᵐ σ ∂sphereSurfaceMeasure 3,
      ‖σ‖ = 1 ∧
      |f (elasticPostVel p.1 p.2 σ)| ≤ H (elasticPostVel p.1 p.2 σ) ∧
      |f (elasticPostVelStar p.1 p.2 σ)| ≤ H (elasticPostVelStar p.1 p.2 σ) := by
    let post := fun r : Vel × Vel × Vel =>
      (elasticPostVel r.2.1 r.2.2 r.1, elasticPostVelStar r.2.1 r.2.2 r.1)
    have hpostm : Measurable post := by
      unfold post elasticPostVel elasticPostVelStar
      fun_prop
    have hnorm : MeasurableSet {r : Vel × Vel × Vel | ‖r.1‖ = 1} :=
      measurableSet_eq_fun (by fun_prop) measurable_const
    have hall : ∀ᵐ r ∂(sphereSurfaceMeasure 3).prod (volume : Measure (Vel × Vel)),
        ‖r.1‖ = 1 ∧
        |f (post r).1| ≤ H (post r).1 ∧ |f (post r).2| ≤ H (post r).2 := by
      apply et_prod_ae
      · exact hnorm.inter (hpairm.preimage hpostm)
      · filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
        filter_upwards [et_pres_ae
          (measurePreserving_elasticCollisionEquiv σ hσ) hpair] with p hp
        exact ⟨hσ, hp⟩
    exact et_prod_reverse hall
  filter_upwards [ae_ae_of_ae_prod hpair, ae_ae_of_ae_prod hpost] with v hv hv'
  unfold boltzmannQ
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hi.const_mul (m * C v))
  filter_upwards [hv, hv'] with w hw hw'
  have hconst : Integrable (fun _ : Vel => C v * W w)
      (sphereSurfaceMeasure 3) := integrable_const _
  have he : m * C v * W w =
      ∫ _σ, C v * W w ∂sphereSurfaceMeasure 3 := by
    rw [integral_const, smul_eq_mul]
    unfold m
    ring
  change _ ≤ m * C v * W w
  rw [he]
  apply norm_integral_le_of_norm_le hconst
  filter_upwards [hw'] with σ hσ
  have hpre : |f v * f w| ≤ H v * H w := by
    rw [abs_mul]
    exact mul_le_mul hw.1 hw.2 (abs_nonneg _) (hH v)
  have hafter :
      |f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)| ≤ H v * H w := by
    rw [abs_mul]
    apply (mul_le_mul hσ.2.1 hσ.2.2 (abs_nonneg _) (hH _)).trans
    unfold H
    rw [mul_mul_mul_comm, et_gauss_collision z v w σ hσ.1,
      mul_mul_mul_comm A]
  have hinner : |inner ℝ (v - w) σ| ≤ (1 + ‖v‖) * (1 + ‖w‖) := by
    have h := abs_real_inner_le_norm (v - w) σ
    rw [hσ.1, mul_one] at h
    linarith [norm_sub_le v w, mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  have hfour (a b c : ℝ) (ha : |a| ≤ c) (hb : |b| ≤ c) :
      |a + a - b - b| ≤ 4 * c := by
    obtain ⟨ha₁, ha₂⟩ := abs_le.mp ha
    obtain ⟨hb₁, hb₂⟩ := abs_le.mp hb
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  apply (mul_le_mul hinner (hfour _ _ _ hafter hpre)
    (abs_nonneg _) (by positivity)).trans
  unfold C W H
  exact le_of_eq (by ring)

set_option maxHeartbeats 1500000 in
private lemma et_operator_cap (op : (Vel → ℝ) → Vel → ℝ)
    {F : ETField} {q A : ℝ} {z : Vel} {B : Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hop : Measurable (fun p : ℝ × ℝ × Vel => op (F p.1 p.2.1) p.2.2))
    (hmB : Measurable B)
    (hB : ∀ f : Vel → ℝ, Measurable f →
      (∀ᵐ v : Vel, |f v| ≤ A * etG q z v) →
      ∀ᵐ v : Vel, |op f v| ≤ B v)
    (t : ℝ)
    (hb : ∀ᵐ p : ℝ × Vel, |F t p.1 p.2| ≤ A * etG q z p.2) :
    ∀ᵐ p : ℝ × Vel, |op (F t p.1) p.2| ≤ B p.2 := by
  have hs : Measurable (fun p : ℝ × Vel => op (F t p.1) p.2) :=
    hop.comp (show Measurable (fun p : ℝ × Vel => (t, p)) from
      measurable_const.prodMk measurable_id)
  refine et_prod_ae (ν := (volume : Measure ℝ)) (ξ := (volume : Measure Vel))
    (P := fun p : ℝ × Vel => |op (F t p.1) p.2| ≤ B p.2)
    (measurableSet_le hs.abs (hmB.comp measurable_snd)) ?_
  filter_upwards [ae_ae_of_ae_prod hb] with x hx
  exact hB (F t x) (et_slices hF t x) hx

set_option maxHeartbeats 4000000 in
private lemma et_mild_Q_bound {U : EulerState} (hU : U.IsPhysical)
    {q T : ℝ} (hq₁ : 1 / (4 * U.temp) < q) (hq₂ : q < 1 / (2 * U.temp))
    {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hb : ETBound (localMaxwellian U) q U.bulkVel T F) :
    ∃ B : Vel → ℝ, Measurable B ∧ (∀ v, 0 ≤ B v) ∧
      ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        |boltzmannQ (F t p.1) (F t p.1) p.2| ≤ B p.2 := by
  let z := U.bulkVel • e1
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have ht := et_temp_pos hU
  have hρ := hU.1
  have hA : 0 < A := by unfold A; positivity
  have hq : 0 < q := lt_trans (by positivity) hq₁
  obtain ⟨B, hmB, hpB, hB⟩ :=
    et_collision_cap hq z (show 0 < A + 1 by positivity)
  refine ⟨B, hmB, hpB, ?_⟩
  intro t htime
  refine et_operator_cap (fun f => boltzmannQ f f)
    (F := F) (q := q) (A := A + 1) (z := z) (B := B)
    hF (et_Q_meas hF) hmB hB t ?_
  filter_upwards [hb t htime] with p hv
  rcases p with ⟨x, v⟩
  change 0 ≤ F t x v ∧
    F t x v ≤ localMaxwellian U v + (weightQ q U.bulkVel v)⁻¹ at hv
  have hw : (weightQ q U.bulkVel v)⁻¹ = etG q z v := by
    unfold weightQ etG z
    rw [← Real.exp_neg, neg_mul]
  have hμ : localMaxwellian U v ≤ A * etG q z v := by
    unfold localMaxwellian A etG z
    apply mul_le_mul_of_nonneg_left _ hA.le
    apply Real.exp_le_exp.mpr
    calc
      _ = -(1 / (2 * U.temp)) * ‖v - U.bulkVel • e1‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg hq₂.le) (sq_nonneg _)
  change |F t x v| ≤ (A + 1) * etG q z v
  rw [abs_of_nonneg hv.1, add_mul, one_mul]
  exact hv.2.trans (add_le_add hμ hw.le)

private lemma et_interval_bound {g : ℝ → ℝ} {T B : ℝ}
    (hg : Measurable g)
    (hb : ∀ᵐ s ∂volume.restrict (Icc 0 T), |g s| ≤ B)
    {a b : ℝ} (ha : a ∈ Icc 0 T) (hb' : b ∈ Icc 0 T) :
    |(∫ s in (0 : ℝ)..a, g s) - (∫ s in (0 : ℝ)..b, g s)| ≤
      |a - b| * B := by
  have hi : IntegrableOn g (Icc 0 T) := by
    apply (integrableOn_const (C := B)
      (show volume (Icc (0 : ℝ) T) ≠ ⊤ from measure_Icc_lt_top.ne)).mono'
      hg.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hb
  have hsub {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
      Ioc x y ⊆ Icc (0 : ℝ) T :=
    fun _ hz => ⟨hx.1.trans hz.1.le, hz.2.trans hy.2⟩
  have hii {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) :
      IntervalIntegrable g volume x y :=
    ⟨hi.mono_set (hsub hx hy), hi.mono_set (hsub hy hx)⟩
  have h₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, ha.1.trans ha.2⟩
  have he := intervalIntegral.integral_add_adjacent_intervals
    (hii h₀ hb') (hii hb' ha)
  rw [show (∫ s in (0 : ℝ)..a, g s) - (∫ s in (0 : ℝ)..b, g s) =
      ∫ s in b..a, g s by linarith only [he]]
  have haux {x y : ℝ} (hx : x ∈ Icc 0 T) (hy : y ∈ Icc 0 T) (hxy : x ≤ y) :
      |∫ s in x..y, g s| ≤ (y - x) * B := by
    rw [intervalIntegral.integral_of_le hxy,
      Measure.restrict_congr_set Ioc_ae_eq_Icc, ← Real.norm_eq_abs]
    have hB : IntegrableOn (fun _ : ℝ => B) (Icc x y) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hle : ∀ᵐ s ∂volume.restrict (Icc x y), ‖g s‖ ≤ B := by
      have hsub' : Icc x y ⊆ Icc (0 : ℝ) T :=
        fun _ hz => ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩
      simp only [Real.norm_eq_abs]
      exact hb.filter_mono (ae_mono (Measure.restrict_mono hsub' le_rfl))
    apply (norm_integral_le_of_norm_le hB hle).trans
    rw [setIntegral_const, smul_eq_mul]
    simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux hb' ha h
  · rw [intervalIntegral.integral_symm, abs_neg, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact haux ha hb' h

set_option maxHeartbeats 2000000 in
private lemma et_transport_increment {ε T : ℝ} {F H : ETField}
    (hH : Measurable (fun p : ℝ × ℝ × Vel => H p.1 p.2.1 p.2.2))
    (hsol : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      F t p.1 p.2 = F 0 (p.1 - (t - 0) * p.2 0) p.2 +
        ε⁻¹ * ∫ s in (0 : ℝ)..t, H s (p.1 - (t - s) * p.2 0) p.2)
    {B : Vel → ℝ} (hmB : Measurable B)
    (hB : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |H t p.1 p.2| ≤ B p.2)
    {t t₀ : ℝ} (ht : t ∈ Icc 0 T) (ht₀ : t₀ ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Vel,
      |F t p.1 p.2 - F t₀ (p.1 - (t - t₀) * p.2 0) p.2| ≤
        |ε⁻¹| * (|t - t₀| * B p.2) := by
  let Q := fun (p : ℝ × Vel) (s : ℝ) =>
    H s (p.1 - (t - s) * p.2 0) p.2
  have hQm : Measurable (fun r : ℝ × ℝ × Vel => Q r.2 r.1) := by
    exact hH.comp (by fun_prop : Measurable (fun r : ℝ × ℝ × Vel =>
      (r.1, r.2.1 - (t - r.1) * r.2.2 0, r.2.2)))
  have htraj : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 T),
      |Q p s| ≤ B p.2 := by
    have hall : ∀ᵐ r ∂(volume.restrict (Icc (0 : ℝ) T)).prod
        (volume : Measure (ℝ × Vel)), |Q r.2 r.1| ≤ B r.2.2 := by
      apply et_prod_ae
      · exact measurableSet_le hQm.abs (hmB.comp measurable_snd.snd)
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact et_shift_ae (hB s hs) (t - s)
    exact et_prod_reverse hall
  filter_upwards [hsol t ht, et_shift_ae (hsol t₀ ht₀) (t - t₀),
    htraj] with p hp hp₀ hbound
  have hg : Measurable (Q p) :=
    hQm.comp (measurable_id.prodMk measurable_const)
  have hi := et_interval_bound hg hbound ht ht₀
  have he (s : ℝ) :
      p.1 - (t - t₀) * p.2 0 - (t₀ - s) * p.2 0 =
        p.1 - (t - s) * p.2 0 := by ring
  change F t₀ (p.1 - (t - t₀) * p.2 0) p.2 =
    F 0 (p.1 - (t - t₀) * p.2 0 - (t₀ - 0) * p.2 0) p.2 +
      ε⁻¹ * ∫ s in (0 : ℝ)..t₀,
        H s (p.1 - (t - t₀) * p.2 0 - (t₀ - s) * p.2 0) p.2 at hp₀
  simp only [he] at hp₀
  rw [hp, hp₀, add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left hi (abs_nonneg _)

set_option maxHeartbeats 4000000 in
private lemma et_mild_increment {ε T : ℝ} {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hm : IsMildSolOn ε 0 T F)
    {B : Vel → ℝ} (hmB : Measurable B)
    (hB : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |boltzmannQ (F t p.1) (F t p.1) p.2| ≤ B p.2)
    {t t₀ : ℝ} (ht : t ∈ Icc 0 T) (ht₀ : t₀ ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Vel,
      |F t p.1 p.2 - F t₀ (p.1 - (t - t₀) * p.2 0) p.2| ≤
        |ε⁻¹| * (|t - t₀| * B p.2) := by
  exact et_transport_increment (ε := ε) (T := T) (F := F)
    (H := fun s x v => boltzmannQ (F s x) (F s x) v)
    (et_Q_meas hF) hm.2 hmB hB ht ht₀

set_option maxHeartbeats 1000000 in
private lemma et_local_translation {f : ℝ → ℝ} (hf : Measurable f)
    {M K : ℝ} (hK : 0 < K) (hb : ∀ᵐ x : ℝ, |f x| ≤ M)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Icc (-K) K, |f (x + d n) - f x|)
      atTop (𝓝 0) := by
  let J := Icc (-K - 1) (K + 1)
  let I := Icc (-K) K
  let F := J.indicator f
  have hfi : IntegrableOn f J := by
    have hc : IntegrableOn (fun _ : ℝ => M) J :=
      integrableOn_const measure_Icc_lt_top.ne
    apply hc.mono' hf.aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using (ae_restrict_of_ae (s := J) hb)
  have hF : Integrable F := hfi.integrable_indicator measurableSet_Icc
  have hI : I ⊆ J := by
    intro x hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards with n
    exact ha.trans_le (integral_nonneg fun _ => abs_nonneg _)
  · intro b hb'
    let δ := b / (2 * K + 3)
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨g, hgc, herr, hg, hgi⟩ :=
      hF.exists_hasCompactSupport_integral_sub_le hδ
    let e := fun x => ‖F x - g x‖
    have he : Integrable e := (hF.sub hgi).norm
    have he₀ : 0 ≤ e := fun _ => norm_nonneg _
    have heI : (∫ x in I, e x) ≤ δ :=
      (setIntegral_le_integral he (Eventually.of_forall he₀)).trans herr
    have huc : UniformContinuousOn g J :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
    obtain ⟨r, hr, hgr⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
    have hd' : Tendsto (fun n => |d n|) atTop (𝓝 0) := by
      simpa using hd.abs
    filter_upwards [hd'.eventually (gt_mem_nhds hr),
      hd'.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
    have he' : Integrable (fun x => e (x + d n)) := he.comp_add_right _
    have heI' : (∫ x in I, e (x + d n)) ≤ δ := by
      apply (setIntegral_le_integral he'
        (Eventually.of_forall fun x => he₀ (x + d n))).trans
      rw [integral_add_right_eq_self]
      exact herr
    have hconst : IntegrableOn (fun _ : ℝ => δ) I :=
      integrableOn_const measure_Icc_lt_top.ne
    have hdom : IntegrableOn (fun x => e (x + d n) + δ + e x) I :=
      (he'.integrableOn.add hconst).add he.integrableOn
    have hle : ∀ᵐ x ∂volume.restrict I,
        ‖|f (x + d n) - f x|‖ ≤ e (x + d n) + δ + e x := by
      filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Icc)]
        with x hx
      have hx' : x + d n ∈ J := by
        obtain ⟨hd₁, hd₂⟩ := abs_lt.mp hn'
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hdistance : dist (x + d n) x < r := by
        simpa [Real.dist_eq] using hn
      have hxJ := hI hx
      have hgg : dist (g (x + d n)) (g x) < δ := by
        apply hgr <;> assumption
      rw [Real.dist_eq] at hgg
      unfold e F
      rw [indicator_of_mem hx', indicator_of_mem (hI hx),
        Real.norm_eq_abs, abs_abs, Real.norm_eq_abs, Real.norm_eq_abs]
      obtain ⟨hg₃, hg₄⟩ := abs_lt.mp hgg
      apply abs_le.mpr
      constructor <;> linarith [le_abs_self (f (x + d n) - g (x + d n)),
        neg_le_abs (f (x + d n) - g (x + d n)),
        le_abs_self (f x - g x), neg_le_abs (f x - g x)]
    have hnorm := norm_integral_le_of_norm_le hdom hle
    rw [Real.norm_eq_abs] at hnorm
    apply lt_of_le_of_lt ((le_abs_self _).trans hnorm)
    have hsum : IntegrableOn (fun x => e (x + d n) + δ) I :=
      he'.integrableOn.add hconst
    rw [integral_add hsum he.integrableOn,
      integral_add he'.integrableOn hconst]
    have hmass : (∫ _x in I, δ) = 2 * K * δ := by
      unfold I
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ K - -K)]
      ring
    rw [hmass]
    have hδb : δ * (2 * K + 3) = b := by
      unfold δ
      exact div_mul_cancel₀ _ (by positivity)
    linarith

set_option maxHeartbeats 1000000 in
private lemma et_velocity_continuity {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    {K M m : ℝ} (hK : 0 < K) (hm : 0 < m) (hM : 0 ≤ M)
    (hf : Measurable f) (hbf : ∀ᵐ x : ℝ, 0 ≤ f x ∧ f x ≤ M)
    {d r : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hr : Tendsto r atTop (𝓝 0))
    (hb : ∀ n, ∀ᵐ x : ℝ,
      (0 ≤ g n x ∧ g n x ≤ M) ∧ |g n x - f (x + d n)| ≤ r n) :
    Tendsto (fun n => ∫ x in Icc (-K) K, (g n x - f x) ^ 2 / m)
      atTop (𝓝 0) := by
  let I := Icc (-K) K
  have hf' : ∀ᵐ x : ℝ, |f x| ≤ M := by
    filter_upwards [hbf] with x hx
    rw [abs_of_nonneg hx.1]
    exact hx.2
  have htr := et_local_translation hf hK hf' hd
  have hlim : Tendsto (fun n =>
      (2 * K * r n + ∫ x in I, |f (x + d n) - f x|) * (M / m))
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_add, zero_mul] using
      ((hr.const_mul (2 * K)).add htr).mul_const (M / m)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_const_nhds (x := (0 : ℝ))) hlim
  · intro n
    exact integral_nonneg fun x => div_nonneg (sq_nonneg _) hm.le
  · intro n
    have hshift : ∀ᵐ x : ℝ, |f (x + d n)| ≤ M :=
      et_pres_ae (measurePreserving_add_right volume (d n)) hf'
    have hi : IntegrableOn (fun x => |f (x + d n) - f x|) I := by
      have hc : IntegrableOn (fun _ : ℝ => M + M) I :=
        integrableOn_const measure_Icc_lt_top.ne
      apply hc.mono'
      · exact ((hf.comp (measurable_id.add measurable_const)).sub hf).abs.aestronglyMeasurable
      · filter_upwards [ae_restrict_of_ae hshift, ae_restrict_of_ae hf'] with x hx hy
        rw [Real.norm_eq_abs, abs_abs]
        exact (abs_sub _ _).trans (add_le_add hx hy)
    have hc : IntegrableOn (fun _ : ℝ => r n) I :=
      integrableOn_const measure_Icc_lt_top.ne
    have hi' : IntegrableOn
        (fun x => (r n + |f (x + d n) - f x|) * (M / m)) I :=
      (hc.add hi).mul_const _
    have hle : ∀ᵐ x ∂volume.restrict I,
        ‖(g n x - f x) ^ 2 / m‖ ≤
          (r n + |f (x + d n) - f x|) * (M / m) := by
      filter_upwards [ae_restrict_of_ae (hb n), ae_restrict_of_ae hbf] with x hx hy
      have h₁ : |g n x - f x| ≤ M := by
        apply abs_le.mpr
        constructor <;> linarith [hx.1.1, hx.1.2, hy.1, hy.2]
      have h₂ : |g n x - f x| ≤ r n + |f (x + d n) - f x| := by
        calc
          _ = |(g n x - f (x + d n)) + (f (x + d n) - f x)| := by ring_nf
          _ ≤ _ := (abs_add_le _ _).trans (add_le_add hx.2 le_rfl)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) hm.le),
        ← mul_div_assoc, ← sq_abs, sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul h₂ h₁ (abs_nonneg _) ((abs_nonneg _).trans h₂)) hm.le
    have hnorm := norm_integral_le_of_norm_le hi' hle
    rw [Real.norm_eq_abs] at hnorm
    apply ((le_abs_self _).trans hnorm).trans
    rw [integral_mul_const, integral_add hc hi]
    have he : (∫ _x in I, r n) = 2 * K * r n := by
      unfold I
      rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
        ENNReal.toReal_ofReal (by linarith : 0 ≤ K - -K)]
      ring
    rw [he]

set_option maxHeartbeats 2000000 in
private lemma et_mild_local_continuity {U : EulerState} (hU : U.IsPhysical)
    {q ε T : ℝ} (hq₁ : 1 / (4 * U.temp) < q) (hq₂ : q < 1 / (2 * U.temp))
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hT : 0 < T)
    {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hm : IsMildSolOn ε 0 T F)
    (hb : ETBound (localMaxwellian U) q U.bulkVel T F) :
    ∀ K > 0, ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => ∫ x in Icc (-K) K,
        normHsq (localMaxwellian U) (fun v => F t x v - F t₀ x v))
        (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  classical
  intro K hK t₀ ht₀
  obtain ⟨D, S, hP⟩ := et_profile hU hq₁ hq₂
  obtain ⟨B, hmB, hpB, hB⟩ := et_mild_Q_bound hU hq₁ hq₂ hF hb
  let μ := localMaxwellian U
  let M := fun v => S v * Real.sqrt (μ v)
  let ν := volume.restrict (Icc (-K) K)
  let G := fun (t : ℝ) (x : ℝ) (v : Vel) =>
    (F t x v - F t₀ x v) ^ 2 / μ v
  have hpos (v : Vel) : 0 < μ v := hP.pos v
  have hM (v : Vel) : 0 ≤ M v :=
    mul_nonneg (hP.nonneg v) (Real.sqrt_nonneg _)
  have hcap (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, 0 ≤ F t p.1 p.2 ∧ F t p.1 p.2 ≤ M p.2 := by
    filter_upwards [hb t ht] with p hp
    exact ⟨hp.1, hp.2.trans (hP.envelope _)⟩
  have hmeas (t : ℝ) : Measurable (Function.uncurry (G t)) := by
    have h₁ : Measurable (fun p : ℝ × Vel => F t p.1 p.2) :=
      hF.comp (measurable_const.prodMk measurable_id)
    have h₂ : Measurable (fun p : ℝ × Vel => F t₀ p.1 p.2) :=
      hF.comp (measurable_const.prodMk measurable_id)
    exact ((h₁.sub h₂).pow_const 2).div (hP.meas.comp measurable_snd)
  have hdom (t : ℝ) (ht : t ∈ Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, ‖G t p.1 p.2‖ ≤ S p.2 ^ 2 := by
    filter_upwards [hcap t ht, hcap t₀ ht₀] with p hp hp₀
    have hh : |F t p.1 p.2 - F t₀ p.1 p.2| ≤ M p.2 := by
      exact abs_le.mpr ⟨by linarith [hp.1, hp₀.2], by linarith [hp.2, hp₀.1]⟩
    have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
    unfold M at hs
    rw [sq_abs, mul_pow, Real.sq_sqrt (hpos _).le] at hs
    unfold G
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (hpos _).le)]
    exact (div_le_iff₀ (hpos _)).mpr hs
  have hint (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (Function.uncurry (G t)) (ν.prod volume) := by
    have hi : Integrable (fun p : ℝ × Vel => S p.2 ^ 2) (ν.prod volume) := by
      simpa only [one_mul] using
        (integrable_const (μ := ν) (1 : ℝ)).mul_prod hP.sqint
    apply hi.mono' (hmeas t).aestronglyMeasurable
    obtain ⟨P, hmP, hp, hiP⟩ := et_ae_refine (hdom t ht)
    have hr : ∀ᵐ p ∂ν.prod (volume : Measure Vel), P p := by
      apply et_prod_ae hmP
      exact ae_restrict_of_ae (ae_ae_of_ae_prod hp)
    filter_upwards [hr] with p hpp
    exact hiP p hpp
  have heq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (∫ x in Icc (-K) K,
        normHsq μ (fun v => F t x v - F t₀ x v)) =
        ∫ v : Vel, ∫ x, G t x v ∂ν := by
    exact integral_integral_swap (hint t ht)
  rw [tendsto_iff_seq_tendsto]
  intro u hu
  have hu' : Tendsto u atTop (𝓝 t₀) :=
    hu.mono_right nhdsWithin_le_nhds
  have hev : ∀ᶠ n in atTop, u n ∈ Icc 0 T :=
    hu.eventually self_mem_nhdsWithin
  let w := fun n => if u n ∈ Icc 0 T then u n else t₀
  have hw (n : ℕ) : w n ∈ Icc 0 T := by
    unfold w
    split <;> assumption
  have hevent : u =ᶠ[atTop] w := by
    filter_upwards [hev] with n hn
    simp only [w, if_pos hn]
  have hwlim : Tendsto w atTop (𝓝 t₀) := hu'.congr' hevent
  let J := fun (n : ℕ) (v : Vel) => ∫ x, G (w n) x v ∂ν
  have hmJ (n : ℕ) : AEStronglyMeasurable (J n) volume := by
    have hswap : Measurable (fun p : Vel × ℝ => G (w n) p.2 p.1) :=
      (hmeas (w n)).comp measurable_swap
    exact hswap.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  have hdJ (n : ℕ) : ∀ᵐ v : Vel, ‖J n v‖ ≤ 2 * K * S v ^ 2 := by
    filter_upwards [et_prod_reverse (hdom (w n) (hw n))] with v hv
    have hc : Integrable (fun _ : ℝ => S v ^ 2) ν := integrable_const _
    have hi : ∀ᵐ x ∂ν, ‖G (w n) x v‖ ≤ S v ^ 2 :=
      ae_restrict_of_ae hv
    apply (norm_integral_le_of_norm_le hc hi).trans
    unfold ν
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ K - -K)]
    exact le_of_eq (by ring)
  have hlimJ : ∀ᵐ v : Vel, Tendsto (fun n => J n v) atTop (𝓝 0) := by
    have hall : ∀ᵐ v : Vel, ∀ n : ℕ, ∀ᵐ x : ℝ,
        (0 ≤ F (w n) x v ∧ F (w n) x v ≤ M v) ∧
        |F (w n) x v - F t₀ (x - (w n - t₀) * v 0) v| ≤
          |ε⁻¹| * (|w n - t₀| * B v) := by
      rw [ae_all_iff]
      intro n
      have hp := (hcap (w n) (hw n)).and
        (et_mild_increment hF hm hmB hB (hw n) ht₀)
      exact et_prod_reverse hp
    filter_upwards [hall, et_prod_reverse (hcap t₀ ht₀)] with v hv hv₀
    have hf : Measurable (fun x => F t₀ x v) :=
      hF.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
    have hd : Tendsto (fun n => -((w n - t₀) * v 0)) atTop (𝓝 0) := by
      simpa using ((hwlim.sub_const t₀).mul_const (v 0)).neg
    have hr : Tendsto (fun n => |ε⁻¹| * (|w n - t₀| * B v)) atTop (𝓝 0) := by
      simpa using (((hwlim.sub_const t₀).abs.mul_const (B v)).const_mul |ε⁻¹|)
    exact et_velocity_continuity (g := fun n x => F (w n) x v)
      hK (hpos v) (hM v) hf hv₀ hd hr
      (by simpa only [sub_eq_add_neg] using hv)
  have hdct : Tendsto (fun n => ∫ v, J n v) atTop
      (𝓝 (∫ _v : Vel, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence
      (fun v => 2 * K * S v ^ 2) hmJ (hP.sqint.const_mul (2 * K)) hdJ hlimJ
  have hresult : Tendsto (fun n => ∫ v, J n v) atTop (𝓝 0) := by
    simpa using hdct
  apply hresult.congr'
  filter_upwards [hevent] with n hn
  change (∫ v, J n v) = ∫ x in Icc (-K) K,
    normHsq μ (fun v => F (u n) x v - F t₀ x v)
  rw [hn]
  exact (heq (w n) (hw n)).symm

private lemma et_rel_pair {μ : Vel → ℝ} {q u D : ℝ} {S : Vel → ℝ}
    (hP : ETProfile μ q u D S) (v : Vel) {a b d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha' : a ≤ μ v + (weightQ q u v)⁻¹)
    (hb' : b ≤ μ v + (weightQ q u v)⁻¹)
    (hd : 0 ≤ d) (hab : |a - b| ≤ d ^ 2) :
    ETPair d (D * (5 * S v))
      (relEntIntegrand (μ v) a) (relEntIntegrand (μ v) b) := by
  have hm := hP.pos v
  have hD := hP.cap
  have hs := hP.nonneg v
  have hS := hP.upper v
  have henv := hP.envelope v
  have hw : 0 ≤ (weightQ q u v)⁻¹ := by unfold weightQ; positivity
  have hmS : μ v ≤ S v * Real.sqrt (μ v) := by linarith
  have hsm : Real.sqrt (μ v) ≤ S v := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.2 hm)).mp
    rw [← sq, Real.sq_sqrt hm.le]
    exact hmS
  have hcap : S v * Real.sqrt (μ v) ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul hS (hsm.trans hS) (Real.sqrt_nonneg _) (by linarith)
  have hsingle (c : ℝ) (hc : 0 ≤ c) (hc' : c ≤ S v * Real.sqrt (μ v)) :
      |relEntIntegrand (μ v) c| ≤ D * (5 * S v) := by
    have hdist : |c - μ v| ≤ D ^ 2 := by
      apply abs_le.mpr
      constructor <;> linarith
    have h := et_rel_half hm hc hm.le hmS hc' hmS
      (show 0 ≤ D by linarith) hdist
    have he : relEntIntegrand (μ v) (μ v) = 0 := by
      simp [relEntIntegrand, hm.ne']
    simpa only [he, sub_zero] using h
  refine ⟨hsingle a ha (ha'.trans henv), hsingle b hb (hb'.trans henv), ?_⟩
  apply (et_rel_half hm ha hb hmS (ha'.trans henv) (hb'.trans henv) hd hab).trans
  apply mul_le_mul_of_nonneg_left _ hd
  exact le_mul_of_one_le_left (by positivity) hD

private noncomputable def etMajorant (D : ℝ) (S : Vel → ℝ) (v : Vel) : ℝ :=
  (1 + |v 0|) * (D * (5 * S v))

private lemma et_majorant_int {μ : Vel → ℝ} {q u D : ℝ} {S : Vel → ℝ}
    (hP : ETProfile μ q u D S) : Integrable (etMajorant D S) := by
  apply (hP.fluxint.const_mul (D * 5)).congr
  filter_upwards with v
  change D * 5 * ((1 + |v 0|) * S v) = etMajorant D S v
  unfold etMajorant
  ring

private lemma et_velocity_pair {μ : Vel → ℝ} {q u D : ℝ} {S : Vel → ℝ}
    (hP : ETProfile μ q u D S) {f g : Vel → ℝ}
    (hf : Measurable f) (hg : Measurable g) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ᵐ v : Vel,
      (0 ≤ f v ∧ f v ≤ μ v + (weightQ q u v)⁻¹) ∧
      (0 ≤ g v ∧ g v ≤ μ v + (weightQ q u v)⁻¹) ∧
      |f v - g v| ≤ d ^ 2) :
    ETPair d (∫ v, etMajorant D S v) (relEntDensity μ f) (relEntDensity μ g) ∧
    ETPair d (∫ v, etMajorant D S v) (relEntFlux μ f) (relEntFlux μ g) := by
  have h₀ : ∀ᵐ v : Vel, ETPair d (D * (5 * S v))
      (relEntIntegrand (μ v) (f v)) (relEntIntegrand (μ v) (g v)) := by
    filter_upwards [h] with v hv
    exact et_rel_pair hP v hv.1.1 hv.2.1.1 hv.1.2 hv.2.1.2 hd hv.2.2
  have hm := hP.meas
  have hD : 0 ≤ D := le_trans zero_le_one hP.cap
  constructor
  · unfold relEntDensity
    apply et_pair_integral (et_majorant_int hP)
    · unfold relEntIntegrand
      fun_prop
    · unfold relEntIntegrand
      fun_prop
    · filter_upwards [h₀] with v hv
      have hs := hP.nonneg v
      apply hv.enlarge hd
      unfold etMajorant
      exact le_mul_of_one_le_left (by positivity) (by simp)
  · unfold relEntFlux
    apply et_pair_integral (et_majorant_int hP)
    · unfold relEntIntegrand
      fun_prop
    · unfold relEntIntegrand
      fun_prop
    · filter_upwards [h₀] with v hv
      have hs := hP.nonneg v
      apply (hv.mul (v 0)).enlarge hd
      unfold etMajorant
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

private lemma et_moment_bounds {μ : Vel → ℝ} {q u D : ℝ} {S : Vel → ℝ}
    (hP : ETProfile μ q u D S) {F G : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    {T R d : ℝ} (hd : 0 ≤ d)
    (hbF : ETBound μ q u T F) (hbG : ETBound μ q u T G)
    (hclose : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |p.1| ≤ R → |F t p.1 p.2 - G t p.1 p.2| ≤ d ^ 2) :
    ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      ETPair d (1 + ∫ v, etMajorant D S v) (etE μ F t x) (etE μ G t x) ∧
      ETPair d (1 + ∫ v, etMajorant D S v) (etJ μ F t x) (etJ μ G t x) := by
  intro t ht
  rw [ae_restrict_iff' measurableSet_Icc]
  filter_upwards [ae_ae_of_ae_prod (hbF t ht), ae_ae_of_ae_prod (hbG t ht),
    ae_ae_of_ae_prod (hclose t ht)] with x hx hy hz
  intro hxr
  have h := et_velocity_pair hP (et_slices hF t x) (et_slices hG t x) hd
    (by
      filter_upwards [hx, hy, hz] with v hv hw hc
      exact ⟨hv, hw, hc (abs_le.mpr hxr)⟩)
  exact ⟨h.1.enlarge hd (by linarith), h.2.enlarge hd (by linarith)⟩

private lemma et_initial {μ : Vel → ℝ} {F G : ETField} {R : ℝ}
    (h : ∀ᵐ p : ℝ × Vel, |p.1| ≤ R → F 0 p.1 p.2 = G 0 p.1 p.2)
    {ψ : ℝ → ℝ → ℝ} (hs : ∀ t x, R < |x| → ψ t x = 0) :
    (∫ x : ℝ, ψ 0 x * etE μ F 0 x) = ∫ x : ℝ, ψ 0 x * etE μ G 0 x := by
  apply integral_congr_ae
  filter_upwards [ae_ae_of_ae_prod h] with x hx
  by_cases hr : |x| ≤ R
  · congr 1
    unfold etE relEntDensity
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    rw [hv hr]
  · rw [hs 0 x (lt_of_not_ge hr), zero_mul, zero_mul]

private lemma et_integral_meas {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {ν : Measure β} [SFinite ν]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂ν) := by
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private lemma et_meas_moments {μ : Vel → ℝ} (hm : Measurable μ)
    {F : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (Function.uncurry (etE μ F)) ∧
      Measurable (Function.uncurry (etJ μ F)) := by
  have hf : Measurable (fun p : (ℝ × ℝ) × Vel => F p.1.1 p.1.2 p.2) :=
    hF.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hh : Measurable (fun p : (ℝ × ℝ) × Vel =>
      relEntIntegrand (μ p.2) (F p.1.1 p.1.2 p.2)) := by
    unfold relEntIntegrand
    exact ((hf.mul (hf.div (hm.comp measurable_snd)).log).sub hf).add
      (hm.comp measurable_snd)
  constructor
  · exact et_integral_meas (ν := volume)
      (f := fun p : ℝ × ℝ => fun v => relEntIntegrand (μ v) (F p.1 p.2 v)) hh
  · have hv : Measurable (fun p : (ℝ × ℝ) × Vel => p.2 0) := by fun_prop
    exact et_integral_meas (ν := volume)
      (f := fun p : ℝ × ℝ => fun v => v 0 * relEntIntegrand (μ v) (F p.1 p.2 v))
      (hv.mul hh)

private lemma et_partial_meas {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Measurable (fun p : ℝ × ℝ => deriv (fun s => ψ s p.2) p.1) ∧
    Measurable (fun p : ℝ × ℝ => deriv (fun y => ψ p.1 y) p.2) := by
  have hc (v : ℝ × ℝ) :
      Continuous (fun p => fderiv ℝ (Function.uncurry ψ) p v) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  constructor
  · have he : (fun p : ℝ × ℝ => deriv (fun s => ψ s p.2) p.1) =
        fun p => fderiv ℝ (Function.uncurry ψ) p (1, 0) := by
      funext p
      have hp : HasDerivAt (fun s : ℝ => (s, p.2)) (1, 0) p.1 :=
        (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
      exact (((hψ.differentiable one_ne_zero) p).hasFDerivAt.comp_hasDerivAt p.1 hp).deriv
    rw [he]
    exact (hc _).measurable
  · have he : (fun p : ℝ × ℝ => deriv (fun y => ψ p.1 y) p.2) =
        fun p => fderiv ℝ (Function.uncurry ψ) p (0, 1) := by
      funext p
      have hp : HasDerivAt (fun y : ℝ => (p.1, y)) (0, 1) p.2 :=
        (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
      exact (((hψ.differentiable one_ne_zero) p).hasFDerivAt.comp_hasDerivAt p.2 hp).deriv
    rw [he]
    exact (hc _).measurable

private lemma et_bulk_meas {μ : Vel → ℝ} (hm : Measurable μ)
    {F : ETField} (hF : Measurable
      (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ)) :
    Measurable (Function.uncurry (etBulk μ F ψ)) := by
  obtain ⟨he, hj⟩ := et_meas_moments hm hF
  obtain ⟨ht, hx⟩ := et_partial_meas hψ
  exact (ht.mul he).add (hx.mul hj)

private lemma et_const_Icc {a b c : ℝ} (hab : a ≤ b) :
    (∫ _x in Icc a b, c) = (b - a) * c := by
  rw [setIntegral_const, smul_eq_mul]
  simp [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private lemma et_increasing_cost {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hm : Monotone f) (h₀ : ∀ x, 0 ≤ f x) (h₁ : ∀ x, f x ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    (∫ x in Icc (-R) R, |deriv f x|) ≤ 1 := by
  have hc := hf.continuous_deriv le_rfl
  have he : (fun x => |deriv f x|) = deriv f := by
    funext x
    exact abs_of_nonneg hm.deriv_nonneg
  rw [he, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (show -R ≤ R by linarith)]
  have hder : ∀ x ∈ uIcc (-R) R, HasDerivAt f (deriv f x) x :=
    fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)]
  linarith [h₀ (-R), h₁ R]

private lemma et_cutoffs {R : ℝ} (hR : 1 ≤ 2 * R) :
    ∃ u : ℕ → ℝ → ℝ,
      (∀ n, ContDiff ℝ 1 (u n) ∧
        (∀ x, 0 ≤ u n x ∧ u n x ≤ 1) ∧
        (∀ x, R < |x| → u n x = 0) ∧
        (∫ x in Icc (-R) R, |deriv (u n) x|) ≤ 2) ∧
      ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        Tendsto (fun n => u n x) atTop (𝓝 1) := by
  let l : ℕ → ℝ → ℝ := fun n x =>
    Real.smoothTransition (((n : ℝ) + 1) * (x + R))
  let r : ℕ → ℝ → ℝ := fun n x =>
    Real.smoothTransition (((n : ℝ) + 1) * (x - R) + 1)
  have hp : 0 < R := by linarith
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hl (n : ℕ) : ContDiff ℝ 1 (l n) := by
    unfold l
    exact hs.comp (by fun_prop)
  have hr (n : ℕ) : ContDiff ℝ 1 (r n) := by
    unfold r
    exact hs.comp (by fun_prop)
  have hml (n : ℕ) : Monotone (l n) := by
    intro x y hxy
    apply Real.smoothTransition.monotone
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmr (n : ℕ) : Monotone (r n) := by
    intro x y hxy
    apply Real.smoothTransition.monotone
    exact add_le_add_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
  have hl₀ (n : ℕ) (x : ℝ) : 0 ≤ l n x := Real.smoothTransition.nonneg _
  have hl₁ (n : ℕ) (x : ℝ) : l n x ≤ 1 := Real.smoothTransition.le_one _
  have hr₀ (n : ℕ) (x : ℝ) : 0 ≤ r n x := Real.smoothTransition.nonneg _
  have hr₁ (n : ℕ) (x : ℝ) : r n x ≤ 1 := Real.smoothTransition.le_one _
  refine ⟨fun n x => l n x - r n x, ?_, ?_⟩
  · intro n
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hsep : 1 ≤ ((n : ℝ) + 1) * (2 * R) := by
      nlinarith
    refine ⟨(hl n).sub (hr n), ?_, ?_, ?_⟩
    · intro x
      constructor
      · apply sub_nonneg.mpr
        apply Real.smoothTransition.monotone
        nlinarith
      · linarith [hl₁ n x, hr₀ n x]
    · intro x hx
      change l n x - r n x = 0
      rcases lt_abs.mp hx with hx | hx
      · have h₁ : 1 ≤ ((n : ℝ) + 1) * (x + R) := by
          nlinarith
        have h₂ : 1 ≤ ((n : ℝ) + 1) * (x - R) + 1 := by
          nlinarith
        unfold l r
        rw [Real.smoothTransition.one_of_one_le h₁,
          Real.smoothTransition.one_of_one_le h₂, sub_self]
      · have h₁ : ((n : ℝ) + 1) * (x + R) ≤ 0 := by
          nlinarith
        have h₂ : ((n : ℝ) + 1) * (x - R) + 1 ≤ 0 := by
          nlinarith
        unfold l r
        rw [Real.smoothTransition.zero_of_nonpos h₁,
          Real.smoothTransition.zero_of_nonpos h₂, sub_self]
    · have h₁ := et_increasing_cost (hl n) (hml n) (hl₀ n) (hl₁ n) hp
      have h₂ := et_increasing_cost (hr n) (hmr n) (hr₀ n) (hr₁ n) hp
      have hli : IntegrableOn (fun x => |deriv (l n) x|) (Icc (-R) R) volume :=
        ((hl n).continuous_deriv le_rfl).abs.integrableOn_Icc
      have hri : IntegrableOn (fun x => |deriv (r n) x|) (Icc (-R) R) volume :=
        ((hr n).continuous_deriv le_rfl).abs.integrableOn_Icc
      have hui : IntegrableOn
          (fun x => |deriv (fun y => l n y - r n y) x|) (Icc (-R) R) volume :=
        (((hl n).sub (hr n)).continuous_deriv le_rfl).abs.integrableOn_Icc
      calc
        _ ≤ ∫ x in Icc (-R) R, (|deriv (l n) x| + |deriv (r n) x|) := by
          apply integral_mono hui (hli.add hri)
          intro x
          change |deriv (fun y => l n y - r n y) x| ≤ _
          rw [deriv_fun_sub ((hl n).differentiable one_ne_zero x)
            ((hr n).differentiable one_ne_zero x)]
          exact abs_sub _ _
        _ ≤ 2 := by rw [integral_add hli hri]; linarith
  · rw [ae_restrict_iff' measurableSet_Icc]
    have hne (a : ℝ) : ∀ᵐ x : ℝ, x ≠ a := by
      rw [ae_iff]
      simp
    filter_upwards [hne (-R), hne R] with x hxl hxr
    intro hx
    have h₁ : 0 < x + R := by
      have := lt_of_le_of_ne hx.1 (Ne.symm hxl)
      linarith
    have h₂ : 0 < R - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hxr)
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, l n x - r n x = 1 := by
      filter_upwards [hnat.eventually (eventually_ge_atTop (1 / (x + R))),
        hnat.eventually (eventually_ge_atTop (1 / (R - x)))] with n hn hm
      have ha := (div_le_iff₀ h₁).mp hn
      have hb := (div_le_iff₀ h₂).mp hm
      have hc : 1 ≤ ((n : ℝ) + 1) * (x + R) := by nlinarith
      have hd : ((n : ℝ) + 1) * (x - R) + 1 ≤ 0 := by nlinarith
      unfold l r
      rw [Real.smoothTransition.one_of_one_le hc,
        Real.smoothTransition.zero_of_nonpos hd, sub_zero]
    apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
    filter_upwards [hev] with n hn
    exact hn.symm

private noncomputable def etTest (χ : ℝ → ℝ → ℝ) (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  χ t x * u x

private lemma et_test_smooth {χ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ)) (hu : ContDiff ℝ 1 u) :
    ContDiff ℝ 1 (Function.uncurry (etTest χ u)) :=
  hχ.mul (hu.comp contDiff_snd)

private lemma et_test_deriv {χ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ)) (hu : ContDiff ℝ 1 u)
    (t x : ℝ) :
    deriv (fun s => etTest χ u s x) t =
        deriv (fun s => χ s x) t * u x ∧
    deriv (fun y => etTest χ u t y) x =
        deriv (fun y => χ t y) x * u x + χ t x * deriv u x := by
  have ht : ContDiff ℝ 1 (fun s => χ s x) :=
    hχ.comp (contDiff_id.prodMk contDiff_const)
  have hx : ContDiff ℝ 1 (fun y => χ t y) :=
    hχ.comp (contDiff_const.prodMk contDiff_id)
  exact ⟨(((ht.differentiable one_ne_zero) t).hasDerivAt.mul_const (u x)).deriv,
    (((hx.differentiable one_ne_zero) x).hasDerivAt.mul
      ((hu.differentiable one_ne_zero) x).hasDerivAt).deriv⟩

private lemma et_test_grad {χ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ)) (hu : ContDiff ℝ 1 u)
    {t x X Y : ℝ} (hx : 0 ≤ u x ∧ u x ≤ 1)
    (h : |χ t x| ≤ X ∧
      |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Y) :
    |deriv (fun s => etTest χ u s x) t| +
      |deriv (fun y => etTest χ u t y) x| ≤ Y + X * |deriv u x| := by
  obtain ⟨ht, hy⟩ := et_test_deriv hχ hu t x
  rw [ht, hy]
  calc
    _ ≤ |deriv (fun s => χ s x) t * u x| +
        (|deriv (fun y => χ t y) x * u x| + |χ t x * deriv u x|) :=
      add_le_add le_rfl (abs_add_le _ _)
    _ ≤ Y + X * |deriv u x| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hx.1]
      have h₁ := mul_le_mul_of_nonneg_left hx.2
        (abs_nonneg (deriv (fun s => χ s x) t))
      have h₂ := mul_le_mul_of_nonneg_left hx.2
        (abs_nonneg (deriv (fun y => χ t y) x))
      have h₃ := mul_le_mul_of_nonneg_right h.1 (abs_nonneg (deriv u x))
      linarith [h.2]

private lemma et_bulk_support {μ : Vel → ℝ} {F : ETField}
    {ψ : ℝ → ℝ → ℝ} {R : ℝ}
    (hs : ∀ t x, R < |x| → ψ t x = 0) (t x : ℝ) (hx : R < |x|) :
    etBulk μ F ψ t x = 0 := by
  have ht : (fun s => ψ s x) = fun _ => (0 : ℝ) := funext fun s => hs s x hx
  have hy : (fun y => ψ t y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds hx)] with y hy
    exact hs t y hy
  unfold etBulk
  rw [ht, hy.deriv_eq]
  simp

private lemma et_endpoint_pair {μ : Vel → ℝ} {F G : ETField}
    {ψ : ℝ → ℝ → ℝ} {R t X C d : ℝ}
    (hR : 0 < R) (hd : 0 ≤ d) (hC : 0 ≤ C)
    (hmF : Measurable (Function.uncurry (etE μ F)))
    (hmG : Measurable (Function.uncurry (etE μ G)))
    (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hs : ∀ t x, R < |x| → ψ t x = 0)
    (hX : ∀ x, |ψ t x| ≤ X)
    (h : ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      ETPair d C (etE μ F t x) (etE μ G t x)) :
    ETPair d (2 * R * (X * C))
      (∫ x : ℝ, ψ t x * etE μ F t x)
      (∫ x : ℝ, ψ t x * etE μ G t x) := by
  have hs' (H : ETField) :
      (∫ x : ℝ, ψ t x * etE μ H t x) =
        ∫ x in Icc (-R) R, ψ t x * etE μ H t x := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [hs t x (lt_of_not_ge (fun h => hx (abs_le.mp h))), zero_mul]
  rw [hs' F, hs' G]
  have hmψ : Measurable (ψ t) :=
    hψ.continuous.measurable.comp (measurable_const.prodMk measurable_id)
  have hmf : Measurable (etE μ F t) :=
    hmF.comp (measurable_const.prodMk measurable_id)
  have hmg : Measurable (etE μ G t) :=
    hmG.comp (measurable_const.prodMk measurable_id)
  have he : 2 * R * (X * C) = ∫ _x in Icc (-R) R, X * C := by
    rw [et_const_Icc (by linarith : -R ≤ R)]
    ring
  rw [he]
  have hi : IntegrableOn (fun _ : ℝ => X * C) (Icc (-R) R) :=
    integrableOn_const measure_Icc_lt_top.ne
  apply et_pair_integral hi (hmψ.mul hmf) (hmψ.mul hmg)
  filter_upwards [h] with x hx
  exact (hx.mul (ψ t x)).enlarge hd (mul_le_mul_of_nonneg_right (hX x) hC)

private lemma et_bulk_pair {μ : Vel → ℝ} {F G : ETField}
    {ψ : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {T R X Y C d : ℝ}
    (hT : 0 < T) (hR : 0 < R) (hd : 0 ≤ d) (hC : 0 ≤ C) (hX : 0 ≤ X)
    (hmF : Measurable (Function.uncurry (etBulk μ F ψ)))
    (hmG : Measurable (Function.uncurry (etBulk μ G ψ)))
    (hu : ContDiff ℝ 1 u)
    (hcost : (∫ x in Icc (-R) R, |deriv u x|) ≤ 2)
    (hs : ∀ t x, R < |x| → ψ t x = 0)
    (hgrad : ∀ t ∈ Icc 0 T, ∀ x,
      |deriv (fun s => ψ s x) t| + |deriv (fun y => ψ t y) x| ≤
        Y + X * |deriv u x|)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      ETPair d C (etE μ F t x) (etE μ G t x) ∧
      ETPair d C (etJ μ F t x) (etJ μ G t x)) :
    ETPair d (T * ((2 * R * Y + X * 2) * C))
      (∫ t in Icc 0 T, ∫ x : ℝ, etBulk μ F ψ t x)
      (∫ t in Icc 0 T, ∫ x : ℝ, etBulk μ G ψ t x) := by
  have hpoint (t : ℝ) (ht : t ∈ Icc 0 T) :
      ETPair d ((2 * R * Y + X * 2) * C)
        (∫ x : ℝ, etBulk μ F ψ t x)
        (∫ x : ℝ, etBulk μ G ψ t x) := by
    have hs' (H : ETField) :
        (∫ x : ℝ, etBulk μ H ψ t x) =
          ∫ x in Icc (-R) R, etBulk μ H ψ t x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      exact et_bulk_support hs t x (lt_of_not_ge (fun h => hx (abs_le.mp h)))
    rw [hs' F, hs' G]
    have hmf : Measurable (etBulk μ F ψ t) :=
      hmF.comp (measurable_const.prodMk measurable_id)
    have hmg : Measurable (etBulk μ G ψ t) :=
      hmG.comp (measurable_const.prodMk measurable_id)
    have hi : IntegrableOn (fun x => |deriv u x|) (Icc (-R) R) :=
      (hu.continuous_deriv le_rfl).abs.integrableOn_Icc
    have hy : IntegrableOn (fun _ : ℝ => Y) (Icc (-R) R) :=
      integrableOn_const measure_Icc_lt_top.ne
    have hb : IntegrableOn (fun x => (Y + X * |deriv u x|) * C) (Icc (-R) R) :=
      (hy.add (hi.const_mul X)).mul_const C
    have hpair : ∀ᵐ x ∂volume.restrict (Icc (-R) R),
        ETPair d ((Y + X * |deriv u x|) * C)
          (etBulk μ F ψ t x) (etBulk μ G ψ t x) := by
      filter_upwards [h t ht] with x hx
      have hp := (hx.1.mul (deriv (fun s => ψ s x) t)).add
        (hx.2.mul (deriv (fun y => ψ t y) x))
      apply hp.enlarge hd
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (hgrad t ht x) hC
    apply (et_pair_integral hb hmf hmg hpair).enlarge hd
    rw [integral_mul_const, integral_add hy (hi.const_mul X),
      integral_const_mul, et_const_Icc (show -R ≤ R by linarith)]
    apply mul_le_mul_of_nonneg_right _ hC
    nlinarith [mul_le_mul_of_nonneg_left hcost hX]
  have hmf : Measurable (fun t => ∫ x : ℝ, etBulk μ F ψ t x) :=
    et_integral_meas hmF
  have hmg : Measurable (fun t => ∫ x : ℝ, etBulk μ G ψ t x) :=
    et_integral_meas hmG
  have he : T * ((2 * R * Y + X * 2) * C) =
      ∫ _t in Icc 0 T, (2 * R * Y + X * 2) * C := by
    rw [et_const_Icc hT.le, sub_zero]
  rw [he]
  have hi : IntegrableOn (fun _ : ℝ => (2 * R * Y + X * 2) * C) (Icc 0 T) :=
    integrableOn_const measure_Icc_lt_top.ne
  apply et_pair_integral hi hmf hmg
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hpoint t ht

private lemma et_limit_cutoff {F : ETField} {ε T R X : ℝ}
    {χ : ℝ → ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ))
    (hX : 0 ≤ X) (hbound : ∀ t ∈ Icc 0 T, ∀ x, |χ t x| ≤ X)
    (hu : ∀ n, ContDiff ℝ 1 (u n) ∧
      (∀ x, 0 ≤ u n x ∧ u n x ≤ 1) ∧
      (∀ x, R < |x| → u n x = 0) ∧
      (∫ x in Icc (-R) R, |deriv (u n) x|) ≤ 2)
    (hlim : ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      Tendsto (fun n => u n x) atTop (𝓝 1))
    (hi : Integrable (fun p : ℝ × ℝ =>
      (exactCollisionDissipation (F p.1 p.2)).toReal)
      ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc (-R) R)))) :
    Tendsto (fun n => etFull ε T F (etTest χ (u n))) atTop
      (𝓝 (etSlab ε T R F χ)) := by
  let ν := volume.restrict (Icc (0 : ℝ) T)
  let ξ := volume.restrict (Icc (-R) R)
  let f : ℝ × ℝ → ℝ := fun p => χ p.1 p.2 * etD ε F p.1 p.2
  have hd : Integrable (fun p : ℝ × ℝ => etD ε F p.1 p.2) (ν.prod ξ) :=
    hi.const_mul ε⁻¹
  have ht : ∀ᵐ p ∂ν.prod ξ, p.1 ∈ Icc (0 : ℝ) T :=
    et_ae_fst (ν := ν) (ξ := ξ) (ae_restrict_mem measurableSet_Icc)
  have hf : Integrable f (ν.prod ξ) := by
    apply (hd.norm.const_mul X).mono'
    · exact hχ.continuous.measurable.aestronglyMeasurable.mul hd.aestronglyMeasurable
    · filter_upwards [ht] with p hp
      change ‖χ p.1 p.2 * etD ε F p.1 p.2‖ ≤ X * ‖etD ε F p.1 p.2‖
      rw [norm_mul, Real.norm_eq_abs (χ _ _)]
      exact mul_le_mul_of_nonneg_right (hbound _ hp _) (norm_nonneg _)
  let g : ℕ → ℝ × ℝ → ℝ := fun n p => u n p.2 * f p
  have hgm (n : ℕ) : AEStronglyMeasurable (g n) (ν.prod ξ) :=
    (((hu n).1.continuous.measurable.comp measurable_snd).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hgb (n : ℕ) : ∀ᵐ p ∂ν.prod ξ, ‖g n p‖ ≤ ‖f p‖ := by
    filter_upwards with p
    change ‖u n p.2 * f p‖ ≤ ‖f p‖
    rw [norm_mul, Real.norm_eq_abs (u n p.2), abs_of_nonneg ((hu n).2.1 p.2).1]
    exact mul_le_of_le_one_left (norm_nonneg _) ((hu n).2.1 p.2).2
  have hgi (n : ℕ) : Integrable (g n) (ν.prod ξ) :=
    hf.norm.mono' (hgm n) (hgb n)
  have hgl : ∀ᵐ p ∂ν.prod ξ, Tendsto (fun n => g n p) atTop (𝓝 (f p)) := by
    filter_upwards [et_ae_snd (ν := ν) (ξ := ξ) hlim] with p hp
    simpa only [g, one_mul] using hp.mul (tendsto_const_nhds (x := f p))
  have hdct : Tendsto (fun n => ∫ p, g n p ∂ν.prod ξ) atTop
      (𝓝 (∫ p, f p ∂ν.prod ξ)) :=
    tendsto_integral_of_dominated_convergence (fun p => ‖f p‖) hgm hf.norm hgb hgl
  have he (n : ℕ) : etFull ε T F (etTest χ (u n)) = ∫ p, g n p ∂ν.prod ξ := by
    rw [integral_prod _ (hgi n)]
    unfold etFull
    apply integral_congr_ae
    filter_upwards with t
    have hs : (∫ x : ℝ, etTest χ (u n) t x * etD ε F t x) =
        ∫ x in Icc (-R) R, etTest χ (u n) t x * etD ε F t x := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      unfold etTest
      rw [(hu n).2.2.1 x (lt_of_not_ge (fun h => hx (abs_le.mp h))),
        mul_zero, zero_mul]
    rw [hs]
    apply integral_congr_ae
    filter_upwards with x
    change χ t x * u n x * etD ε F t x = u n x * (χ t x * etD ε F t x)
    ring
  have he' : etSlab ε T R F χ = ∫ p, f p ∂ν.prod ξ := by
    rw [integral_prod _ hf]
    rfl
  simp_rw [he, he']
  exact hdct

private lemma et_weak_estimate {μ : Vel → ℝ} (hm : Measurable μ)
    {F G : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    {ε T R X Y C d : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hd : 0 ≤ d) (hC : 0 ≤ C) (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {χ : ℝ → ℝ → ℝ} {u : ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ))
    (hu : ContDiff ℝ 1 u)
    (hu' : ∀ x, 0 ≤ u x ∧ u x ≤ 1)
    (hsu : ∀ x, R < |x| → u x = 0)
    (hcost : (∫ x in Icc (-R) R, |deriv u x|) ≤ 2)
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, |χ t x| ≤ X ∧
      |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Y)
    (hinit : ∀ᵐ p : ℝ × Vel, |p.1| ≤ R → F 0 p.1 p.2 = G 0 p.1 p.2)
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ x ∂volume.restrict (Icc (-R) R),
      ETPair d C (etE μ F t x) (etE μ G t x) ∧
      ETPair d C (etJ μ F t x) (etJ μ G t x))
    (hWF : ETBalance μ ε T F (etTest χ u))
    (hWG : ETBalance μ ε T G (etTest χ u)) :
    |etFull ε T F (etTest χ u) - etFull ε T G (etTest χ u)| ≤
      2 * C * ((2 * R + T) * X + T * (2 * R) * Y) * d := by
  let ψ := etTest χ u
  have hψ : ContDiff ℝ 1 (Function.uncurry ψ) := et_test_smooth hχ hu
  have hs : ∀ t x, R < |x| → ψ t x = 0 := by
    intro t x hx
    simp [ψ, etTest, hsu x hx]
  have h₀ := et_initial (μ := μ) hinit hs
  have ht : T ∈ Icc 0 T := ⟨hT.le, le_rfl⟩
  have hψX (x : ℝ) : |ψ T x| ≤ X := by
    change |χ T x * u x| ≤ X
    rw [abs_mul, abs_of_nonneg (hu' x).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu' x).2).trans (hbound T ht x).1
  have he := et_endpoint_pair hR hd hC
    (et_meas_moments hm hF).1 (et_meas_moments hm hG).1 hψ hs hψX
    ((h T ht).mono fun _ hx => hx.1)
  have hb := et_bulk_pair hT hR hd hC hX
    (et_bulk_meas hm hF hψ) (et_bulk_meas hm hG hψ) hu hcost hs
    (fun t ht x => et_test_grad hχ hu (hu' x) (hbound t ht x)) h
  have heq :
      etFull ε T F ψ - etFull ε T G ψ =
        ((∫ t in Icc 0 T, ∫ x : ℝ, etBulk μ F ψ t x) -
          (∫ t in Icc 0 T, ∫ x : ℝ, etBulk μ G ψ t x)) -
        ((∫ x : ℝ, ψ T x * etE μ F T x) -
          (∫ x : ℝ, ψ T x * etE μ G T x)) := by
    change ETBalance μ ε T F ψ at hWF
    change ETBalance μ ε T G ψ at hWG
    unfold ETBalance at hWF hWG
    linarith only [hWF, hWG, h₀]
  change |etFull ε T F ψ - etFull ε T G ψ| ≤ _
  rw [heq]
  apply (abs_sub _ _).trans
  apply (add_le_add hb.diff he.diff).trans
  have h₁ : 0 ≤ d * C * (2 * R) * X := by positivity
  have h₂ : 0 ≤ d * C * T * (2 * R) * Y := by positivity
  linarith only [h₁, h₂]

private lemma et_normal_transfer {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} {ℓ₀ ϱ q : ℝ}
    (hq₁ : 1 / (4 * U.temp) < q) (hq₂ : q < 1 / (2 * U.temp))
    {ck : CK2026WholeLine U φ ℓ₀ ϱ}
    (ckEnt : CK2026EntropyTheory U φ ℓ₀ ϱ ck)
    {D : ℝ} {S : Vel → ℝ}
    (hP : ETProfile (localMaxwellian U) q U.bulkVel D S)
    {ε T R X Y d : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hT : 0 < T) (hR : 1 ≤ 2 * R) (hd : 0 ≤ d)
    (hX : 0 ≤ X) (hY : 0 ≤ Y)
    {F G : ETField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    (hmF : IsMildSolOn ε 0 T F) (hmG : IsMildSolOn ε 0 T G)
    (hbF : ETBound (localMaxwellian U) q U.bulkVel T F)
    (hbG : ETBound (localMaxwellian U) q U.bulkVel T G)
    (hinit : ∀ᵐ p : ℝ × Vel, |p.1| ≤ R → F 0 p.1 p.2 = G 0 p.1 p.2)
    (hclose : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |p.1| ≤ R → |F t p.1 p.2 - G t p.1 p.2| ≤ d ^ 2)
    {χ : ℝ → ℝ → ℝ}
    (hχ : ContDiff ℝ 1 (Function.uncurry χ))
    (hbound : ∀ t ∈ Icc 0 T, ∀ x, |χ t x| ≤ X ∧
      |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Y) :
    |etSlab ε T R F χ - etSlab ε T R G χ| ≤
      2 * (1 + ∫ v, etMajorant D S v) *
        ((2 * R + T) * X + T * (2 * R) * Y) * d := by
  have hp : 0 < R := by linarith
  have hD : 0 ≤ D := zero_le_one.trans hP.cap
  have hC : 0 ≤ 1 + ∫ v, etMajorant D S v := by
    apply add_nonneg zero_le_one
    apply integral_nonneg
    intro v
    have hs := hP.nonneg v
    unfold etMajorant
    positivity
  obtain ⟨u, hu, hlim⟩ := et_cutoffs hR
  have htest (n : ℕ) : ContDiff ℝ 1 (Function.uncurry (etTest χ (u n))) :=
    et_test_smooth hχ (hu n).1
  have hs (n : ℕ) : ∃ K > 0, ∀ t x, K < |x| → etTest χ (u n) t x = 0 := by
    refine ⟨R, hp, ?_⟩
    intro t x hx
    simp [etTest, (hu n).2.2.1 x hx]
  have hHF := et_H_bound hP hF hbF
  have hHG := et_H_bound hP hG hbG
  have hcF := et_mild_local_continuity hU hq₁ hq₂ hε hε₁ hT hF hmF hbF
  have hcG := et_mild_local_continuity hU hq₁ hq₂ hε hε₁ hT hG hmG hbG
  have hwF (n : ℕ) := ckEnt.lem13_2_weak_rel_entropy
    hε hε₁ hT hF hmF hHF hcF (htest n) (hs n)
  have hwG (n : ℕ) := ckEnt.lem13_2_weak_rel_entropy
    hε hε₁ hT hG hmG hHG hcG (htest n) (hs n)
  have h₁ := et_limit_cutoff (ε := ε) hχ hX
    (fun t ht x => (hbound t ht x).1) hu hlim ((hwF 0).1 R hp)
  have h₂ := et_limit_cutoff (ε := ε) hχ hX
    (fun t ht x => (hbound t ht x).1) hu hlim ((hwG 0).1 R hp)
  have hmom := et_moment_bounds hP hF hG hd hbF hbG hclose
  apply le_of_tendsto (h₁.sub h₂).abs
  filter_upwards with n
  exact et_weak_estimate hP.meas hF hG hT hp hd hC hX hY hχ
    (hu n).1 (hu n).2.1 (hu n).2.2.1 (hu n).2.2.2 hbound hinit hmom
    (hwF n).2 (hwG n).2

private lemma et_scale_bound {μ : Vel → ℝ} {q u T ε M k : ℝ}
    (hμ : ∀ v, 0 < μ v) (hk : 0 < k) (hk₁ : k ≤ 1) (hkM : k * M ≤ 1)
    {F : ETField} (hm : IsMildSolOn ε 0 T F)
    (hb : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * |F t p.1 p.2 - μ p.2| ≤ M) :
    ETBound μ q u T (etScale k F) := by
  intro t ht
  filter_upwards [hm.1 t ht, hb t ht] with p hp h
  have hw : 0 < weightQ q u p.2 := Real.exp_pos _
  have h₁ : k * |F t p.1 p.2 - μ p.2| ≤ (weightQ q u p.2)⁻¹ := by
    rw [← one_div, le_div_iff₀ hw]
    calc
      _ = k * (weightQ q u p.2 * |F t p.1 p.2 - μ p.2|) := by ring
      _ ≤ k * M := mul_le_mul_of_nonneg_left h hk.le
      _ ≤ 1 := hkM
  have h₂ := mul_le_mul_of_nonneg_left
    (le_abs_self (F t p.1 p.2 - μ p.2)) hk.le
  have h₃ := mul_le_of_le_one_left (hμ p.2).le hk₁
  refine ⟨mul_nonneg hk.le hp, ?_⟩
  unfold etScale
  nlinarith

private lemma et_scale_close {q u T R ε α M k : ℝ}
    (hq : 0 ≤ q) (hk : 0 < k) (hkM : k * M ≤ 1)
    {F G : ETField}
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ R →
      weightQ q u p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤
        M * Real.exp (-(α / ε))) :
    ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ R →
      |etScale k F t p.1 p.2 - etScale k G t p.1 p.2| ≤
        Real.exp (-(α / (2 * ε))) ^ 2 := by
  intro t ht
  filter_upwards [h t ht] with p hp
  intro hR
  have hw : 1 ≤ weightQ q u p.2 :=
    Real.one_le_exp (mul_nonneg hq (sq_nonneg _))
  have he : Real.exp (-(α / (2 * ε))) ^ 2 = Real.exp (-(α / ε)) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  unfold etScale
  rw [← mul_sub, abs_mul, abs_of_pos hk, he]
  calc
    _ ≤ k * (weightQ q u p.2 * |F t p.1 p.2 - G t p.1 p.2|) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg _) hw) hk.le
    _ ≤ k * (M * Real.exp (-(α / ε))) :=
      mul_le_mul_of_nonneg_left (hp hR) hk.le
    _ ≤ Real.exp (-(α / ε)) := by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hkM

/-- **Corollary 4.5 (Exponential transfer of kinetic collision entropy production on $\mathbb{T}^1_L$ and $\mathbb{T}^1$).**
Takes an arbitrary interior exponential rate `αexp > 0` (covering both `γ * T + cbox * L + 1/2` on
$\mathbb{T}^1_L$ and `γ * T + 1` on $\mathbb{T}^1$ at `L = 1`) and verifies Lemma 13.2's
$L^\infty_x H \cap C_t L^2_{\mathrm{loc}} H$ hypotheses directly from the Gaussian-bounded mild solutions. -/
theorem cor_DH_transfer_slab {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ q : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    (ckEnt : CK2026EntropyTheory Ubar φ ℓ0 ϱ ck) :
    let μ := localMaxwellian Ubar
    ∃ C > 0, ∀ {T L ε αexp M0 : ℝ},
      0 < T → 1 ≤ L → 0 < ε → ε ≤ 1 → 0 < αexp → 0 < M0 →
      ∀ {Fper FR : ℝ → ℝ → Vel → ℝ} {χ : ℝ → ℝ → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) →
        Measurable (fun p : ℝ × ℝ × Vel => FR p.1 p.2.1 p.2.2) →
        IsSpatiallyPeriodic L Fper →
        IsMildSolOn ε 0 T Fper →
        IsMildSolOn ε 0 T FR →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ M0 ∧
          weightQ q Ubar.bulkVel p.2 * |FR t p.1 p.2 - μ p.2| ≤ M0) →
        (∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 → Fper 0 p.1 p.2 = FR 0 p.1 p.2) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
          weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - FR t p.1 p.2| ≤
            M0 * Real.exp (-(αexp / ε))) →
        ContDiff ℝ 1 (Function.uncurry χ) →
        (∀ t x, χ t (x + L) = χ t x) →
        ∀ Mχ Mgrad : ℝ, 0 ≤ Mχ → 0 ≤ Mgrad →
        (∀ t ∈ Set.Icc 0 T, ∀ x, |χ t x| ≤ Mχ ∧
          |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Mgrad) →
        |(∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(L / 2)) (L / 2),
            χ t x * (ε⁻¹ * (exactCollisionDissipation (Fper t x)).toReal)) -
         (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(L / 2)) (L / 2),
            χ t x * (ε⁻¹ * (exactCollisionDissipation (FR t x)).toReal))| ≤
          C * (1 + M0) * ((L + T) * Mχ + T * L * Mgrad) *
            Real.exp (-(αexp / (2 * ε))) := by
  let μ := localMaxwellian Ubar
  obtain ⟨D, S, hP⟩ := et_profile hU hq1 hq2
  let C := 2 * (1 + ∫ v, etMajorant D S v)
  have hC : 0 < C := by
    have hD : 0 ≤ D := zero_le_one.trans hP.cap
    have hi : 0 ≤ ∫ v, etMajorant D S v := by
      apply integral_nonneg
      intro v
      have hv := hP.nonneg v
      unfold etMajorant
      positivity
    unfold C
    positivity
  refine ⟨C, hC, ?_⟩
  intro T L ε αexp M0 hT hL hε hε₁ hα hM Fper FR χ
    hF hG hper hmF hmG hb hinit hclose hχ hχper Mχ Mgrad hX hY htest
  let k := (1 + M0)⁻¹
  have hk : 0 < k := by unfold k; positivity
  have hk₁ : k ≤ 1 := by
    unfold k
    exact inv_le_one_of_one_le₀ (by linarith)
  have hkinv : k * (1 + M0) = 1 := inv_mul_cancel₀ (by positivity)
  have hkM : k * M0 ≤ 1 := by nlinarith
  have hq : 0 ≤ q := by
    have ht := et_temp_pos hU
    exact le_trans (by positivity) hq1.le
  have hε' : 0 < k * ε := mul_pos hk hε
  have hε'₁ : k * ε ≤ 1 :=
    (mul_le_of_le_one_left hε.le hk₁).trans hε₁
  have hF' : Measurable
      (fun p : ℝ × ℝ × Vel => etScale k Fper p.1 p.2.1 p.2.2) :=
    measurable_const.mul hF
  have hG' : Measurable
      (fun p : ℝ × ℝ × Vel => etScale k FR p.1 p.2.1 p.2.2) :=
    measurable_const.mul hG
  have hbF : ETBound μ q Ubar.bulkVel T (etScale k Fper) :=
    et_scale_bound hP.pos hk hk₁ hkM hmF
      (fun t ht => (hb t ht).mono fun _ hp => hp.1)
  have hbG : ETBound μ q Ubar.bulkVel T (etScale k FR) :=
    et_scale_bound hP.pos hk hk₁ hkM hmG
      (fun t ht => (hb t ht).mono fun _ hp => hp.2)
  have hi : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
      etScale k Fper 0 p.1 p.2 = etScale k FR 0 p.1 p.2 := by
    filter_upwards [hinit] with p hp
    intro hx
    unfold etScale
    rw [hp hx]
  have hc := et_scale_close hq hk hkM hclose
  have hR : 1 ≤ 2 * (L / 2) := by linarith
  have hmain := et_normal_transfer hU hq1 hq2 ckEnt hP hε' hε'₁ hT hR
    (Real.exp_pos (-(αexp / (2 * ε)))).le hX hY hF' hG'
    (et_scale_mild hk hmF) (et_scale_mild hk hmG) hbF hbG hi hc hχ htest
  rw [et_slab_scale hk, et_slab_scale hk, ← mul_sub, abs_mul, abs_of_pos hk,
    show 2 * (L / 2) = L by ring] at hmain
  change |etSlab ε T (L / 2) Fper χ - etSlab ε T (L / 2) FR χ| ≤
    C * (1 + M0) * ((L + T) * Mχ + T * L * Mgrad) *
      Real.exp (-(αexp / (2 * ε)))
  apply (mul_le_mul_iff_right₀ hk).mp
  calc
    _ ≤ C * ((L + T) * Mχ + T * L * Mgrad) * Real.exp (-(αexp / (2 * ε))) :=
      hmain
    _ = k * (C * (1 + M0) * ((L + T) * Mχ + T * L * Mgrad) *
        Real.exp (-(αexp / (2 * ε)))) := by
      conv_lhs => rw [← one_mul (C * _ * _), ← hkinv]
      ring

/-- Smooth compactly supported unit-period partition-of-unity function on $\mathbb{R}$:
`etUnitPU x = 0` outside `(-1/2, 3/4) ⊂ [-1, 1]`, `0 ≤ etUnitPU ≤ 1`, and for every 1-periodic
function `f`, `∫ x : ℝ, etUnitPU x * f x = ∫ x in Icc (-1/2) (1/2), f x`. -/
noncomputable def etUnitPU (x : ℝ) : ℝ :=
  Real.smoothTransition (4 * (x + 1 / 2)) - Real.smoothTransition (4 * (x - 1 / 2))

private lemma etUnitPU_contDiff : ContDiff ℝ 1 etUnitPU := by
  have hs : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact (hs.comp (by fun_prop)).sub (hs.comp (by fun_prop))

private lemma etUnitPU_bounds (x : ℝ) : 0 ≤ etUnitPU x ∧ etUnitPU x ≤ 1 := by
  unfold etUnitPU
  constructor
  · exact sub_nonneg.mpr (Real.smoothTransition.monotone (by linarith))
  · linarith [Real.smoothTransition.le_one (4 * (x + 1 / 2)),
      Real.smoothTransition.nonneg (4 * (x - 1 / 2))]

private lemma etUnitPU_supp (x : ℝ) (hx : x ∉ Icc (-(1 / 2 : ℝ)) (3 / 4)) :
    etUnitPU x = 0 := by
  unfold etUnitPU
  simp only [mem_Icc, not_and_or, not_le] at hx
  rcases hx with hlt | hgt
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]
  · rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private lemma etUnitPU_add_shift (x : ℝ) (hx : x ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    etUnitPU x + etUnitPU (x + 1) = 1 := by
  unfold etUnitPU
  have h1 : 1 ≤ 4 * (x + 1 + 1 / 2) := by linarith [hx.1]
  have h2 : 4 * (x + 1 - 1 / 2) = 4 * (x + 1 / 2) := by ring
  have h3 : 4 * (x - 1 / 2) ≤ 0 := by linarith [hx.2]
  rw [Real.smoothTransition.one_of_one_le h1, h2,
    Real.smoothTransition.zero_of_nonpos h3]
  ring

private lemma etUnitPU_integral_periodic {f : ℝ → ℝ} (hper : IsPeriodic1D 1 f)
    (hint : IntegrableOn f (Icc (-(1 / 2 : ℝ)) (3 / 4)) volume) :
    (∫ x : ℝ, etUnitPU x * f x) = ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), f x := by
  have hmul_int : IntegrableOn (fun x => etUnitPU x * f x) (Icc (-(1 / 2 : ℝ)) (3 / 4)) volume :=
    hint.bdd_mul etUnitPU_contDiff.continuous.measurable.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (etUnitPU_bounds x).1]; exact (etUnitPU_bounds x).2)
  have hsupp_eq : (∫ x : ℝ, etUnitPU x * f x) =
      ∫ x in Icc (-(1 / 2 : ℝ)) (3 / 4), etUnitPU x * f x := by
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [etUnitPU_supp x hx, zero_mul]
  rw [hsupp_eq]
  have hsplit : Icc (-(1 / 2 : ℝ)) (3 / 4) =
      Icc (-(1 / 2 : ℝ)) (1 / 2) ∪ Ioc (1 / 2 : ℝ) (3 / 4) := by
    ext x; simp only [mem_Icc, mem_union, mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      by_cases h : x ≤ 1 / 2
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Icc (-(1 / 2 : ℝ)) (1 / 2)) (Ioc (1 / 2 : ℝ) (3 / 4)) := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.1]
  have hI1 : IntegrableOn (fun x => etUnitPU x * f x) (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    hmul_int.mono_set (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  have hI2 : IntegrableOn (fun x => etUnitPU x * f x) (Ioc (1 / 2 : ℝ) (3 / 4)) volume :=
    hmul_int.mono_set (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hI1 hI2]
  -- Shift the tail Ioc (1/2) (3/4) by -1 into Ioc (-1/2) (-1/4) ⊂ Icc (-1/2) (1/2)
  have htail : (∫ x in Ioc (1 / 2 : ℝ) (3 / 4), etUnitPU x * f x) =
      ∫ y in Icc (-(1 / 2 : ℝ)) (1 / 2), etUnitPU (y + 1) * f y := by
    have hshift : (∫ x in Ioc (1 / 2 : ℝ) (3 / 4), etUnitPU x * f x) =
        ∫ y in Ioc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)), etUnitPU (y + 1) * f (y + 1) := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun x => (Ioc (1 / 2 : ℝ) (3 / 4)).indicator (fun z => etUnitPU z * f z) x) (1 : ℝ)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [Set.indicator, mem_Ioc]
      by_cases hy : -(1 / 2 : ℝ) < y ∧ y ≤ -(1 / 4 : ℝ)
      · rw [if_pos ⟨by linarith [hy.1], by linarith [hy.2]⟩, if_pos hy]
      · rw [if_neg (fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩), if_neg hy]
    rw [hshift]
    have hper_eq : (∫ y in Ioc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)), etUnitPU (y + 1) * f (y + 1)) =
        ∫ y in Ioc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)), etUnitPU (y + 1) * f y :=
      setIntegral_congr_fun measurableSet_Ioc fun y _ => by rw [hper y]
    rw [hper_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc]
    have hsplit2 : Icc (-(1 / 2 : ℝ)) (1 / 2) =
        Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ)) ∪ Ioc (-(1 / 4 : ℝ)) (1 / 2) := by
      ext y; simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases h : y ≤ -(1 / 4 : ℝ)
        · exact Or.inl ⟨h1, h⟩
        · exact Or.inr ⟨lt_of_not_ge h, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    have hdisj2 : Disjoint (Icc (-(1 / 2 : ℝ)) (-(1 / 4 : ℝ))) (Ioc (-(1 / 4 : ℝ)) (1 / 2)) := by
      rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
    have hsub_half : Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Icc (-(1 / 2 : ℝ)) (3 / 4) :=
      fun x hx => ⟨hx.1, by linarith [hx.2]⟩
    have hI2a : IntegrableOn (fun y => etUnitPU (y + 1) * f y) (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
      (hint.mono_set hsub_half).bdd_mul
        (etUnitPU_contDiff.continuous.measurable.comp (measurable_id.add measurable_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs, abs_of_nonneg (etUnitPU_bounds (y + 1)).1]; exact (etUnitPU_bounds (y + 1)).2)
    rw [hsplit2, setIntegral_union hdisj2 measurableSet_Ioc
      (hI2a.mono_set (fun y hy => ⟨hy.1, by linarith [hy.2]⟩))
      (hI2a.mono_set (fun y hy => ⟨by linarith [hy.1], hy.2⟩))]
    have hzero : (∫ y in Ioc (-(1 / 4 : ℝ)) (1 / 2), etUnitPU (y + 1) * f y) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
      rw [etUnitPU_supp (y + 1) (by simp only [mem_Icc]; intro h; linarith [hy.1, h.2]), zero_mul]
    rw [hzero, add_zero]
  rw [htail]
  have hsub_half2 : Icc (-(1 / 2 : ℝ)) (1 / 2) ⊆ Icc (-(1 / 2 : ℝ)) (3 / 4) :=
    fun x hx => ⟨hx.1, by linarith [hx.2]⟩
  have hI2_int : IntegrableOn (fun y => etUnitPU (y + 1) * f y) (Icc (-(1 / 2 : ℝ)) (1 / 2)) volume :=
    (hint.mono_set hsub_half2).bdd_mul
      (etUnitPU_contDiff.continuous.measurable.comp (measurable_id.add measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (etUnitPU_bounds (y + 1)).1]; exact (etUnitPU_bounds (y + 1)).2)
  rw [← integral_add hI1 hI2_int]
  refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
  rw [← add_mul, etUnitPU_add_shift y hy, one_mul]

/-- **Corollary 4.5(ii) (Fixed-unit-torus $\mathbb{T}^1$ exponential transfer and convergence
of kinetic collision entropy production for the supplied kinetic-convolution family).**
Uses the smooth unit-period partition of unity `etUnitPU` supported in `[-1/2, 3/4] ⊂ [-1, 1]`:
(1) Quantitative exponential transfer at fixed `(ε, ℓ)` between `FT1` on `[0, T] × [-1/2, 1/2]`
and the whole-line truncated solution `FM` tested against `etUnitPU * χ`;
(2) Convergence for the supplied kinetic-convolution family as `(ε, ℓ) → (0, 0)` against every 1-periodic $C^1$ test `χ` to
`(∫_{-1/2}^{1/2} χ(0, x) H_0(x) dx) + ∫_{[0, T] × ℝ} (etUnitPU · χ) dP[U0M]`, together with
identification of the second term as the local distributional Euler entropy balance of the
unique periodic Euler solution `Uper` against `etUnitPU · χ` via `periodic_local_euler_prod_measure`. -/
theorem cor_DH_transfer_unit {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ q : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    (ckEnt : CK2026EntropyTheory Ubar φ ℓ0 ϱ ck) :
    let μ := localMaxwellian Ubar
    ∃ C > 0,
      (∀ {T ε αexp M0 : ℝ},
        0 < T → 0 < ε → ε ≤ 1 → 0 < αexp → 0 < M0 →
        ∀ {FT1 FM : ℝ → ℝ → Vel → ℝ} {χ : ℝ → ℝ → ℝ},
          Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) →
          Measurable (fun p : ℝ × ℝ × Vel => FM p.1 p.2.1 p.2.2) →
          IsSpatiallyPeriodic 1 FT1 →
          IsMildSolOn ε 0 T FT1 →
          IsMildSolOn ε 0 T FM →
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ M0 ∧
            weightQ q Ubar.bulkVel p.2 * |FM t p.1 p.2 - μ p.2| ≤ M0) →
          (∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 → FT1 0 p.1 p.2 = FM 0 p.1 p.2) →
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 →
            weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
              M0 * Real.exp (-(αexp / ε))) →
          ContDiff ℝ 1 (Function.uncurry χ) →
          (∀ t x, χ t (x + 1) = χ t x) →
          ∀ Mχ Mgrad : ℝ, 0 ≤ Mχ → 0 ≤ Mgrad →
          (∀ t ∈ Set.Icc 0 T, ∀ x, |χ t x| ≤ Mχ ∧
            |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Mgrad) →
          |(∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
              χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) -
           (∫ t in Set.Icc 0 T, ∫ x : ℝ,
              (etUnitPU x * χ t x) * (ε⁻¹ * (exactCollisionDissipation (FM t x)).toReal))| ≤
            C * (1 + M0) * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ)) *
              Real.exp (-(αexp / (2 * ε)))) ∧
      (∀ {T αexp M0 : ℝ} {M : ℕ} {F0per : ℝ → Vel → ℝ} {Uper : ℝ → ℝ → EulerState}
          {FT1 : ℝ → ℝ → ℝ → ℝ → Vel → ℝ} {χ : ℝ → ℝ → ℝ},
        0 < T → 0 < αexp → 0 < M0 → 1 ≤ M →
        Measurable (Function.uncurry F0per) →
        IsPeriodic1D 1 F0per →
        (∀ x, IsTransverselyEven (F0per x)) →
        (∀ x v, 0 ≤ F0per x v) →
        let F0M := truncKineticM M μ F0per
        let U0 := fun x => moments (F0per x)
        let U0M := truncEulerM M Ubar U0
        HasSmallKineticData μ (3 * ϱ / 2) F0M ck.δCK →
        HasSmallBV Ubar U0M ck.δCK →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 →
          Uper t x = ck.eulerSemigroup U0M t x) →
        (∀ {ε ℓ : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
          let FM := ck.boltzNonEq ε (if ℓ = 0 then F0M else kineticConv1D φ ℓ F0M)
          Measurable (fun p : ℝ × ℝ × Vel => FT1 ε ℓ p.1 p.2.1 p.2.2) ∧
          Measurable (fun p : ℝ × ℝ × Vel => FM p.1 p.2.1 p.2.2) ∧
          IsSpatiallyPeriodic 1 (FT1 ε ℓ) ∧
          IsMildSolOn ε 0 T (FT1 ε ℓ) ∧
          IsMildSolOn ε 0 T FM ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * |FT1 ε ℓ t p.1 p.2 - μ p.2| ≤ M0 ∧
            weightQ q Ubar.bulkVel p.2 * |FM t p.1 p.2 - μ p.2| ≤ M0) ∧
          (∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 → FT1 ε ℓ 0 p.1 p.2 = FM 0 p.1 p.2) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 →
            weightQ q Ubar.bulkVel p.2 * |FT1 ε ℓ t p.1 p.2 - FM t p.1 p.2| ≤
              M0 * Real.exp (-(αexp / ε)))) →
        ContDiff ℝ 1 (Function.uncurry χ) →
        (∀ t x, χ t (x + 1) = χ t x) →
        (∃ Mχ Mgrad : ℝ, 0 ≤ Mχ ∧ 0 ≤ Mgrad ∧
          ∀ t ∈ Set.Icc 0 T, ∀ x, |χ t x| ≤ Mχ ∧
            |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Mgrad) →
        IntegrableOn (fun x => χ 0 x * initialRelEntropy F0per U0 x)
          (Icc (-(1 / 2 : ℝ)) (3 / 4)) volume →
        Tendsto
          (fun p : ℝ × ℝ =>
            ∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
              χ t x * (p.1⁻¹ * (exactCollisionDissipation (FT1 p.1 p.2 t x)).toReal))
          ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ)))
          (𝓝 ((∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), χ 0 x * initialRelEntropy F0per U0 x) +
              ((∫ x : ℝ, (etUnitPU x * χ 0 x) * eulerEntropy (Uper 0 x)) -
               (∫ x : ℝ, (etUnitPU x * χ T x) * eulerEntropy (Uper T x)) +
               (∫ t in Set.Icc 0 T, ∫ x : ℝ,
                 (deriv (fun s => etUnitPU x * χ s x) t * eulerEntropy (Uper t x) +
                  deriv (fun y => etUnitPU y * χ t y) x * eulerEntropyFlux (Uper t x))))))) := by
  let μ := localMaxwellian Ubar
  obtain ⟨D, S, hP⟩ := et_profile hU hq1 hq2
  have hPU_deriv_bdd : ∃ Kpu : ℝ, 1 ≤ Kpu ∧ ∀ x : ℝ, |deriv etUnitPU x| ≤ Kpu := by
    have hcont : Continuous (fun x => |deriv etUnitPU x|) :=
      (etUnitPU_contDiff.continuous_deriv le_rfl).abs
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max 1 B, le_max_left _ _, fun x => ?_⟩
    by_cases hx : x ∈ Icc (-(1 : ℝ)) 1
    · have h1 := hB x hx
      rw [Real.norm_eq_abs, abs_abs] at h1
      exact h1.trans (le_max_right _ _)
    · have hopen : IsOpen ((Icc (-(1 / 2 : ℝ)) (3 / 4))ᶜ) := isClosed_Icc.isOpen_compl
      have hnot : x ∉ Icc (-(1 / 2 : ℝ)) (3 / 4) := fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩
      have hev : etUnitPU =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hnot) fun y hy => etUnitPU_supp y hy
      rw [hev.deriv_eq, deriv_const, abs_zero]
      exact zero_le_one.trans (le_max_left _ _)
  obtain ⟨Kpu, hKpu1, hKpu⟩ := hPU_deriv_bdd
  let Cbase : ℝ := 2 * (1 + ∫ v, etMajorant D S v)
  have hCbase : 0 < Cbase := by
    have hD : 0 ≤ D := zero_le_one.trans hP.cap
    have hi : 0 ≤ ∫ v, etMajorant D S v := integral_nonneg fun v => by
      have hv := hP.nonneg v; unfold etMajorant; positivity
    dsimp [Cbase]; positivity
  let Cunit : ℝ := Cbase * Kpu
  have hCunit : 0 < Cunit := mul_pos hCbase (lt_of_lt_of_le zero_lt_one hKpu1)
  have hpart1 : ∀ {T ε αexp M0 : ℝ},
      0 < T → 0 < ε → ε ≤ 1 → 0 < αexp → 0 < M0 →
      ∀ {FT1 FM : ℝ → ℝ → Vel → ℝ} {χ : ℝ → ℝ → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) →
        Measurable (fun p : ℝ × ℝ × Vel => FM p.1 p.2.1 p.2.2) →
        IsSpatiallyPeriodic 1 FT1 →
        IsMildSolOn ε 0 T FT1 →
        IsMildSolOn ε 0 T FM →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ M0 ∧
          weightQ q Ubar.bulkVel p.2 * |FM t p.1 p.2 - μ p.2| ≤ M0) →
        (∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 → FT1 0 p.1 p.2 = FM 0 p.1 p.2) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 →
          weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
            M0 * Real.exp (-(αexp / ε))) →
        ContDiff ℝ 1 (Function.uncurry χ) →
        (∀ t x, χ t (x + 1) = χ t x) →
        ∀ Mχ Mgrad : ℝ, 0 ≤ Mχ → 0 ≤ Mgrad →
        (∀ t ∈ Set.Icc 0 T, ∀ x, |χ t x| ≤ Mχ ∧
          |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Mgrad) →
        |(∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
            χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) -
         (∫ t in Set.Icc 0 T, ∫ x : ℝ,
            (etUnitPU x * χ t x) * (ε⁻¹ * (exactCollisionDissipation (FM t x)).toReal))| ≤
          Cunit * (1 + M0) * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ)) *
            Real.exp (-(αexp / (2 * ε))) := by
    intro T ε αexp M0 hT hε hε1 hα hM0 FT1 FM χ
      hFT1m hFMm hFT1per hFT1mild hFMmild hb hinit hclose hχ hχper Mχ Mgrad hMχ hMgrad hχbd
    let ψ : ℝ → ℝ → ℝ := fun t x => etUnitPU x * χ t x
    have hψ_cd : ContDiff ℝ 1 (Function.uncurry ψ) :=
      (etUnitPU_contDiff.comp contDiff_snd).mul hχ
    -- Compare ∫_{Icc 0 T} ∫_{Icc (-1) 1} ψ * ε⁻¹ D_H(FT1) vs FM using et_normal_transfer on scaled fields!
    -- Wait: cor_DH_transfer_slab requires χ to be L-periodic, whereas ψ is compactly supported in [-1/2, 3/4]!
    -- Use et_normal_transfer directly at R = 1 (2 * R = 2 ≥ 1) after scaling by k = (1 + M0)⁻¹!
    let k := (1 + M0)⁻¹
    have hk : 0 < k := inv_pos.mpr (by positivity)
    have hk1 : k ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have hkinv : k * (1 + M0) = 1 := inv_mul_cancel₀ (by positivity)
    have hkM : k * M0 ≤ 1 := by nlinarith
    have hq0 : 0 ≤ q := le_trans (by have := et_temp_pos hU; positivity) hq1.le
    have hε' : 0 < k * ε := mul_pos hk hε
    have hε'1 : k * ε ≤ 1 := (mul_le_of_le_one_left hε.le hk1).trans hε1
    have hFT1'm : Measurable (fun p : ℝ × ℝ × Vel => etScale k FT1 p.1 p.2.1 p.2.2) :=
      measurable_const.mul hFT1m
    have hFM'm : Measurable (fun p : ℝ × ℝ × Vel => etScale k FM p.1 p.2.1 p.2.2) :=
      measurable_const.mul hFMm
    have hbF : ETBound μ q Ubar.bulkVel T (etScale k FT1) :=
      et_scale_bound hP.pos hk hk1 hkM hFT1mild (fun t ht => (hb t ht).mono fun _ hp => hp.1)
    have hbG : ETBound μ q Ubar.bulkVel T (etScale k FM) :=
      et_scale_bound hP.pos hk hk1 hkM hFMmild (fun t ht => (hb t ht).mono fun _ hp => hp.2)
    have hi : ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 →
        etScale k FT1 0 p.1 p.2 = etScale k FM 0 p.1 p.2 := by
      filter_upwards [hinit] with p hp hx; unfold etScale; rw [hp hx]
    have hc := et_scale_close hq0 hk hkM hclose
    have hψ_bd : ∀ t ∈ Icc 0 T, ∀ x, |ψ t x| ≤ Mχ ∧
        |deriv (fun s => ψ s x) t| + |deriv (fun y => ψ t y) x| ≤ Kpu * (Mgrad + Mχ) := by
      intro t ht x
      have hpu := etUnitPU_bounds x
      have hχx := hχbd t ht x
      refine ⟨?_, ?_⟩
      · dsimp only [ψ]; rw [abs_mul, abs_of_nonneg hpu.1]
        exact (mul_le_of_le_one_left (abs_nonneg _) hpu.2).trans hχx.1
      · have hdt : deriv (fun s => ψ s x) t = etUnitPU x * deriv (fun s => χ s x) t := by
          have h1 : ContDiff ℝ 1 (fun s => χ s x) := hχ.comp (contDiff_id.prodMk contDiff_const)
          exact (((h1.differentiable one_ne_zero) t).hasDerivAt.const_mul (etUnitPU x)).deriv
        have hdx : deriv (fun y => ψ t y) x =
            deriv etUnitPU x * χ t x + etUnitPU x * deriv (fun y => χ t y) x := by
          have h1 : ContDiff ℝ 1 (fun y => χ t y) := hχ.comp (contDiff_const.prodMk contDiff_id)
          exact (((etUnitPU_contDiff.differentiable one_ne_zero) x).hasDerivAt.mul
            ((h1.differentiable one_ne_zero) x).hasDerivAt).deriv
        rw [hdt, hdx]
        calc |etUnitPU x * deriv (fun s => χ s x) t| +
              |deriv etUnitPU x * χ t x + etUnitPU x * deriv (fun y => χ t y) x|
            ≤ |etUnitPU x * deriv (fun s => χ s x) t| +
              (|deriv etUnitPU x * χ t x| + |etUnitPU x * deriv (fun y => χ t y) x|) :=
              add_le_add le_rfl (abs_add_le _ _)
          _ = etUnitPU x * |deriv (fun s => χ s x) t| +
              (|deriv etUnitPU x| * |χ t x| + etUnitPU x * |deriv (fun y => χ t y) x|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hpu.1]
          _ ≤ 1 * |deriv (fun s => χ s x) t| + (Kpu * Mχ + 1 * |deriv (fun y => χ t y) x|) := by
              refine add_le_add (mul_le_mul_of_nonneg_right hpu.2 (abs_nonneg _))
                (add_le_add (mul_le_mul (hKpu x) hχx.1 (abs_nonneg _) (by linarith))
                  (mul_le_mul_of_nonneg_right hpu.2 (abs_nonneg _)))
          _ ≤ Kpu * (Mgrad + Mχ) := by
              have h1 : |deriv (fun s => χ s x) t| + |deriv (fun y => χ t y) x| ≤ Kpu * Mgrad :=
                hχx.2.trans (le_mul_of_one_le_left hMgrad hKpu1)
              linarith
    have hmain := et_normal_transfer hU hq1 hq2 ckEnt hP hε' hε'1 hT (by norm_num : (1 : ℝ) ≤ 2 * 1)
      (Real.exp_pos (-(αexp / (2 * ε)))).le hMχ (mul_nonneg (by linarith) (add_nonneg hMgrad hMχ))
      hFT1'm hFM'm (et_scale_mild hk hFT1mild) (et_scale_mild hk hFMmild) hbF hbG hi hc hψ_cd hψ_bd
    rw [et_slab_scale hk, et_slab_scale hk, ← mul_sub, abs_mul, abs_of_pos hk] at hmain
    -- Rewrite etSlab ε T 1 FT1 ψ = ∫_0^T ∫_{-1/2}^{1/2} χ * ε⁻¹ D_H(FT1) and etSlab ε T 1 FM ψ = ∫_0^T ∫_ℝ ψ * ε⁻¹ D_H(FM)
    have hHF := et_H_bound hP hFT1'm hbF
    have hcF := et_mild_local_continuity hU hq1 hq2 hε' hε'1 hT hFT1'm (et_scale_mild hk hFT1mild) hbF
    have hD_int_prod := (ckEnt.lem13_2_weak_rel_entropy hε' hε'1 hT hFT1'm (et_scale_mild hk hFT1mild)
      hHF hcF (contDiff_const (c := (0 : ℝ))) ⟨1, zero_lt_one, fun _ _ _ => rfl⟩).1 1 zero_lt_one
    have hD_int_unscaled : Integrable (fun p : ℝ × ℝ => (exactCollisionDissipation (FT1 p.1 p.2)).toReal)
        ((volume.restrict (Icc 0 T)).prod (volume.restrict (Icc (-1 : ℝ) 1))) := by
      have heq : (fun p : ℝ × ℝ => (exactCollisionDissipation (FT1 p.1 p.2)).toReal) =
          fun p => k⁻¹ ^ 2 * (exactCollisionDissipation (etScale k FT1 p.1 p.2)).toReal := by
        ext ⟨t, x⟩
        have hsc := et_exact_scale hk (FT1 t x)
        change (exactCollisionDissipation (FT1 t x)).toReal =
          k⁻¹ ^ 2 * (exactCollisionDissipation (fun v => k * FT1 t x v)).toReal
        rw [hsc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg k)]
        field_simp [hk.ne']
      rw [heq]; exact hD_int_prod.const_mul _
    have hFT1_eq : etSlab ε T 1 FT1 ψ =
        ∫ t in Icc 0 T, ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2),
          χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal) := by
      unfold etSlab etD
      refine setIntegral_congr_ae measurableSet_Icc ?_
      have hae_t : ∀ᵐ t : ℝ, t ∈ Icc 0 T →
          Integrable (fun x => (exactCollisionDissipation (FT1 t x)).toReal) (volume.restrict (Icc (-1 : ℝ) 1)) :=
        (ae_restrict_iff' measurableSet_Icc).mp hD_int_unscaled.prod_right_ae
      filter_upwards [hae_t] with t ht_fn ht_mem
      have ht := ht_fn ht_mem
      have hper_t : IsPeriodic1D 1 (fun x => χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) := by
        intro x; dsimp only; rw [hχper t x]
        have heqF : FT1 t (x + 1) = FT1 t x := funext fun v => hFT1per t x v
        rw [heqF]
      have hint_t : IntegrableOn (fun x => χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal))
          (Icc (-(1 / 2 : ℝ)) (3 / 4)) volume := by
        have h1 : IntegrableOn (fun x => ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)
            (Icc (-(1 / 2 : ℝ)) (3 / 4)) volume :=
          IntegrableOn.mono_set (ht.const_mul ε⁻¹) (fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        refine (h1.norm.const_mul Mχ).mono'
          ((hχ.continuous.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
            h1.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => ?_)
        rw [norm_mul, Real.norm_eq_abs (χ t x)]
        exact mul_le_mul_of_nonneg_right (hχbd t ht_mem x).1 (norm_nonneg _)
      have hfull : (∫ x in Icc (-1 : ℝ) 1, ψ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) =
          ∫ x : ℝ, etUnitPU x * (χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) := by
        have heq1 : (fun x => ψ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) =
            fun x => etUnitPU x * (χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) := by
          ext x; dsimp only [ψ]; ring
        rw [heq1]
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [etUnitPU_supp x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩), zero_mul]
      rw [hfull, etUnitPU_integral_periodic hper_t hint_t]
    have hFM_eq : etSlab ε T 1 FM ψ =
        ∫ t in Icc 0 T, ∫ x : ℝ,
          ψ t x * (ε⁻¹ * (exactCollisionDissipation (FM t x)).toReal) := by
      unfold etSlab etD
      refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        dsimp only [ψ]; rw [etUnitPU_supp x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩), zero_mul, zero_mul]
    rw [hFT1_eq, hFM_eq] at hmain
    apply (mul_le_mul_iff_right₀ hk).mp
    have hKpu_bound : (2 * 1 + T) * Mχ + T * (2 * 1) * (Kpu * (Mgrad + Mχ)) ≤
        Kpu * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ)) := by
      have h1 : (2 + T) * Mχ ≤ Kpu * ((2 + T) * Mχ) :=
        le_mul_of_one_le_left (by positivity) hKpu1
      nlinarith
    calc k * |(∫ t in Icc 0 T, ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2),
                χ t x * (ε⁻¹ * (exactCollisionDissipation (FT1 t x)).toReal)) -
              (∫ t in Icc 0 T, ∫ x : ℝ,
                (etUnitPU x * χ t x) * (ε⁻¹ * (exactCollisionDissipation (FM t x)).toReal))|
        ≤ Cbase * ((2 * 1 + T) * Mχ + T * (2 * 1) * (Kpu * (Mgrad + Mχ))) *
            Real.exp (-(αexp / (2 * ε))) := hmain
      _ ≤ Cbase * (Kpu * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ))) *
            Real.exp (-(αexp / (2 * ε))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hKpu_bound hCbase.le) (Real.exp_pos _).le
      _ = k * (Cunit * (1 + M0) * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ)) *
            Real.exp (-(αexp / (2 * ε)))) := by
          dsimp [Cunit]
          conv_lhs => rw [← one_mul (Cbase * _ * _), ← hkinv]
          ring
  refine ⟨Cunit, hCunit, hpart1, ?_⟩
  intro T αexp M0 M F0per Uper FT1 χ hT hα hM0 hM1 hF0m hF0per hF0ev hF0nn F0M U0 U0M
    hF0M_k hU0M_bv hUper_eq hFT1 hχ hχper ⟨Mχ, Mgrad, hMχ, hMgrad, hχbd⟩ hH0_int
  let ψ : ℝ → ℝ → ℝ := fun t x => etUnitPU x * χ t x
  have hψ_cd : ContDiff ℝ 1 (Function.uncurry ψ) :=
    (etUnitPU_contDiff.comp contDiff_snd).mul hχ
  have hψ_supp : ∃ K > 0, ∀ t x, K < |x| → ψ t x = 0 :=
    ⟨1, zero_lt_one, fun t x hx => by
      dsimp only [ψ]; rw [etUnitPU_supp x (fun h => by
        have : |x| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [h.1], h.2⟩; linarith), zero_mul]⟩
  have hF0M_m : Measurable (Function.uncurry F0M) := by
    have hset : MeasurableSet {p : ℝ × Vel | -(M : ℝ) - 1 / 2 ≤ p.1 ∧ p.1 < (M : ℝ) + 1 / 2} :=
      (measurableSet_le measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst measurable_const)
    exact Measurable.ite hset hF0m (hP.meas.comp measurable_snd)
  have hF0M_ev : ∀ x, IsTransverselyEven (F0M x) := fun x => by
    by_cases h : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
    · have heq : F0M x = F0per x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos h]
      rw [heq]; exact hF0ev x
    · have heq : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg h]
      rw [heq]; exact localMaxwellian_isTransverselyEven Ubar
  have hF0M_nn : ∀ x v, 0 ≤ F0M x v := fun x v => by
    dsimp only [F0M, truncKineticM]; split_ifs
    · exact hF0nn x v
    · exact (hP.pos v).le
  have hF0M_far : ∀ x, (M : ℝ) + 1 < |x| → ∀ v, F0M x v = μ v := fun x hx v => by
    dsimp only [F0M, truncKineticM]
    rw [if_neg (fun h => by
      have : |x| ≤ (M : ℝ) + 1 / 2 := abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩; linarith)]
  have hwk := ckEnt.thm2_3_weak_conv hT (by positivity : (0 : ℝ) < (M : ℝ) + 1)
    hF0M_m hF0M_ev hF0M_nn hF0M_far hF0M_k hψ_cd hψ_supp
  -- Identify the initial term and Euler production term!
  have hU0M_eq : (fun x => moments (F0M x)) = U0M := by
    funext x
    by_cases h : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
    · have heq : F0M x = F0per x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos h]
      dsimp only [U0M, truncEulerM, U0]; rw [if_pos h, heq]
    · have heq : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg h]
      dsimp only [U0M, truncEulerM]; rw [if_neg h, heq]
      exact moments_localMaxwellian hU
  have hinit_eq : (∫ x : ℝ, ψ 0 x * initialRelEntropy F0M (fun x => moments (F0M x)) x) =
      ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2), χ 0 x * initialRelEntropy F0per U0 x := by
    have h1 : (∫ x : ℝ, ψ 0 x * initialRelEntropy F0M (fun x => moments (F0M x)) x) =
        ∫ x : ℝ, etUnitPU x * (χ 0 x * initialRelEntropy F0per U0 x) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ Icc (-(1 / 2 : ℝ)) (3 / 4)
      · have hM_in : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 := by
          have : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have hF_eq : F0M x = F0per x := funext fun v => by dsimp [F0M, truncKineticM]; rw [if_pos hM_in]
        dsimp only [ψ, initialRelEntropy, U0]; rw [hF_eq]; ring
      · dsimp only [ψ]; rw [etUnitPU_supp x hx, zero_mul, zero_mul, zero_mul]
    rw [h1]
    have hper_H0 : IsPeriodic1D 1 (fun x => χ 0 x * initialRelEntropy F0per U0 x) := fun x => by
      dsimp only [initialRelEntropy, U0]; rw [hχper 0 x, hF0per x]
    exact etUnitPU_integral_periodic hper_H0 hH0_int
  have hprod_eq : (∫ p in (Icc 0 T ×ˢ univ), ψ p.1 p.2 ∂(ckEnt.eulerProdMeasure (fun x => moments (F0M x)))) =
      (∫ x : ℝ, ψ 0 x * eulerEntropy (Uper 0 x)) -
      (∫ x : ℝ, ψ T x * eulerEntropy (Uper T x)) +
      (∫ t in Icc 0 T, ∫ x : ℝ,
        (deriv (fun s => ψ s x) t * eulerEntropy (Uper t x) +
         deriv (fun y => ψ t y) x * eulerEntropyFlux (Uper t x))) := by
    rw [hU0M_eq]
    symm
    exact periodic_local_euler_prod_measure ck ckEnt hT hU0M_bv hUper_eq hψ_cd
      fun t x hx => by
        dsimp only [ψ]; rw [etUnitPU_supp x (fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩), zero_mul]
  dsimp only at hwk
  rw [hinit_eq, hprod_eq] at hwk
  -- Combine hwk with exponential error bound from hpart1 as (ε, ℓ) → (0+, 0+)!
  have herr_tendsto : Tendsto (fun p : ℝ × ℝ =>
      (∫ t in Icc 0 T, ∫ x in Icc (-(1 / 2 : ℝ)) (1 / 2),
        χ t x * (p.1⁻¹ * (exactCollisionDissipation (FT1 p.1 p.2 t x)).toReal)) -
      (∫ t in Icc 0 T, ∫ x : ℝ,
        ψ t x * (p.1⁻¹ * (exactCollisionDissipation
          (ck.boltzNonEq p.1 (if p.2 = 0 then F0M else kineticConv1D φ p.2 F0M) t x)).toReal)))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ))) (𝓝 0) := by
    let Bconst := Cunit * (1 + M0) * ((2 + T) * Mχ + T * 2 * (Mgrad + Mχ))
    have hB_exp : Tendsto (fun p : ℝ × ℝ => Bconst * Real.exp (-(αexp / (2 * p.1))))
        ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ))) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => -(αexp / (2 * ε))) (𝓝[>] (0 : ℝ)) atBot := by
        have hinv : Tendsto (fun ε : ℝ => (2 * ε)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
          (Tendsto.inv_tendsto_nhdsGT_zero (by
            have : Tendsto (fun ε : ℝ => 2 * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
              rw [tendsto_nhdsWithin_iff]
              refine ⟨?_, eventually_nhdsWithin_of_forall fun ε hε => mul_pos zero_lt_two hε⟩
              have hc : Continuous (fun ε : ℝ => 2 * ε) := by fun_prop
              have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
                (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
              rwa [mul_zero] at ht
            exact this))
        have hmul : Tendsto (fun ε : ℝ => αexp * (2 * ε)⁻¹) (𝓝[>] (0 : ℝ)) atTop :=
          Filter.Tendsto.const_mul_atTop hα hinv
        have hneg : Tendsto (fun ε : ℝ => -(αexp * (2 * ε)⁻¹)) (𝓝[>] (0 : ℝ)) atBot :=
          Filter.tendsto_neg_atTop_atBot.comp hmul
        exact hneg.congr fun ε => by rw [div_eq_mul_inv]
      have h2 : Tendsto (fun ε : ℝ => Bconst * Real.exp (-(αexp / (2 * ε)))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have he : Tendsto (fun ε : ℝ => Real.exp (-(αexp / (2 * ε)))) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          Real.tendsto_exp_atBot.comp h1
        have hm := he.const_mul Bconst
        rwa [mul_zero] at hm
      exact h2.comp tendsto_fst
    refine squeeze_zero_norm' ?_ hB_exp
    have hev1 : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ 1 :=
      Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
    have hev2 : ∀ᶠ ℓ : ℝ in 𝓝[≥] (0 : ℝ), 0 ≤ ℓ ∧ ℓ ≤ 1 :=
      Filter.Eventually.and self_mem_nhdsWithin
        (nhdsWithin_le_nhds (Iic_mem_nhds zero_lt_one))
    filter_upwards [hev1.prod_mk hev2] with ⟨ε, ℓ⟩ ⟨⟨hε, hε1⟩, ⟨hℓ, hℓ1⟩⟩
    obtain ⟨hFTm, hFMm, hFTper, hFTmild, hFMmild, hFTb, hFTinit, hFTcl⟩ := hFT1 hε hε1 hℓ hℓ1
    exact hpart1 hT hε hε1 hα hM0 hFTm hFMm hFTper hFTmild hFMmild
      hFTb hFTinit hFTcl hχ hχper Mχ Mgrad hMχ hMgrad hχbd
  have hsum := hwk.add herr_tendsto
  rw [add_zero] at hsum
  exact hsum.congr fun p => by ring

end HardSphereEuler
