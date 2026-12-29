-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.MainBridgeCore
import Mathlib

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

universe u

lemma micro_poly_weightQ_int {q : ℝ} (hq : 0 < q) (u : ℝ) :
    Integrable (fun v : Vel => (1 + ‖v‖ ^ 2) * (weightQ q u v)⁻¹) ∧
    Integrable (fun v : Vel => (1 + ‖v‖ ^ 2) ^ 2 * (weightQ q u v)⁻¹) := by
  have hq4 : 0 < q / 4 := by positivity
  have hq2 : 0 < q / 2 := by positivity
  have hg2 := micro_gaussian_integrable hq2
  have he1 : ‖e1‖ = 1 := by
    unfold e1
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hbase : ∀ w : Vel, 1 + ‖w + u • e1‖ ^ 2 ≤
      (1 + 2 * u ^ 2 + 2 / (q / 4)) * Real.exp ((q / 4) * ‖w‖ ^ 2) := by
    intro w
    have hnorm : ‖w + u • e1‖ ^ 2 ≤ 2 * ‖w‖ ^ 2 + 2 * u ^ 2 := by
      have htri : ‖w + u • e1‖ ≤ ‖w‖ + |u| := by
        calc ‖w + u • e1‖ ≤ ‖w‖ + ‖u • e1‖ := norm_add_le _ _
          _ = ‖w‖ + |u| := by rw [norm_smul, Real.norm_eq_abs, he1, mul_one]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖w‖ - |u|), sq_abs u]
    have hex1 : 1 ≤ Real.exp ((q / 4) * ‖w‖ ^ 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have hex2 : (q / 4) * ‖w‖ ^ 2 ≤ Real.exp ((q / 4) * ‖w‖ ^ 2) := by
      linarith [Real.add_one_le_exp ((q / 4) * ‖w‖ ^ 2)]
    have hw2 : ‖w‖ ^ 2 ≤ (q / 4)⁻¹ * Real.exp ((q / 4) * ‖w‖ ^ 2) := by
      rw [inv_mul_eq_div, le_div_iff₀ hq4, mul_comm]; exact hex2
    have hinv : 2 / (q / 4) = 2 * (q / 4)⁻¹ := by ring
    rw [hinv]
    nlinarith [sq_nonneg u]
  let Cp := 1 + 2 * u ^ 2 + 2 / (q / 4)
  have hCp : 0 < Cp := by dsimp [Cp]; positivity
  have hshift2 : Integrable (fun w : Vel =>
      (1 + ‖w + u • e1‖ ^ 2) ^ 2 * Real.exp (-(q * ‖w‖ ^ 2))) := by
    apply (hg2.const_mul (Cp ^ 2)).mono' (by fun_prop : Measurable _).aestronglyMeasurable
    filter_upwards with w
    rw [Real.norm_of_nonneg (by positivity)]
    have hsq := pow_le_pow_left₀ (by positivity) (hbase w) 2
    rw [mul_pow, ← Real.exp_natCast_mul] at hsq
    calc (1 + ‖w + u • e1‖ ^ 2) ^ 2 * Real.exp (-(q * ‖w‖ ^ 2))
        ≤ (Cp ^ 2 * Real.exp ((2 : ℕ) * (q / 4 * ‖w‖ ^ 2))) * Real.exp (-(q * ‖w‖ ^ 2)) :=
          mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le
      _ = Cp ^ 2 * Real.exp (-(q / 2 * ‖w‖ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have h2 : Integrable (fun v : Vel => (1 + ‖v‖ ^ 2) ^ 2 * (weightQ q u v)⁻¹) := by
    have hcomp := hshift2.comp_add_right (-(u • e1))
    refine hcomp.congr (Filter.Eventually.of_forall fun v => ?_)
    dsimp only [Function.comp_apply, weightQ]
    rw [neg_add_cancel_right, ← sub_eq_add_neg, ← Real.exp_neg]
  have h1 : Integrable (fun v : Vel => (1 + ‖v‖ ^ 2) * (weightQ q u v)⁻¹) := by
    apply h2.mono' (by unfold weightQ; fun_prop : Measurable _).aestronglyMeasurable
    filter_upwards with v
    change ‖(1 + ‖v‖ ^ 2) * (weightQ q u v)⁻¹‖ ≤ _
    have hw0 : 0 ≤ (weightQ q u v)⁻¹ := inv_nonneg.mpr (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) hw0)]
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ‖v‖]) hw0
  exact ⟨h1, h2⟩

lemma micro_vel_coord_le (v : Vel) :
    |v 0| ≤ 1 + ‖v‖ ^ 2 ∧ (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by
  have hv0 : |v 0| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
  exact ⟨by nlinarith [sq_nonneg (‖v‖ - 1)], by nlinarith [sq_nonneg ‖v‖]⟩

lemma micro_weightQ_moments_const {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq : 0 < q) :
    ∃ Cw > 0, ∀ {f : Vel → ℝ} {B : ℝ}, 0 ≤ B → Measurable f →
      (∀ᵐ v : Vel, weightQ q U.bulkVel v * |f v| ≤ B) →
      Integrable f ∧
      Integrable (fun v : Vel => v 0 * f v) ∧
      Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧
      (moments f).norm ≤ Cw * B := by
  obtain ⟨hi1, _⟩ := micro_poly_weightQ_int hq U.bulkVel
  let I := ∫ v : Vel, (1 + ‖v‖ ^ 2) * (weightQ q U.bulkVel v)⁻¹
  have hI : 0 ≤ I := integral_nonneg fun v =>
    mul_nonneg (by positivity) (inv_nonneg.mpr (Real.exp_pos _).le)
  refine ⟨3 * (I + 1), by positivity, ?_⟩
  intro f B hB hfm hfb
  have hdom : ∀ᵐ v : Vel, |f v| ≤ B * (weightQ q U.bulkVel v)⁻¹ := by
    filter_upwards [hfb] with v hv
    have hwp : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    rw [← div_eq_mul_inv, le_div_iff₀ hwp, mul_comm]
    exact hv
  have hcomp : ∀ (w : Vel → ℝ), Measurable w → (∀ v, |w v| ≤ 1 + ‖v‖ ^ 2) →
      Integrable (fun v => w v * f v) ∧ |∫ v : Vel, w v * f v| ≤ (I + 1) * B := by
    intro w hwm hwb
    have hi : Integrable (fun v => w v * f v) := by
      apply (hi1.const_mul B).mono' (hwm.mul hfm).aestronglyMeasurable
      filter_upwards [hdom] with v hv
      change ‖w v * f v‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      calc |w v| * |f v| ≤ (1 + ‖v‖ ^ 2) * (B * (weightQ q U.bulkVel v)⁻¹) :=
            mul_le_mul (hwb v) hv (abs_nonneg _) (by positivity)
        _ = B * ((1 + ‖v‖ ^ 2) * (weightQ q U.bulkVel v)⁻¹) := by ring
    refine ⟨hi, ?_⟩
    calc |∫ v : Vel, w v * f v| ≤ ∫ v : Vel, |w v * f v| := abs_integral_le_integral_abs
      _ ≤ ∫ v : Vel, B * ((1 + ‖v‖ ^ 2) * (weightQ q U.bulkVel v)⁻¹) := by
          apply integral_mono_ae hi.abs (hi1.const_mul B)
          filter_upwards [hdom] with v hv
          rw [abs_mul]
          calc |w v| * |f v| ≤ (1 + ‖v‖ ^ 2) * (B * (weightQ q U.bulkVel v)⁻¹) :=
                mul_le_mul (hwb v) hv (abs_nonneg _) (by positivity)
            _ = B * ((1 + ‖v‖ ^ 2) * (weightQ q U.bulkVel v)⁻¹) := by ring
      _ = B * I := integral_const_mul _ _
      _ ≤ (I + 1) * B := by nlinarith
  have h1 := hcomp (fun _ => 1) measurable_const (fun v => by simp [sq_nonneg])
  have h2 := hcomp (fun v => v 0) ((EuclideanSpace.proj 0).continuous.measurable)
    (fun v => (micro_vel_coord_le v).1)
  have h3 := hcomp (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2) (by fun_prop)
    (fun v => by rw [abs_of_nonneg (by positivity)]; exact (micro_vel_coord_le v).2)
  simp only [one_mul] at h1
  refine ⟨h1.1, h2.1, h3.1, ?_⟩
  change |∫ v : Vel, f v| + |∫ v : Vel, v 0 * f v| +
    |∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v| ≤ 3 * (I + 1) * B
  linarith [h1.2, h2.2, h3.2]

lemma micro_maxwellian_moments_int {U : EulerState} (hU : U.IsPhysical) :
    Integrable (localMaxwellian U) ∧
    Integrable (fun v : Vel => v 0 * localMaxwellian U v) ∧
    Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian U v) := by
  have ht := micro_temperature hU
  have hq : 0 < 1 / (4 * U.temp) := by positivity
  obtain ⟨_, _, hres⟩ := micro_weightQ_moments_const hU hq
  let c := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by have := hU.1; dsimp [c]; positivity
  have hb : ∀ᵐ v : Vel, weightQ (1 / (4 * U.temp)) U.bulkVel v * |localMaxwellian U v| ≤ c := by
    filter_upwards with v
    unfold localMaxwellian weightQ
    have hnn : 0 ≤ c * Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) := by positivity
    rw [abs_of_nonneg hnn, mul_left_comm, ← Real.exp_add]
    have hex : 1 / (4 * U.temp) * ‖v - U.bulkVel • e1‖ ^ 2 +
        -(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) ≤ 0 := by
      have h1 : 0 ≤ ‖v - U.bulkVel • e1‖ ^ 2 / (4 * U.temp) := by positivity
      have h2 : 1 / (4 * U.temp) * ‖v - U.bulkVel • e1‖ ^ 2 +
          -(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) =
          -(‖v - U.bulkVel • e1‖ ^ 2 / (4 * U.temp)) := by ring
      linarith
    calc c * Real.exp _ ≤ c * 1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hex) hc.le
      _ = c := mul_one _
  have h := hres hc.le (micro_maxwellian_meas U) hb
  exact ⟨h.1, h.2.1, h.2.2.1⟩

lemma micro_moments_add {f g : Vel → ℝ}
    (hf1 : Integrable f) (hf2 : Integrable (fun v => v 0 * f v))
    (hf3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v))
    (hg1 : Integrable g) (hg2 : Integrable (fun v => v 0 * g v))
    (hg3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * g v)) :
    moments (fun v => f v + g v) = moments f + moments g := by
  ext
  · exact integral_add hf1 hg1
  · change (∫ v : Vel, v 0 * (f v + g v)) = (∫ v : Vel, v 0 * f v) + (∫ v : Vel, v 0 * g v)
    simp_rw [mul_add]; exact integral_add hf2 hg2
  · change (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * (f v + g v)) =
      (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) + (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * g v)
    simp_rw [mul_add]; exact integral_add hf3 hg3

lemma micro_moments_sub {f g : Vel → ℝ}
    (hf1 : Integrable f) (hf2 : Integrable (fun v => v 0 * f v))
    (hf3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v))
    (hg1 : Integrable g) (hg2 : Integrable (fun v => v 0 * g v))
    (hg3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * g v)) :
    moments (fun v => f v - g v) = moments f - moments g := by
  ext
  · exact integral_sub hf1 hg1
  · change (∫ v : Vel, v 0 * (f v - g v)) = (∫ v : Vel, v 0 * f v) - (∫ v : Vel, v 0 * g v)
    simp_rw [mul_sub]; exact integral_sub hf2 hg2
  · change (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * (f v - g v)) =
      (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) - (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * g v)
    simp_rw [mul_sub]; exact integral_sub hf3 hg3

lemma micro_H_moments_const {U : EulerState} (hU : U.IsPhysical) :
    let μ := localMaxwellian U
    ∃ CH > 0, ∀ {f : Vel → ℝ}, Measurable f →
      Integrable (fun v : Vel => (f v) ^ 2 / μ v) →
      Integrable f ∧
      Integrable (fun v : Vel => v 0 * f v) ∧
      Integrable (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧
      (moments f).norm ≤ CH * normH μ f := by
  intro μ
  have ht := micro_temperature hU
  have hρ := hU.1
  have hμp : ∀ v, 0 < μ v := fun v => by
    dsimp [μ, localMaxwellian]; positivity
  let c := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by dsimp [c]; positivity
  have hq : 0 < 1 / (2 * U.temp) := by positivity
  obtain ⟨_, hi2⟩ := micro_poly_weightQ_int hq U.bulkVel
  let g : Vel → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ 2 * μ v
  have hgi : Integrable g := by
    have heq : g = fun v => c * ((1 + ‖v‖ ^ 2) ^ 2 * (weightQ (1 / (2 * U.temp)) U.bulkVel v)⁻¹) := by
      funext v; dsimp [g, μ, localMaxwellian, weightQ, c]
      rw [← Real.exp_neg]; ring_nf
    rw [heq]; exact hi2.const_mul c
  let I := ∫ v : Vel, g v
  have hI : 0 ≤ I := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hμp v).le
  let S := Real.sqrt (I + 1)
  have hS : 0 < S := Real.sqrt_pos.mpr (by linarith)
  refine ⟨3 * S, by positivity, ?_⟩
  intro f hfm hfi
  have hcomp : ∀ (w : Vel → ℝ), Measurable w → (∀ v, |w v| ≤ 1 + ‖v‖ ^ 2) →
      Integrable (fun v => w v * f v) ∧ |∫ v : Vel, w v * f v| ≤ S * normH μ f := by
    intro w hwm hwb
    have hamgm : ∀ (s : ℝ), 0 < s → ∀ v : Vel,
        |w v * f v| ≤ (s / 2) * g v + (1 / (2 * s)) * ((f v) ^ 2 / μ v) := by
      intro s hs v
      rw [abs_mul]
      have hμv := hμp v
      have hsq : 0 ≤ (s * |w v| * μ v - |f v|) ^ 2 := sq_nonneg _
      have hwsq : |w v| ^ 2 ≤ (1 + ‖v‖ ^ 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hwb v) 2
      have hmul : 2 * s * |w v| * |f v| * μ v ≤ s ^ 2 * g v * μ v + (f v) ^ 2 := by
        have h1 : s ^ 2 * |w v| ^ 2 * μ v ^ 2 ≤ s ^ 2 * g v * μ v := by
          dsimp [g]
          have : 0 ≤ s ^ 2 * μ v ^ 2 := by positivity
          nlinarith
        nlinarith [sq_abs (f v)]
      have hdiv := (div_le_div_iff_of_pos_right (show 0 < 2 * s * μ v by positivity)).mpr hmul
      calc |w v| * |f v| = (2 * s * |w v| * |f v| * μ v) / (2 * s * μ v) := by
            field_simp [hs.ne', hμv.ne']
        _ ≤ (s ^ 2 * g v * μ v + (f v) ^ 2) / (2 * s * μ v) := hdiv
        _ = (s / 2) * g v + (1 / (2 * s)) * ((f v) ^ 2 / μ v) := by
            field_simp [hs.ne', hμv.ne']
    have hi : Integrable (fun v => w v * f v) := by
      apply ((hgi.const_mul (1 / 2 : ℝ)).add (hfi.const_mul (1 / 2 : ℝ))).mono'
        (hwm.mul hfm).aestronglyMeasurable
      filter_upwards with v
      change ‖w v * f v‖ ≤ _
      rw [Real.norm_eq_abs]
      simpa using hamgm 1 zero_lt_one v
    refine ⟨hi, ?_⟩
    have hfor : ∀ s > 0, |∫ v : Vel, w v * f v| ≤
        (s / 2) * (I + 1) + (1 / (2 * s)) * (normH μ f) ^ 2 := by
      intro s hs
      have hsqH : (normH μ f) ^ 2 = ∫ v : Vel, (f v) ^ 2 / μ v :=
        Real.sq_sqrt (integral_nonneg fun v => div_nonneg (sq_nonneg _) (hμp v).le)
      calc |∫ v : Vel, w v * f v| ≤ ∫ v : Vel, |w v * f v| := abs_integral_le_integral_abs
        _ ≤ ∫ v : Vel, ((s / 2) * g v + (1 / (2 * s)) * ((f v) ^ 2 / μ v)) :=
            integral_mono hi.abs ((hgi.const_mul _).add (hfi.const_mul _)) (hamgm s hs)
        _ = (s / 2) * I + (1 / (2 * s)) * (normH μ f) ^ 2 := by
            rw [integral_add (hgi.const_mul _) (hfi.const_mul _),
              integral_const_mul, integral_const_mul, ← hsqH]
        _ ≤ (s / 2) * (I + 1) + (1 / (2 * s)) * (normH μ f) ^ 2 := by linarith
    rcases (Real.sqrt_nonneg (normHsq μ f)).eq_or_lt with h0 | hp
    · have hz : normH μ f = 0 := h0.symm
      rw [hz, mul_zero]
      apply le_of_forall_pos_le_add
      intro ε' hε'
      have hs : 0 < ε' / (I + 1) := by positivity
      have hle := hfor (ε' / (I + 1)) hs
      rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hle
      have : ε' / (I + 1) / 2 * (I + 1) = ε' / 2 := by field_simp [(show 0 < I + 1 by linarith).ne']
      linarith
    · have hnormp : 0 < normH μ f := hp
      have hs : 0 < normH μ f / S := div_pos hnormp hS
      have hle := hfor (normH μ f / S) hs
      have hS2 : S ^ 2 = I + 1 := Real.sq_sqrt (by linarith)
      have hcalc : (normH μ f / S) / 2 * (I + 1) +
          1 / (2 * (normH μ f / S)) * (normH μ f) ^ 2 = S * normH μ f := by
        rw [← hS2]; field_simp [hS.ne', hnormp.ne']; ring
      linarith
  have h1 := hcomp (fun _ => 1) measurable_const (fun v => by simp [sq_nonneg])
  have h2 := hcomp (fun v => v 0) ((EuclideanSpace.proj 0).continuous.measurable)
    (fun v => (micro_vel_coord_le v).1)
  have h3 := hcomp (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2) (by fun_prop)
    (fun v => by rw [abs_of_nonneg (by positivity)]; exact (micro_vel_coord_le v).2)
  simp only [one_mul] at h1
  refine ⟨h1.1, h2.1, h3.1, ?_⟩
  change |∫ v : Vel, f v| + |∫ v : Vel, v 0 * f v| +
    |∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v| ≤ 3 * S * normH μ f
  linarith [h1.2, h2.2, h3.2]

lemma micro_H_smallBV {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {β : ℝ} (hβ : 0 < β) :
    ∃ CBV > 0, ∀ {F0 : ℝ → Vel → ℝ} {d : ℝ}, 0 ≤ d →
      Measurable (Function.uncurry F0) →
      HasSmallKineticData (localMaxwellian Ubar) β F0 d →
      HasSmallBV Ubar (fun x => moments (F0 x)) (CBV * d) := by
  let μ := localMaxwellian Ubar
  obtain ⟨CH, hCH, hHm⟩ := micro_H_moments_const hU
  obtain ⟨hμ1, hμ2, hμ3⟩ := micro_maxwellian_moments_int hU
  have hμp : ∀ v, 0 < μ v := fun v => by
    have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
  refine ⟨3 * CH, by positivity, ?_⟩
  intro F0 d hd hFm hK
  obtain ⟨hiF, hiFF, hLpFin, hTVFin, hsum⟩ := hK
  have htoH : ∀ {g : Vel → ℝ}, Measurable g →
      Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) →
      Integrable (fun v => (g v) ^ 2 / μ v) ∧ normH μ g ≤ normHbeta μ β g := by
    intro g hgm hgi
    have hdom : ∀ v, (g v) ^ 2 / μ v ≤ Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v := fun v => by
      apply div_le_div_of_nonneg_right _ (hμp v).le
      have hex : 1 ≤ Real.exp (2 * β * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
      nlinarith [sq_nonneg (g v)]
    have hi : Integrable (fun v => (g v) ^ 2 / μ v) := by
      apply hgi.mono' ((hgm.pow_const 2).div (micro_maxwellian_meas Ubar)).aestronglyMeasurable
      filter_upwards with v
      change ‖(g v) ^ 2 / μ v‖ ≤ _
      rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
      exact hdom v
    exact ⟨hi, Real.sqrt_le_sqrt (integral_mono hi hgi hdom)⟩
  have hFx_m : ∀ x, Measurable (F0 x) := fun x =>
    hFm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hFx_int : ∀ x, Integrable (F0 x) ∧ Integrable (fun v => v 0 * F0 x v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F0 x v) ∧
      (moments (F0 x) - Ubar).norm ≤ CH * normHbeta μ β (fun v => F0 x v - μ v) := by
    intro x
    have hdiff := htoH ((hFx_m x).sub (micro_maxwellian_meas Ubar)) (hiF x)
    obtain ⟨hd1, hd2, hd3, hdn⟩ := hHm ((hFx_m x).sub (micro_maxwellian_meas Ubar)) hdiff.1
    have heq : F0 x = fun v => (F0 x v - μ v) + μ v := by funext v; ring
    have hf1 : Integrable (F0 x) := by rw [heq]; exact hd1.add hμ1
    have hf2 : Integrable (fun v => v 0 * F0 x v) := by
      have : (fun v => v 0 * F0 x v) = fun v => v 0 * (F0 x v - μ v) + v 0 * μ v := by funext v; ring
      rw [this]; exact hd2.add hμ2
    have hf3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F0 x v) := by
      have : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F0 x v) =
          fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (F0 x v - μ v) + (1 / 2 : ℝ) * ‖v‖ ^ 2 * μ v := by
        funext v; ring
      rw [this]; exact hd3.add hμ3
    have hsub : moments (F0 x) - Ubar = moments (fun v => F0 x v - μ v) := by
      have hm_eq := micro_moments_sub hf1 hf2 hf3 hμ1 hμ2 hμ3
      rw [moments_localMaxwellian hU] at hm_eq
      exact hm_eq.symm
    refine ⟨hf1, hf2, hf3, ?_⟩
    rw [hsub]
    exact hdn.trans (mul_le_mul_of_nonneg_left hdiff.2 hCH.le)
  have hFxy : ∀ x y, (moments (F0 x) - moments (F0 y)).norm ≤
      CH * normHbeta μ β (fun v => F0 x v - F0 y v) := by
    intro x y
    have hdiff := htoH ((hFx_m x).sub (hFx_m y)) (hiFF x y)
    obtain ⟨_, _, _, hdn⟩ := hHm ((hFx_m x).sub (hFx_m y)) hdiff.1
    have hsub : moments (F0 x) - moments (F0 y) = moments (fun v => F0 x v - F0 y v) :=
      (micro_moments_sub (hFx_int x).1 (hFx_int x).2.1 (hFx_int x).2.2.1
        (hFx_int y).1 (hFx_int y).2.1 (hFx_int y).2.2.1).symm
    rw [hsub]
    exact hdn.trans (mul_le_mul_of_nonneg_left hdiff.2 hCH.le)
  have hLp_le : eLpNorm (fun x => (moments (F0 x) - Ubar).norm) ⊤ volume ≤
      ENNReal.ofReal CH * eLpNorm (fun x => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume := by
    rw [eLpNorm_exponent_top, eLpNorm_exponent_top]
    have h1 : ∀ᵐ x : ℝ, ‖(moments (F0 x) - Ubar).norm‖ₑ ≤
        ENNReal.ofReal CH * ‖normHbeta μ β (fun v => F0 x v - μ v)‖ₑ := by
      filter_upwards with x
      have hnb0 : 0 ≤ normHbeta μ β (fun v => F0 x v - μ v) := Real.sqrt_nonneg _
      rw [micro_enorm_real, micro_enorm_real,
        abs_of_nonneg (eulerState_norm_nonneg _), abs_of_nonneg hnb0,
        ← ENNReal.ofReal_mul hCH.le]
      exact ENNReal.ofReal_le_ofReal (hFx_int x).2.2.2
    have h2 : essSup (fun x : ℝ => ‖(moments (F0 x) - Ubar).norm‖ₑ) volume ≤
        essSup (fun x : ℝ => ENNReal.ofReal CH * ‖normHbeta μ β (fun v => F0 x v - μ v)‖ₑ) volume :=
      essSup_mono_ae h1
    refine h2.trans ?_
    change limsup (fun x : ℝ => ENNReal.ofReal CH * ‖normHbeta μ β (fun v => F0 x v - μ v)‖ₑ) (ae volume) ≤ _
    exact Filter.limsup_le_of_le (by isBoundedDefault)
      (Filter.Eventually.mono ae_le_essSup fun x hx => mul_le_mul_of_nonneg_left hx zero_le)
    · exact (micro_H_meas (micro_maxwellian_meas Ubar) hFm).aestronglyMeasurable
    · have hmom_m : Measurable (fun x => (moments (F0 x)).ρ) ∧
          Measurable (fun x => (moments (F0 x)).m) ∧
          Measurable (fun x => (moments (F0 x)).E) := by
        refine ⟨hFm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
        · exact ((((EuclideanSpace.proj 0).continuous.measurable).comp measurable_snd).mul hFm).stronglyMeasurable.integral_prod_right'.measurable
        · exact ((measurable_const.mul (measurable_snd.norm.pow_const 2)).mul hFm).stronglyMeasurable.integral_prod_right'.measurable
      have hnorm_m : Measurable (fun x => (moments (F0 x) - Ubar).norm) := by
        unfold EulerState.norm
        exact (((hmom_m.1.sub measurable_const).abs).add ((hmom_m.2.1.sub measurable_const).abs)).add
          ((hmom_m.2.2.sub measurable_const).abs)
      exact hnorm_m.aestronglyMeasurable
  have hcomp_tv : ∀ (proj : EulerState → ℝ), (∀ a b, |proj a - proj b| ≤ (a - b).norm) →
      eVariationOn (fun x => proj (moments (F0 x))) Set.univ ≤
        ENNReal.ofReal CH * kineticTV μ β F0 Set.univ := by
    intro proj hproj
    unfold eVariationOn
    refine iSup_le fun p => ?_
    let q : Fin (p.1 + 1) → ℝ := fun k => p.2.1 k.1
    have hqm : Monotone q := fun i j hij => p.2.2.1 hij
    have hsum_fin : (∑ i ∈ Finset.range p.1,
        edist (proj (moments (F0 (p.2.1 (i + 1))))) (proj (moments (F0 (p.2.1 i))))) =
        ∑ i : Fin p.1, edist (proj (moments (F0 (q i.succ)))) (proj (moments (F0 (q i.castSucc)))) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        edist (proj (moments (F0 (p.2.1 (i + 1))))) (proj (moments (F0 (p.2.1 i)))))]
      rfl
    rw [hsum_fin]
    calc ∑ i : Fin p.1, edist (proj (moments (F0 (q i.succ)))) (proj (moments (F0 (q i.castSucc))))
        ≤ ∑ i : Fin p.1, ENNReal.ofReal CH *
            ENNReal.ofReal (normHbeta μ β (fun v => F0 (q i.succ) v - F0 (q i.castSucc) v)) := by
          apply Finset.sum_le_sum; intro i _
          rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_mul hCH.le]
          exact ENNReal.ofReal_le_ofReal ((hproj _ _).trans (hFxy _ _))
      _ = ENNReal.ofReal CH * ∑ i : Fin p.1,
            ENNReal.ofReal (normHbeta μ β (fun v => F0 (q i.succ) v - F0 (q i.castSucc) v)) := by
          rw [Finset.mul_sum]
      _ ≤ ENNReal.ofReal CH * kineticTV μ β F0 Set.univ := by
          apply mul_le_mul_of_nonneg_left _ zero_le
          unfold kineticTV
          exact le_iSup_of_le p.1 (le_iSup_of_le q (le_iSup_of_le hqm
            (le_iSup_of_le (fun _ => Set.mem_univ _) le_rfl)))
  have htvρ := hcomp_tv EulerState.ρ (fun a b => by
    change |a.ρ - b.ρ| ≤ |a.ρ - b.ρ| + |a.m - b.m| + |a.E - b.E|; linarith [abs_nonneg (a.m - b.m), abs_nonneg (a.E - b.E)])
  have htvm := hcomp_tv EulerState.m (fun a b => by
    change |a.m - b.m| ≤ |a.ρ - b.ρ| + |a.m - b.m| + |a.E - b.E|; linarith [abs_nonneg (a.ρ - b.ρ), abs_nonneg (a.E - b.E)])
  have htvE := hcomp_tv EulerState.E (fun a b => by
    change |a.E - b.E| ≤ |a.ρ - b.ρ| + |a.m - b.m| + |a.E - b.E|; linarith [abs_nonneg (a.ρ - b.ρ), abs_nonneg (a.m - b.m)])
  have hTV_le : eulerTV (fun x => moments (F0 x)) Set.univ ≤
      3 * (ENNReal.ofReal CH * kineticTV μ β F0 Set.univ) := by
    unfold eulerTV
    calc eVariationOn (fun x => (moments (F0 x)).ρ) Set.univ +
          eVariationOn (fun x => (moments (F0 x)).m) Set.univ +
          eVariationOn (fun x => (moments (F0 x)).E) Set.univ
        ≤ ENNReal.ofReal CH * kineticTV μ β F0 Set.univ +
          ENNReal.ofReal CH * kineticTV μ β F0 Set.univ +
          ENNReal.ofReal CH * kineticTV μ β F0 Set.univ :=
            add_le_add (add_le_add htvρ htvm) htvE
      _ = _ := by ring
  have hLp_ne : eLpNorm (fun x => (moments (F0 x) - Ubar).norm) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLpFin) hLp_le
  have hTV_ne : eulerTV (fun x => moments (F0 x)) Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTVFin)) hTV_le
  refine ⟨hLp_ne, hTV_ne, ?_⟩
  unfold smallBVNorm
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hLpFin) hLp_le
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by norm_num) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hTVFin)) hTV_le
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH.le] at h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_mul, ENNReal.toReal_ofReal hCH.le] at h2
  have hnn1 : 0 ≤ (eLpNorm (fun x => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume).toReal :=
    ENNReal.toReal_nonneg
  change (eLpNorm (fun x => (moments (F0 x) - Ubar).norm) ⊤ volume).toReal +
    (eulerTV (fun x => moments (F0 x)) Set.univ).toReal ≤ 3 * CH * d
  unfold normLinfXHbeta at hsum
  nlinarith

lemma micro_periodized_tail_ae {q ubar κ R0 Λ T L ε A : ℝ}
    (hκ : 0 < κ) (hΛ : 0 < Λ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hL : 0 < L) (hA : 0 ≤ A)
    (hsize1 : 4 * (R0 + Λ * T) ≤ L) (hsize2 : 4 / κ ≤ L)
    {g : ℝ → ℝ → Vel → ℝ}
    (hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      Real.exp (extConeWeight κ R0 Λ t p.1 / ε) *
        weightQ q ubar p.2 * |g t p.1 p.2| ≤ A) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
      weightQ q ubar p.2 * |periodizedSum L g t p.1 p.2 - g t p.1 p.2| ≤
        4 * A * Real.exp (-(κ / 4 * L / ε)) := by
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ k : ℤ,
      Real.exp (extConeWeight κ R0 Λ t (p.1 - (k : ℝ) * L) / ε) *
        weightQ q ubar p.2 * |g t (p.1 - (k : ℝ) * L) p.2| ≤ A := by
    rw [ae_all_iff]
    intro k
    let f : ℝ × Vel → ℝ × Vel := fun p => (p.1 - (k : ℝ) * L, p.2)
    have hmp : MeasurePreserving f volume volume := by
      have hx : MeasurePreserving (fun x : ℝ => x + -((k : ℝ) * L)) volume volume :=
        measurePreserving_add_right volume (-((k : ℝ) * L))
      have hprod := hx.prod (MeasurePreserving.id (volume : Measure Vel))
      rw [Measure.volume_eq_prod]
      simpa only [f, Prod.map_def, sub_eq_add_neg, id_eq] using hprod
    exact hmp.quasiMeasurePreserving.ae (hdec t ht)
  let r := Real.exp (-(κ / 4 * L / ε))
  have hr0 : 0 < r := Real.exp_pos _
  have hr_half : r ≤ 1 / 2 := by
    have h1 : 1 ≤ κ / 4 * L / ε := by
      have hnum : 1 ≤ κ / 4 * L := by
        have := (div_le_iff₀ hκ).mp hsize2
        linarith
      rw [le_div_iff₀ hε]; linarith
    have hexp : r ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hinv : Real.exp (-1) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he2
    exact hexp.trans hinv
  have hr1 : r < 1 := by linarith
  have hr_sum := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) < 1 by norm_num)).mul_left (A * r)
  filter_upwards [hall] with p hp hx
  have hw : 0 < weightQ q ubar p.2 := Real.exp_pos _
  let f : ℤ → ℝ := fun k => g t (p.1 - (k : ℝ) * L) p.2
  have hterm : ∀ k : ℤ, k ≠ 0 →
      weightQ q ubar p.2 * |f k| ≤ A * r * (1 / 2 : ℝ) ^ (k.natAbs - 1) := by
    intro k hk
    have hk1 : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
    have hk1r : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk1
    have hk_abs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hdist : ((k.natAbs : ℝ) - 1 / 2) * L ≤ |p.1 - (k : ℝ) * L| := by
      have htri := abs_sub_abs_le_abs_sub ((k : ℝ) * L) p.1
      rw [abs_sub_comm, abs_mul, hk_abs, abs_of_pos hL] at htri
      linarith
    have hcone : (k.natAbs : ℝ) * (κ / 4 * L) ≤ extConeWeight κ R0 Λ t (p.1 - (k : ℝ) * L) := by
      unfold extConeWeight
      have hΛt : R0 + Λ * t ≤ L / 4 := by nlinarith [ht.2]
      have harg : (k.natAbs : ℝ) * (L / 4) ≤ |p.1 - (k : ℝ) * L| - R0 - Λ * t := by
        nlinarith [mul_nonneg hL.le (sub_nonneg.mpr hk1r)]
      calc (k.natAbs : ℝ) * (κ / 4 * L) = κ * ((k.natAbs : ℝ) * (L / 4)) := by ring
        _ ≤ κ * (|p.1 - (k : ℝ) * L| - R0 - Λ * t) := mul_le_mul_of_nonneg_left harg hκ.le
        _ ≤ κ * max (|p.1 - (k : ℝ) * L| - R0 - Λ * t) 0 :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) hκ.le
    have hex_le : Real.exp ((k.natAbs : ℝ) * (κ / 4 * L / ε)) ≤
        Real.exp (extConeWeight κ R0 Λ t (p.1 - (k : ℝ) * L) / ε) := by
      apply Real.exp_le_exp.mpr
      have : (k.natAbs : ℝ) * (κ / 4 * L / ε) = ((k.natAbs : ℝ) * (κ / 4 * L)) / ε := by ring
      rw [this]; exact div_le_div_of_nonneg_right hcone hε.le
    have h1 : Real.exp ((k.natAbs : ℝ) * (κ / 4 * L / ε)) * (weightQ q ubar p.2 * |f k|) ≤ A := by
      calc Real.exp ((k.natAbs : ℝ) * (κ / 4 * L / ε)) * (weightQ q ubar p.2 * |f k|)
          ≤ Real.exp (extConeWeight κ R0 Λ t (p.1 - (k : ℝ) * L) / ε) *
              (weightQ q ubar p.2 * |f k|) :=
            mul_le_mul_of_nonneg_right hex_le (mul_nonneg hw.le (abs_nonneg _))
        _ = Real.exp (extConeWeight κ R0 Λ t (p.1 - (k : ℝ) * L) / ε) *
              weightQ q ubar p.2 * |f k| := by ring
        _ ≤ A := hp k
    have h2 : weightQ q ubar p.2 * |f k| ≤ A * r ^ k.natAbs := by
      rw [show r ^ k.natAbs = Real.exp (-((k.natAbs : ℝ) * (κ / 4 * L / ε))) by
        dsimp [r]; rw [← Real.exp_natCast_mul]; congr 1; ring]
      rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
      exact h1
    have hpow : r ^ k.natAbs ≤ r * (1 / 2 : ℝ) ^ (k.natAbs - 1) := by
      have hsplit : k.natAbs = (k.natAbs - 1) + 1 := (Nat.sub_add_cancel hk1).symm
      conv_lhs => rw [hsplit, pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0.le hr_half _) hr0.le
    exact h2.trans ((mul_le_mul_of_nonneg_left hpow hA).trans_eq (by ring))
  have hside : ∀ (s : Finset ℤ),
      (∀ i ∈ s, ∀ j ∈ s, i.natAbs - 1 = j.natAbs - 1 → i = j) →
      (∀ k ∈ s, k ≠ 0) →
      ∑ k ∈ s, weightQ q ubar p.2 * |f k| ≤ 2 * (A * r) := by
    intro s hinj hne
    calc ∑ k ∈ s, weightQ q ubar p.2 * |f k|
        ≤ ∑ k ∈ s, A * r * (1 / 2 : ℝ) ^ (k.natAbs - 1) :=
          Finset.sum_le_sum fun k hk => hterm k (hne k hk)
      _ = ∑ n ∈ s.image (fun k : ℤ => k.natAbs - 1), A * r * (1 / 2 : ℝ) ^ n := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑' n : ℕ, A * r * (1 / 2 : ℝ) ^ n :=
          hr_sum.summable.sum_le_tsum _ (fun _ _ => by positivity)
      _ = 2 * (A * r) := by rw [hr_sum.tsum_eq]; ring
  have hfin : ∀ (s : Finset ℤ), 0 ∉ s →
      weightQ q ubar p.2 * ∑ k ∈ s, |f k| ≤ 4 * (A * r) := by
    intro s hs0
    rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 < k)]
    have hp1 : ∑ k ∈ s.filter (fun k : ℤ => 0 < k), weightQ q ubar p.2 * |f k| ≤ 2 * (A * r) := by
      apply hside
      · intro i hi j hj hij
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        omega
      · intro k hk; exact ne_of_gt (Finset.mem_filter.mp hk).2
    have hm1 : ∑ k ∈ s.filter (fun k : ℤ => ¬0 < k), weightQ q ubar p.2 * |f k| ≤ 2 * (A * r) := by
      apply hside
      · intro i hi j hj hij
        obtain ⟨his, hi'⟩ := Finset.mem_filter.mp hi
        obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
        have hi0 : i ≠ 0 := fun h => hs0 (h ▸ his)
        have hj0 : j ≠ 0 := fun h => hs0 (h ▸ hjs)
        omega
      · intro k hk; exact fun h => hs0 (h ▸ (Finset.mem_filter.mp hk).1)
    linarith
  have hall_s : ∀ s : Finset ℤ,
      ∑ k ∈ s, |f k| ≤ (4 * (A * r) + weightQ q ubar p.2 * |f 0|) / weightQ q ubar p.2 := by
    intro s
    rw [le_div_iff₀ hw, mul_comm]
    by_cases hs : 0 ∈ s
    · rw [← Finset.sum_erase_add _ _ hs, mul_add]
      exact add_le_add_left (hfin (s.erase 0) (Finset.notMem_erase _ _)) _
    · exact (hfin s hs).trans (le_add_of_nonneg_right (mul_nonneg hw.le (abs_nonneg _)))
  have hsum : Summable f := (summable_of_sum_le (fun _ => abs_nonneg _) hall_s).of_abs
  have htend : Tendsto (fun s : Finset ℤ => weightQ q ubar p.2 * |(∑ k ∈ s, f k) - f 0|)
      atTop (𝓝 (weightQ q ubar p.2 * |(∑' k : ℤ, f k) - f 0|)) :=
    (hsum.hasSum.sub_const (f 0)).abs.const_mul (weightQ q ubar p.2)
  have hev : ∀ᶠ s : Finset ℤ in atTop,
      weightQ q ubar p.2 * |(∑ k ∈ s, f k) - f 0| ≤ 4 * (A * r) := by
    filter_upwards [Filter.eventually_ge_atTop ({0} : Finset ℤ)] with s hs
    have h0 : (0 : ℤ) ∈ s := hs (Finset.mem_singleton_self 0)
    rw [← Finset.sum_erase_add _ _ h0, add_sub_cancel_right]
    calc weightQ q ubar p.2 * |∑ k ∈ s.erase 0, f k|
        ≤ weightQ q ubar p.2 * ∑ k ∈ s.erase 0, |f k| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le
      _ ≤ 4 * (A * r) := hfin (s.erase 0) (Finset.notMem_erase _ _)
  have hlim := le_of_tendsto htend hev
  have hf0 : f 0 = g t p.1 p.2 := by simp [f]
  change weightQ q ubar p.2 * |(∑' k : ℤ, f k) - g t p.1 p.2| ≤ 4 * A * r
  rw [← hf0]
  linarith

lemma micro_wrapL_integral {L : ℝ} (hL : 0 < L) {f : ℝ → ℝ}
    (hm : Measurable f) (hi : IntegrableOn f (Set.Icc (-(L / 2)) (L / 2)) volume) :
    (∫ x in unitCube3, f (if x 0 < 1 / 2 then L * x 0 else L * x 0 - L)) =
      L⁻¹ * ∫ y in Set.Icc (-(L / 2)) (L / 2), f y := by
  let g : ℝ → ℝ := fun u => f (if u < 1 / 2 then L * u else L * u - L)
  have hgm : Measurable g := by
    dsimp [g]
    exact hm.comp (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (measurable_const.mul measurable_id) ((measurable_const.mul measurable_id).sub measurable_const))
  rw [micro_cube_projection g hgm]
  have hsplit : Set.Ico (0 : ℝ) 1 = Set.Ico 0 (1 / 2) ∪ Set.Ico (1 / 2) 1 := by
    ext u; simp only [Set.mem_Ico, Set.mem_union]; constructor
    · intro ⟨h0, h1⟩; rcases lt_or_ge u (1 / 2) with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisj : Disjoint (Set.Ico (0 : ℝ) (1 / 2)) (Set.Ico (1 / 2) 1) := by
    rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
  have hi_right : IntegrableOn f (Set.Ico 0 (L / 2)) volume :=
    hi.mono_set (fun y hy => ⟨by linarith [hy.1], hy.2.le⟩)
  have hi_left : IntegrableOn f (Set.Ico (-(L / 2)) 0) volume :=
    hi.mono_set (fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
  have hscale : ∀ (a b : ℝ), IntegrableOn f (Set.Ico (L * a) (L * b)) volume →
      IntegrableOn (fun u => f (L * u)) (Set.Ico a b) volume ∧
      (∫ u in Set.Ico a b, f (L * u)) = L⁻¹ * ∫ y in Set.Ico (L * a) (L * b), f y := by
    intro a b hfab
    open scoped Pointwise in
    have hsmul : L • Set.Ico a b = Set.Ico (L * a) (L * b) := by
      ext y; rw [Set.mem_smul_set_iff_inv_smul_mem₀ hL.ne', smul_eq_mul, inv_mul_eq_div,
        Set.mem_Ico, Set.mem_Ico, le_div_iff₀ hL, div_lt_iff₀ hL, mul_comm a L, mul_comm b L]
    have hInt : IntegrableOn (fun u => f (L * u)) (Set.Ico a b) volume := by
      rw [← integrable_indicator_iff measurableSet_Ico]
      have hind : (Set.Ico a b).indicator (fun u => f (L * u)) =
          fun u => ((Set.Ico (L * a) (L * b)).indicator f) (L * u) := by
        ext u; by_cases hu : u ∈ Set.Ico a b
        · have hLu : L * u ∈ Set.Ico (L * a) (L * b) :=
            ⟨mul_le_mul_of_nonneg_left hu.1 hL.le, mul_lt_mul_of_pos_left hu.2 hL⟩
          rw [Set.indicator_of_mem hu, Set.indicator_of_mem hLu]
        · have hLu : L * u ∉ Set.Ico (L * a) (L * b) := by
            intro h; apply hu; exact ⟨le_of_mul_le_mul_left h.1 hL, lt_of_mul_lt_mul_left h.2 hL.le⟩
          rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem hLu]
      rw [hind]
      exact ((integrable_indicator_iff measurableSet_Ico).mpr hfab).comp_mul_left' hL.ne'
    refine ⟨hInt, ?_⟩
    have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure ℝ) f (Set.Ico a b) hL
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, hsmul] using h
  have h1 := hscale 0 (1 / 2) (by simpa only [mul_zero, mul_one_div] using hi_right)
  have h2 := hscale (-(1 / 2)) 0 (by
    simpa only [mul_neg, mul_one_div, mul_zero] using hi_left)
  have hg1_eq : Set.EqOn g (fun u => f (L * u)) (Set.Ico 0 (1 / 2)) :=
    fun u hu => by dsimp [g]; rw [if_pos hu.2]
  have hg2_eq : Set.EqOn g (fun u => f (L * (u + (-1)))) (Set.Ico (1 / 2) 1) :=
    fun u hu => by
      dsimp [g]; rw [if_neg (not_lt.mpr hu.1)]; congr 1; ring
  have hshift_int : IntegrableOn (fun u => f (L * (u + (-1)))) (Set.Ico (1 / 2) 1) volume ∧
      (∫ u in Set.Ico (1 / 2) 1, f (L * (u + (-1)))) =
        ∫ u in Set.Ico (-(1 / 2)) 0, f (L * u) := by
    have hi2 : IntegrableOn (fun u => f (L * (u + (-1)))) (Set.Ico (1 / 2) 1) volume := by
      rw [← integrable_indicator_iff measurableSet_Ico]
      have hind : (Set.Ico (1 / 2) 1).indicator (fun u => f (L * (u + (-1)))) =
          ((Set.Ico (-(1 / 2)) 0).indicator (fun u => f (L * u))) ∘ (fun u => u + (-1)) := by
        ext u; simp only [Function.comp_apply, Set.indicator, Set.mem_Ico]
        by_cases hu : 1 / 2 ≤ u ∧ u < 1
        · rw [if_pos hu, if_pos ⟨by linarith, by linarith⟩]
        · rw [if_neg hu, if_neg (by intro ⟨a, b⟩; exact hu ⟨by linarith, by linarith⟩)]
      rw [hind]
      exact ((integrable_indicator_iff measurableSet_Ico).mpr h2.1).comp_add_right (-1)
    refine ⟨hi2, ?_⟩
    rw [← integral_indicator measurableSet_Ico, ← integral_indicator measurableSet_Ico]
    have hind : (Set.Ico (1 / 2) 1).indicator (fun u => f (L * (u + (-1)))) =
        fun u => (Set.Ico (-(1 / 2)) 0).indicator (fun w => f (L * w)) (u + (-1)) := by
      ext u; simp only [Set.indicator, Set.mem_Ico]
      by_cases hu : 1 / 2 ≤ u ∧ u < 1
      · rw [if_pos hu, if_pos ⟨by linarith, by linarith⟩]
      · rw [if_neg hu, if_neg (by intro ⟨a, b⟩; exact hu ⟨by linarith, by linarith⟩)]
    rw [hind, integral_add_right_eq_self]
  have hgi1 : IntegrableOn g (Set.Ico 0 (1 / 2)) volume := h1.1.congr_fun hg1_eq.symm measurableSet_Ico
  have hgi2 : IntegrableOn g (Set.Ico (1 / 2) 1) volume :=
    hshift_int.1.congr_fun hg2_eq.symm measurableSet_Ico
  rw [hsplit, setIntegral_union hdisj measurableSet_Ico hgi1 hgi2,
    setIntegral_congr_fun measurableSet_Ico hg1_eq,
    setIntegral_congr_fun measurableSet_Ico hg2_eq,
    h1.2, hshift_int.2, h2.2]
  simp only [mul_zero, mul_one_div, mul_neg]
  rw [← mul_add, add_comm]
  have hsplitL : Set.Ico (-(L / 2)) (L / 2) = Set.Ico (-(L / 2)) 0 ∪ Set.Ico 0 (L / 2) := by
    ext y; simp only [Set.mem_Ico, Set.mem_union]; constructor
    · intro ⟨h0, h1⟩; rcases lt_or_ge y 0 with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩) <;> constructor <;> linarith
  have hdisjL : Disjoint (Set.Ico (-(L / 2)) 0) (Set.Ico 0 (L / 2)) := by
    rw [Set.disjoint_left]; intro y h1 h2; linarith [h1.2, h2.1]
  rw [← setIntegral_union hdisjL measurableSet_Ico hi_left hi_right, ← hsplitL,
    integral_Icc_eq_integral_Ioc, integral_Ico_eq_integral_Ioc]

lemma micro_localMaxwellian_comp_meas {U : ℝ → EulerState}
    (hρ : Measurable (fun x => (U x).ρ))
    (hm : Measurable (fun x => (U x).m))
    (hE : Measurable (fun x => (U x).E)) :
    Measurable (Function.uncurry (fun x v => localMaxwellian (U x) v)) := by
  have hρp : Measurable (fun p : ℝ × Vel => (U p.1).ρ) := hρ.comp measurable_fst
  have hmp : Measurable (fun p : ℝ × Vel => (U p.1).m) := hm.comp measurable_fst
  have hEp : Measurable (fun p : ℝ × Vel => (U p.1).E) := hE.comp measurable_fst
  have htemp : Measurable (fun p : ℝ × Vel => (U p.1).temp) := by
    unfold EulerState.temp
    exact (((measurable_const.mul hρp).mul hEp).sub (hmp.pow_const 2)).div
      (measurable_const.mul (hρp.pow_const 2))
  have hbulk : Measurable (fun p : ℝ × Vel => (U p.1).bulkVel) := by
    unfold EulerState.bulkVel
    exact hmp.div hρp
  have hcoef : Measurable (fun p : ℝ × Vel =>
      (U p.1).ρ / (2 * Real.pi * (U p.1).temp) ^ ((3 : ℝ) / 2)) :=
    hρp.div ((measurable_const.mul htemp).pow_const _)
  have hexp : Measurable (fun p : ℝ × Vel =>
      Real.exp (-(‖p.2 - (U p.1).bulkVel • e1‖ ^ 2) / (2 * (U p.1).temp))) := by
    have hdiff : Measurable (fun p : ℝ × Vel => p.2 - (U p.1).bulkVel • e1) :=
      measurable_snd.sub (hbulk.smul measurable_const)
    exact Real.continuous_exp.measurable.comp
      ((hdiff.norm.pow_const 2).neg.div (measurable_const.mul htemp))
  exact hcoef.mul hexp

lemma micro_euler_conv_props {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ d : ℝ}
    (hℓ : 0 < ℓ) (hd : 0 ≤ d) {U0 : ℝ → EulerState}
    (hmeas : Measurable (fun x => (U0 x).ρ) ∧ Measurable (fun x => (U0 x).m) ∧
      Measurable (fun x => (U0 x).E))
    (hpt : ∀ x, (U0 x - Ubar).norm ≤ d) :
    (∀ x, (eulerConv1D φ ℓ U0 x - Ubar).norm ≤ 3 * d) ∧
    (∀ x, DifferentiableAt ℝ (fun y => (eulerConv1D φ ℓ U0 y).ρ) x ∧
          DifferentiableAt ℝ (fun y => (eulerConv1D φ ℓ U0 y).m) x ∧
          DifferentiableAt ℝ (fun y => (eulerConv1D φ ℓ U0 y).E) x ∧
          |deriv (fun y => (eulerConv1D φ ℓ U0 y).ρ) x| +
          |deriv (fun y => (eulerConv1D φ ℓ U0 y).m) x| +
          |deriv (fun y => (eulerConv1D φ ℓ U0 y).E) x| ≤
            3 * (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d) := by
  let k := scaledMollifier φ ℓ
  have hk0 : ∀ z, 0 ≤ k z := fun z => mul_nonneg (inv_nonneg.mpr hℓ.le) (hφ.nonneg _)
  have hk1 : (∫ z : ℝ, k z) = 1 := micro_kernel_mass hφ hℓ
  obtain ⟨hkc, hk, hdi, hdn⟩ := micro_kernel_deriv hφ hℓ
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hscalar : ∀ (f : ℝ → ℝ) (a : ℝ), Measurable f → (∀ x, |f x - a| ≤ d) →
      (∀ x, |conv1D φ ℓ f x - a| ≤ d) ∧
      (∀ x, DifferentiableAt ℝ (conv1D φ ℓ f) x ∧
        |deriv (conv1D φ ℓ f) x| ≤ (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d) := by
    intro f a hfm hfb
    have hrep : ∀ x, conv1D φ ℓ f x = ∫ z : ℝ, k z * f (x - z) := fun x => by
      unfold conv1D
      simpa only [sub_sub_cancel] using
        integral_sub_left_eq_self (fun z : ℝ => k z * f (x - z)) volume x
    constructor
    · intro x; rw [hrep x]
      exact micro_kernel_average hk0 hk1 (hfm.comp (measurable_const.sub measurable_id)) hd
        (fun z => hfb (x - z))
    · intro x
      let g : ℝ → ℝ := fun y => f y - a
      have hgm : Measurable g := hfm.sub measurable_const
      have hloc : LocallyIntegrable g volume := fun y =>
        ⟨Set.Icc (y - 1) (y + 1), Icc_mem_nhds (by linarith) (by linarith),
          (integrable_const d).mono' hgm.aestronglyMeasurable
            (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hfb z)⟩
      have hi : ∀ (u : ℝ → ℝ), Integrable u → ∀ y : ℝ, Integrable (fun z => u z * g (y - z)) :=
        fun u hu y => (hu.abs.mul_const d).mono'
          (hu.aestronglyMeasurable.mul (hgm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun z => by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _))
      have he : conv1D φ ℓ f = fun y => (∫ z : ℝ, k z * g (y - z)) + a := by
        funext y; rw [hrep y]
        calc (∫ z : ℝ, k z * f (y - z)) = ∫ z : ℝ, (k z * g (y - z) + k z * a) :=
              integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp [g]; ring)
          _ = _ := by rw [integral_add (hi k hki y) (hki.mul_const a), integral_mul_const, hk1, one_mul]
      have hconv : HasDerivAt (fun y => ∫ z : ℝ, k z * g (y - z))
          (∫ z : ℝ, deriv k z * g (x - z)) x :=
        hkc.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hk hloc x
      have hdv := hconv.add_const a
      rw [he]
      refine ⟨hdv.differentiableAt, ?_⟩
      rw [hdv.deriv]
      have hi' := hi (deriv k) hdi x
      calc |∫ z : ℝ, deriv k z * g (x - z)| ≤ ∫ z : ℝ, |deriv k z * g (x - z)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ z : ℝ, |deriv k z| * d := integral_mono hi'.abs (hdi.abs.mul_const d) fun z => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hfb _) (abs_nonneg _)
        _ = (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d := by rw [integral_mul_const, hdn]
  have hρ := hscalar (fun y => (U0 y).ρ) Ubar.ρ hmeas.1 (fun x => by
    have h1 : |(U0 x).ρ - Ubar.ρ| + |(U0 x).m - Ubar.m| + |(U0 x).E - Ubar.E| ≤ d := hpt x
    linarith [abs_nonneg ((U0 x).m - Ubar.m), abs_nonneg ((U0 x).E - Ubar.E)])
  have hm := hscalar (fun y => (U0 y).m) Ubar.m hmeas.2.1 (fun x => by
    have h1 : |(U0 x).ρ - Ubar.ρ| + |(U0 x).m - Ubar.m| + |(U0 x).E - Ubar.E| ≤ d := hpt x
    linarith [abs_nonneg ((U0 x).ρ - Ubar.ρ), abs_nonneg ((U0 x).E - Ubar.E)])
  have hE := hscalar (fun y => (U0 y).E) Ubar.E hmeas.2.2 (fun x => by
    have h1 : |(U0 x).ρ - Ubar.ρ| + |(U0 x).m - Ubar.m| + |(U0 x).E - Ubar.E| ≤ d := hpt x
    linarith [abs_nonneg ((U0 x).ρ - Ubar.ρ), abs_nonneg ((U0 x).m - Ubar.m)])
  refine ⟨fun x => ?_, fun x => ⟨(hρ.2 x).1, (hm.2 x).1, (hE.2 x).1, ?_⟩⟩
  · change |conv1D φ ℓ (fun y => (U0 y).ρ) x - Ubar.ρ| +
      |conv1D φ ℓ (fun y => (U0 y).m) x - Ubar.m| +
      |conv1D φ ℓ (fun y => (U0 y).E) x - Ubar.E| ≤ 3 * d
    linarith [hρ.1 x, hm.1 x, hE.1 x]
  · change |deriv (conv1D φ ℓ (fun y => (U0 y).ρ)) x| +
      |deriv (conv1D φ ℓ (fun y => (U0 y).m)) x| +
      |deriv (conv1D φ ℓ (fun y => (U0 y).E)) x| ≤ _
    linarith [(hρ.2 x).2, (hm.2 x).2, (hE.2 x).2]

lemma micro_hyd_moments_L1 {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q L B E_def E_ck δM : ℝ} (hL : 0 < L) (hB : 0 ≤ B) (hE_def : 0 ≤ E_def) (hE_ck : 0 ≤ E_ck)
    (hq : 0 < q) (Cw CH : ℝ) (hCw : 0 < Cw) (hCH : 0 < CH)
    (hCw_pf : ∀ {f : Vel → ℝ} {B' : ℝ}, 0 ≤ B' → Measurable f →
      (∀ᵐ v : Vel, weightQ q Ubar.bulkVel v * |f v| ≤ B') →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ Cw * B')
    (hCH_pf : ∀ {f : Vel → ℝ}, Measurable f →
      Integrable (fun v : Vel => (f v) ^ 2 / localMaxwellian Ubar v) →
      Integrable f ∧ Integrable (fun v => v 0 * f v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * f v) ∧ (moments f).norm ≤ CH * normH (localMaxwellian Ubar) f)
    (hU_phys : ∀ U : EulerState, (U - Ubar).norm ≤ δM →
      U.IsPhysical ∧
      Integrable (fun v : Vel => (localMaxwellian U v - localMaxwellian Ubar v) ^ 2 / localMaxwellian Ubar v))
    {F' FR K0 : ℝ → Vel → ℝ} {U : ℝ → EulerState}
    (hF'm : Measurable (Function.uncurry F'))
    (hFRm : Measurable (Function.uncurry FR))
    (hF'b : ∀ x v, weightQ q Ubar.bulkVel v * |F' x v - localMaxwellian Ubar v| ≤ B)
    (hUm : Measurable (fun x => (U x).ρ) ∧ Measurable (fun x => (U x).m) ∧ Measurable (fun x => (U x).E))
    (hU_ball : ∀ x, (U x - Ubar).norm ≤ δM)
    (hdef : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 → weightQ q Ubar.bulkVel p.2 * |F' p.1 p.2 - FR p.1 p.2| ≤ E_def)
    (hK0m : ∀ x, Measurable (K0 x))
    (hK0_zero : ∀ x, moments (K0 x) = 0)
    (hK0_H : ∀ x, Integrable (fun v : Vel => (K0 x v) ^ 2 / localMaxwellian Ubar v))
    (hH_int : ∀ᵐ x : ℝ, Integrable (fun v : Vel =>
      (FR x v - K0 x v - localMaxwellian (U x) v) ^ 2 / localMaxwellian Ubar v))
    (hH_L1_int : Integrable (fun x : ℝ => normH (localMaxwellian Ubar)
      (fun v => FR x v - K0 x v - localMaxwellian (U x) v)))
    (hH_L1 : normL1XH Set.univ (localMaxwellian Ubar)
      (fun x v => FR x v - K0 x v - localMaxwellian (U x) v) ≤ E_ck) :
    IntegrableOn (fun x => (moments (F' x) - U x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume ∧
    (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' x) - U x).norm) ≤
      Cw * L * E_def + CH * E_ck := by
  let μ := localMaxwellian Ubar
  obtain ⟨hμ1, hμ2, hμ3⟩ := micro_maxwellian_moments_int hU
  have hF'x_m : ∀ x, Measurable (F' x) := fun x =>
    hF'm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hFRx_m : ∀ x, Measurable (FR x) := fun x =>
    hFRm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
  have hF'x_int : ∀ x, Integrable (F' x) ∧ Integrable (fun v => v 0 * F' x v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' x v) := by
    intro x
    have hd := hCw_pf hB ((hF'x_m x).sub (micro_maxwellian_meas Ubar))
      (Filter.Eventually.of_forall fun v => hF'b x v)
    have h1 : F' x = fun v => (F' x v - μ v) + μ v := by funext v; ring
    have h2 : (fun v => v 0 * F' x v) = fun v => v 0 * (F' x v - μ v) + v 0 * μ v := by funext v; ring
    have h3 : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' x v) =
        fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (F' x v - μ v) + (1 / 2 : ℝ) * ‖v‖ ^ 2 * μ v := by funext v; ring
    exact ⟨by rw [h1]; exact hd.1.add hμ1, by rw [h2]; exact hd.2.1.add hμ2,
      by rw [h3]; exact hd.2.2.1.add hμ3⟩
  have hM_int : ∀ x, Integrable (localMaxwellian (U x)) ∧
      Integrable (fun v => v 0 * localMaxwellian (U x) v) ∧
      Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian (U x) v) := fun x =>
    micro_maxwellian_moments_int (hU_phys (U x) (hU_ball x)).1
  have hdef_ae : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      |x| ≤ L / 2 → weightQ q Ubar.bulkVel v * |F' x v - FR x v| ≤ E_def :=
    Measure.ae_ae_of_ae_prod hdef
  have hpt : ∀ᵐ x : ℝ, x ∈ Set.Icc (-(L / 2)) (L / 2) →
      (moments (F' x) - U x).norm ≤ Cw * E_def +
        CH * normH μ (fun v => FR x v - K0 x v - localMaxwellian (U x) v) := by
    filter_upwards [hdef_ae, hH_int] with x hx_def hx_H hxI
    have hx_abs : |x| ≤ L / 2 := abs_le.mpr hxI
    have hdef_v : ∀ᵐ v : Vel, weightQ q Ubar.bulkVel v * |F' x v - FR x v| ≤ E_def :=
      hx_def.mono fun v hv => hv hx_abs
    obtain ⟨hd1, hd2, hd3, hdn⟩ := hCw_pf hE_def ((hF'x_m x).sub (hFRx_m x)) hdef_v
    have hFR_int1 : Integrable (FR x) := by
      have : FR x = fun v => F' x v - (F' x v - FR x v) := by funext v; ring
      rw [this]; exact (hF'x_int x).1.sub hd1
    have hFR_int2 : Integrable (fun v => v 0 * FR x v) := by
      have : (fun v => v 0 * FR x v) = fun v => v 0 * F' x v - v 0 * (F' x v - FR x v) := by funext v; ring
      rw [this]; exact (hF'x_int x).2.1.sub hd2
    have hFR_int3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * FR x v) := by
      have : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * FR x v) =
          fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' x v - (1 / 2 : ℝ) * ‖v‖ ^ 2 * (F' x v - FR x v) := by
        funext v; ring
      rw [this]; exact (hF'x_int x).2.2.sub hd3
    have hK0i := hCH_pf (hK0m x) (hK0_H x)
    have hres_m : Measurable (fun v => FR x v - K0 x v - localMaxwellian (U x) v) :=
      ((hFRx_m x).sub (hK0m x)).sub (micro_maxwellian_meas (U x))
    obtain ⟨hr1, hr2, hr3, hrn⟩ := hCH_pf hres_m hx_H
    have hsub1 : moments (F' x) - moments (FR x) = moments (fun v => F' x v - FR x v) :=
      (micro_moments_sub (hF'x_int x).1 (hF'x_int x).2.1 (hF'x_int x).2.2 hFR_int1 hFR_int2 hFR_int3).symm
    have hsub2 : moments (FR x) - U x = moments (fun v => FR x v - K0 x v - localMaxwellian (U x) v) := by
      have hFK := micro_moments_sub hFR_int1 hFR_int2 hFR_int3 hK0i.1 hK0i.2.1 hK0i.2.2.1
      have hFK2 : Integrable (fun v => v 0 * (FR x v - K0 x v)) := by
        have : (fun v => v 0 * (FR x v - K0 x v)) = fun v => v 0 * FR x v - v 0 * K0 x v := by funext v; ring
        rw [this]; exact hFR_int2.sub hK0i.2.1
      have hFK3 : Integrable (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (FR x v - K0 x v)) := by
        have : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (FR x v - K0 x v)) =
            fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * FR x v - (1 / 2 : ℝ) * ‖v‖ ^ 2 * K0 x v := by funext v; ring
        rw [this]; exact hFR_int3.sub hK0i.2.2.1
      have hFKM := micro_moments_sub (hFR_int1.sub hK0i.1) hFK2 hFK3
        (hM_int x).1 (hM_int x).2.1 (hM_int x).2.2
      have hFKM' : moments (fun v => FR x v - K0 x v - localMaxwellian (U x) v) =
          moments (fun v => FR x v - K0 x v) - moments (localMaxwellian (U x)) := hFKM
      rw [hFKM', hFK, hK0_zero x, moments_localMaxwellian (hU_phys (U x) (hU_ball x)).1]
      ext <;> (change _ - _ = (_ - 0) - _; ring)
    have htri := eulerState_norm_triangle (moments (F' x)) (moments (FR x)) (U x)
    rw [hsub1, hsub2] at htri
    exact htri.trans (add_le_add hdn hrn)
  have hmom_m : Measurable (fun x => (moments (F' x)).ρ) ∧
      Measurable (fun x => (moments (F' x)).m) ∧
      Measurable (fun x => (moments (F' x)).E) := by
    refine ⟨hF'm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
    · have h : Measurable (fun p : ℝ × Vel => p.2 0 * F' p.1 p.2) :=
        (((EuclideanSpace.proj 0).continuous.measurable).comp measurable_snd).mul hF'm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    · have h : Measurable (fun p : ℝ × Vel => (1 / 2 : ℝ) * ‖p.2‖ ^ 2 * F' p.1 p.2) :=
        (measurable_const.mul (measurable_snd.norm.pow_const 2)).mul hF'm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hnorm_m : Measurable (fun x => (moments (F' x) - U x).norm) := by
    unfold EulerState.norm
    exact (((hmom_m.1.sub hUm.1).abs).add ((hmom_m.2.1.sub hUm.2.1).abs)).add
      ((hmom_m.2.2.sub hUm.2.2).abs)
  let I := Set.Icc (-(L / 2)) (L / 2)
  have hdom : IntegrableOn (fun x => Cw * E_def +
      CH * normH μ (fun v => FR x v - K0 x v - localMaxwellian (U x) v)) I volume :=
    (integrableOn_const (by simp [I])).add (hH_L1_int.const_mul CH).integrableOn
  have hint : IntegrableOn (fun x => (moments (F' x) - U x).norm) I volume := by
    apply hdom.mono' hnorm_m.aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hpt, ae_restrict_mem measurableSet_Icc] with x hx hxI
    rw [Real.norm_of_nonneg (eulerState_norm_nonneg _)]
    exact hx hxI
  refine ⟨hint, ?_⟩
  have hle := integral_mono_ae hint hdom (by
    filter_upwards [ae_restrict_of_ae hpt, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact hx hxI)
  rw [integral_add (integrableOn_const (by simp [I])) (hH_L1_int.const_mul CH).integrableOn,
    setIntegral_const, smul_eq_mul, integral_const_mul] at hle
  have hvol : (volume.real I) = L := by
    simp only [I, measureReal_def, Real.volume_Icc, show L / 2 - -(L / 2) = L by ring,
      ENNReal.toReal_ofReal hL.le]
  rw [hvol] at hle
  have hL1_sub : (∫ x in I, normH μ (fun v => FR x v - K0 x v - localMaxwellian (U x) v)) ≤ E_ck := by
    calc (∫ x in I, normH μ (fun v => FR x v - K0 x v - localMaxwellian (U x) v))
        ≤ ∫ x, normH μ (fun v => FR x v - K0 x v - localMaxwellian (U x) v) :=
          setIntegral_le_integral hH_L1_int (Filter.Eventually.of_forall fun _ => Real.sqrt_nonneg _)
      _ = normL1XH Set.univ μ (fun x v => FR x v - K0 x v - localMaxwellian (U x) v) := by
          unfold normL1XH; rw [Measure.restrict_univ]
      _ ≤ E_ck := hH_L1
  nlinarith

lemma micro_chebyshev_from_L1 {Ω : Type u} [MeasurableSpace Ω]
    {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {D : HardSphereData Ω} {F' : ℝ → ℝ → Vel → ℝ} {U : ℝ → EulerState}
    {q B L T θ Ce Mψ ζ E_hyd δM : ℝ}
    [IsProbabilityMeasure D.P]
    (hL : 0 < L) (hM : 0 < D.Mbar) (hB : 0 ≤ B) (hq : 0 < q) (hCe : 0 < Ce)
    (hMψ : 0 ≤ Mψ) (hζ : 0 < ζ) (hE_hyd : 0 ≤ E_hyd) (hδM : 0 ≤ δM)
    (hehs : 0 < D.εHS)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T)
    (hFm : Measurable (Function.uncurry (F' t)))
    (hFp : IsPeriodic1D L (F' t))
    (hFb : ∀ x v, weightQ q Ubar.bulkVel v * |F' t x v - localMaxwellian Ubar v| ≤ B)
    (hUm : Measurable (fun x => (U x).ρ) ∧ Measurable (fun x => (U x).m) ∧ Measurable (fun x => (U x).E))
    (hU_ball : ∀ x, (U x - Ubar).norm ≤ δM)
    (hemp : MicroEmpirical D (rescaledBoltzmann L D.Mbar F') L T θ Ce)
    (hL1_int : IntegrableOn (fun x => (moments (F' t x) - U x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume)
    (hL1 : (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' t x) - U x).norm) ≤ E_hyd)
    {ψ : Vel → ℝ} (hψm : Measurable ψ) (hψb : ∀ x, |ψ x| ≤ Mψ) :
    let wrapL := fun (x : Vel) => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
    let μEuler : EulerState :=
      ⟨∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).ρ,
       ∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).m,
       ∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).E⟩
    D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
      ENNReal.ofReal (ζ⁻¹ ^ 2 * (6 * (Ce * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ θ) +
        2 * (Mψ * L⁻¹ * E_hyd) ^ 2)) := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  intro wrapL μEuler
  obtain ⟨hmρ, hmm, hmE, hiρ, him, hiE, hvar⟩ := hemp ht hMψ hψm hψb
  let μBoltz : EulerState :=
    ⟨D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (L • x) * rescaledBoltzmann L D.Mbar F' (t / L) x v,
     D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (L • x) * v 0 * rescaledBoltzmann L D.Mbar F' (t / L) x v,
     D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) *
       rescaledBoltzmann L D.Mbar F' (t / L) x v⟩
  have hV_nn : 0 ≤ Ce * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ θ :=
    mul_nonneg (mul_nonneg (mul_nonneg hCe.le (sq_nonneg _)) (sq_nonneg _)) (Real.rpow_nonneg hehs.le _)
  have hcheb := prop_emp_fields_chebyshev (P := D.P) (U := D.empFields t ψ)
    (μBoltz := μBoltz) (μTarget := μEuler) hζ hV_nn hmρ hmm hmE hiρ him hiE hvar
  have hF_wrap : ∀ x : Vel, F' t (L * x 0) = F' t (wrapL x) := fun x => by
    dsimp only [wrapL]
    split_ifs
    · rfl
    · have := hFp (L * x 0 - L)
      simpa only [sub_add_cancel] using this
  have hLt : L * (t / L) = t := mul_div_cancel₀ _ hL.ne'
  have hBρ : μBoltz.ρ = ∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).ρ := by
    dsimp only [μBoltz, rescaledBoltzmann, moments]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hLt, hF_wrap x, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; field_simp [hM.ne']
  have hBm : μBoltz.m = ∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).m := by
    dsimp only [μBoltz, rescaledBoltzmann, moments]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hLt, hF_wrap x, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; field_simp [hM.ne']
  have hBE : μBoltz.E = ∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).E := by
    dsimp only [μBoltz, rescaledBoltzmann, moments]
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hLt, hF_wrap x, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only; field_simp [hM.ne']
  obtain ⟨Cw, hCw, hCw_pf⟩ := micro_weightQ_moments_const hU hq
  obtain ⟨hμ1, hμ2, hμ3⟩ := micro_maxwellian_moments_int hU
  have hFmom_bd : ∀ y, (moments (F' t y) - Ubar).norm ≤ Cw * B := fun y => by
    have hmy : Measurable (F' t y) := hFm.comp (show Measurable (fun v : Vel => (y, v)) by fun_prop)
    have hd := hCw_pf hB (hmy.sub (micro_maxwellian_meas Ubar))
      (Filter.Eventually.of_forall fun v => hFb y v)
    have h1 : F' t y = fun v => (F' t y v - localMaxwellian Ubar v) + localMaxwellian Ubar v := by
      funext v; ring
    have h2 : (fun v => v 0 * F' t y v) =
        fun v => v 0 * (F' t y v - localMaxwellian Ubar v) + v 0 * localMaxwellian Ubar v := by
      funext v; ring
    have h3 : (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * F' t y v) =
        fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2 * (F' t y v - localMaxwellian Ubar v) +
          (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian Ubar v := by funext v; ring
    have hsub : moments (F' t y) - Ubar = moments (fun v => F' t y v - localMaxwellian Ubar v) := by
      have hm_eq := micro_moments_sub (f := F' t y) (g := localMaxwellian Ubar)
        (by rw [h1]; exact hd.1.add hμ1)
        (by rw [h2]; exact hd.2.1.add hμ2) (by rw [h3]; exact hd.2.2.1.add hμ3) hμ1 hμ2 hμ3
      rw [moments_localMaxwellian hU] at hm_eq
      exact hm_eq.symm
    rw [hsub]; exact hd.2.2.2
  have hwrap_m : Measurable wrapL := by
    dsimp only [wrapL]
    have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
    exact Measurable.ite (measurableSet_lt hx0 measurable_const)
      (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
  have hmom_m : Measurable (fun y => (moments (F' t y)).ρ) ∧
      Measurable (fun y => (moments (F' t y)).m) ∧
      Measurable (fun y => (moments (F' t y)).E) := by
    refine ⟨hFm.stronglyMeasurable.integral_prod_right'.measurable, ?_, ?_⟩
    · have h : Measurable (fun p : ℝ × Vel => p.2 0 * F' t p.1 p.2) :=
        (((EuclideanSpace.proj 0).continuous.measurable).comp measurable_snd).mul hFm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
    · have h : Measurable (fun p : ℝ × Vel => (1 / 2 : ℝ) * ‖p.2‖ ^ 2 * F' t p.1 p.2) :=
        (measurable_const.mul (measurable_snd.norm.pow_const 2)).mul hFm
      exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hψL_m : Measurable (fun x : Vel => ψ (L • x)) := hψm.comp (measurable_id.const_smul L)
  have hbd_comp : ∀ (proj : EulerState → ℝ),
      Measurable (fun y => proj (moments (F' t y))) → Measurable (fun y => proj (U y)) →
      (∀ a : EulerState, |proj a| ≤ a.norm) →
      (∀ a b : EulerState, proj (a - b) = proj a - proj b) →
      IntegrableOn (fun x => Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))|) unitCube3 volume := by
    intro proj hmp1 hmp2 hple hpsub
    have hmeas_diff : Measurable (fun x => Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))|) := by
      have heq : (fun x => Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))|) =
          fun x => Mψ * |proj (moments (F' t (wrapL x))) - proj (U (wrapL x))| := by
        funext x; rw [hpsub]
      rw [heq]
      exact measurable_const.mul (((hmp1.comp hwrap_m).sub (hmp2.comp hwrap_m)).abs)
    apply (integrable_const (Mψ * (Cw * B + δM))).mono' hmeas_diff.aestronglyMeasurable
    filter_upwards with x
    change ‖Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))|‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg hMψ (abs_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ hMψ
    have htri := eulerState_norm_triangle (moments (F' t (wrapL x))) Ubar (U (wrapL x))
    have hsym : (Ubar - U (wrapL x)).norm = (U (wrapL x) - Ubar).norm := by
      unfold EulerState.norm; change |Ubar.ρ - _| + |Ubar.m - _| + |Ubar.E - _| = _
      rw [abs_sub_comm Ubar.ρ, abs_sub_comm Ubar.m, abs_sub_comm Ubar.E]; rfl
    rw [hsym] at htri
    exact (hple _).trans (htri.trans (add_le_add (hFmom_bd _) (hU_ball _)))
  have hcomp_diff : ∀ (proj : EulerState → ℝ),
      Measurable (fun y => proj (moments (F' t y))) →
      Measurable (fun y => proj (U y)) →
      (∀ a : EulerState, |proj a| ≤ a.norm) →
      (∀ a b : EulerState, proj (a - b) = proj a - proj b) →
      |(∫ x in unitCube3, ψ (L • x) * proj (moments (F' t (wrapL x)))) -
       (∫ x in unitCube3, ψ (L • x) * proj (U (wrapL x)))| ≤
        ∫ x in unitCube3, Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))| := by
    intro proj hmp1 hmp2 hple hpsub
    have hi1 : IntegrableOn (fun x => ψ (L • x) * proj (moments (F' t (wrapL x)))) unitCube3 volume := by
      apply (integrable_const (Mψ * (Cw * B + Ubar.norm))).mono'
        (hψL_m.mul (hmp1.comp hwrap_m)).aestronglyMeasurable
      filter_upwards with x
      change ‖ψ (L • x) * proj (moments (F' t (wrapL x)))‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |proj (moments (F' t (wrapL x)))| ≤ Cw * B + Ubar.norm := by
        have htri := eulerState_norm_triangle (moments (F' t (wrapL x))) Ubar 0
        have hz : (moments (F' t (wrapL x)) - 0).norm = (moments (F' t (wrapL x))).norm := by
          change |(moments (F' t (wrapL x))).ρ - 0| + |(moments (F' t (wrapL x))).m - 0| +
            |(moments (F' t (wrapL x))).E - 0| = _
          simp only [sub_zero]; rfl
        have hz2 : (Ubar - 0).norm = Ubar.norm := by
          change |Ubar.ρ - 0| + |Ubar.m - 0| + |Ubar.E - 0| = _
          simp only [sub_zero]; rfl
        rw [hz, hz2] at htri
        exact (hple _).trans (htri.trans (add_le_add_left (hFmom_bd _) _))
      exact mul_le_mul (hψb _) hb (abs_nonneg _) hMψ
    have hi2 : IntegrableOn (fun x => ψ (L • x) * proj (U (wrapL x))) unitCube3 volume := by
      apply (integrable_const (Mψ * (δM + Ubar.norm))).mono'
        (hψL_m.mul (hmp2.comp hwrap_m)).aestronglyMeasurable
      filter_upwards with x
      change ‖ψ (L • x) * proj (U (wrapL x))‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul]
      have hb : |proj (U (wrapL x))| ≤ δM + Ubar.norm := by
        have htri := eulerState_norm_triangle (U (wrapL x)) Ubar 0
        have hz : (U (wrapL x) - 0).norm = (U (wrapL x)).norm := by
          change |(U (wrapL x)).ρ - 0| + |(U (wrapL x)).m - 0| + |(U (wrapL x)).E - 0| = _
          simp only [sub_zero]; rfl
        have hz2 : (Ubar - 0).norm = Ubar.norm := by
          change |Ubar.ρ - 0| + |Ubar.m - 0| + |Ubar.E - 0| = _
          simp only [sub_zero]; rfl
        rw [hz, hz2] at htri
        exact (hple _).trans (htri.trans (add_le_add_left (hU_ball _) _))
      exact mul_le_mul (hψb _) hb (abs_nonneg _) hMψ
    rw [← integral_sub hi1 hi2]
    have heq : (fun x => ψ (L • x) * proj (moments (F' t (wrapL x))) -
        ψ (L • x) * proj (U (wrapL x))) =
        fun x => ψ (L • x) * proj (moments (F' t (wrapL x)) - U (wrapL x)) := by
      funext x; rw [hpsub]; ring
    rw [heq]
    have hsub_i : IntegrableOn (fun x => ψ (L • x) * proj (moments (F' t (wrapL x)) - U (wrapL x)))
        unitCube3 volume := by rw [← heq]; exact hi1.sub hi2
    have hdom_i := hbd_comp proj hmp1 hmp2 hple hpsub
    calc |∫ x in unitCube3, ψ (L • x) * proj (moments (F' t (wrapL x)) - U (wrapL x))|
        ≤ ∫ x in unitCube3, |ψ (L • x) * proj (moments (F' t (wrapL x)) - U (wrapL x))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in unitCube3, Mψ * |proj (moments (F' t (wrapL x)) - U (wrapL x))| :=
          integral_mono hsub_i.abs hdom_i fun x => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hψb _) (abs_nonneg _)
  have hdiff_ρ := hcomp_diff EulerState.ρ hmom_m.1 hUm.1
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.m, abs_nonneg a.E]) (fun _ _ => rfl)
  have hdiff_m := hcomp_diff EulerState.m hmom_m.2.1 hUm.2.1
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.E]) (fun _ _ => rfl)
  have hdiff_E := hcomp_diff EulerState.E hmom_m.2.2 hUm.2.2
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.m]) (fun _ _ => rfl)
  have hi_ρ := hbd_comp EulerState.ρ hmom_m.1 hUm.1
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.m, abs_nonneg a.E]) (fun _ _ => rfl)
  have hi_m := hbd_comp EulerState.m hmom_m.2.1 hUm.2.1
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.E]) (fun _ _ => rfl)
  have hi_E := hbd_comp EulerState.E hmom_m.2.2 hUm.2.2
    (fun a => by unfold EulerState.norm; linarith [abs_nonneg a.ρ, abs_nonneg a.m]) (fun _ _ => rfl)
  have hgap : (μBoltz - μEuler).norm ≤ Mψ * L⁻¹ * E_hyd := by
    have hnorm_sum : (μBoltz - μEuler).norm =
        |μBoltz.ρ - μEuler.ρ| + |μBoltz.m - μEuler.m| + |μBoltz.E - μEuler.E| := rfl
    rw [hnorm_sum, hBρ, hBm, hBE]
    have hnorm_m : Measurable (fun y => (moments (F' t y) - U y).norm) := by
      unfold EulerState.norm
      exact (((hmom_m.1.sub hUm.1).abs).add ((hmom_m.2.1.sub hUm.2.1).abs)).add
        ((hmom_m.2.2.sub hUm.2.2).abs)
    have h1 : |(∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).ρ) -
          (∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).ρ)| +
        |(∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).m) -
          (∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).m)| +
        |(∫ x in unitCube3, ψ (L • x) * (moments (F' t (wrapL x))).E) -
          (∫ x in unitCube3, ψ (L • x) * (U (wrapL x)).E)| ≤
        (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ|) +
        (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|) +
        (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).E|) :=
      add_le_add (add_le_add hdiff_ρ hdiff_m) hdiff_E
    have hadd12 : (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ|) +
        (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|) =
        ∫ x in unitCube3, (Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ| +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|) := (integral_add hi_ρ hi_m).symm
    have hadd123 : (∫ x in unitCube3, (Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ| +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|)) +
        (∫ x in unitCube3, Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).E|) =
        ∫ x in unitCube3, ((Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ| +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|) +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).E|) :=
      (integral_add (hi_ρ.add hi_m) hi_E).symm
    have h2 : (∫ x in unitCube3,
        ((Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).ρ| +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).m|) +
          Mψ * |(moments (F' t (wrapL x)) - U (wrapL x)).E|)) =
        Mψ * (∫ x in unitCube3, (moments (F' t (wrapL x)) - U (wrapL x)).norm) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      unfold EulerState.norm; ring
    have h3 := h1.trans_eq (by rw [hadd12, hadd123, h2, micro_wrapL_integral hL hnorm_m hL1_int])
    calc _ ≤ Mψ * (L⁻¹ * ∫ y in Set.Icc (-(L / 2)) (L / 2), (moments (F' t y) - U y).norm) := h3
      _ ≤ Mψ * (L⁻¹ * E_hyd) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL1 (inv_nonneg.mpr hL.le)) hMψ
      _ = Mψ * L⁻¹ * E_hyd := by ring
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hsq := pow_le_pow_left₀ (eulerState_norm_nonneg _) hgap 2
  linarith


end HardSphereEuler
