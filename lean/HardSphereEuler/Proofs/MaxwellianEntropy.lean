-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Witness
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Exact Moments, Boltzmann Entropy Density, and Entropy Flux of Planar Local Maxwellians (§1.2, eq. 1.4)

Proves completely from scratch (without open placeholders or custom axioms) for every physical state
`U : EulerState` (`U.IsPhysical`):
- `moments_localMaxwellian`: $\mathcal{M} M_U = U$.
- `boltzmannH_localMaxwellian`: $\mathcal{H}_1[M_U] = \eta(U)$ (eq. 1.4).
- `boltzmannJ_localMaxwellian`: $\mathcal{J}_1[M_U] = q(U) = u\,\eta(U)$ (eq. 1.4).
- `boltzmannH_eq_eulerEntropy_add_initialRelEntropy`: For $U_0 = \mathcal{M} F_0$,
  $\int F_0 \log F_0\,dv = \eta(U_0) + H_0$ (Proof of Thm 1.4(i)).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-- 1D odd Gaussian moment $\int_{\mathbb{R}} x e^{-b x^2}\,dx = 0$. -/
lemma integral_id_mul_exp_neg_mul_sq (b : ℝ) :
    (∫ x : ℝ, x * Real.exp (-b * x ^ 2)) = 0 := by
  have hodd : ∀ x : ℝ, (-x) * Real.exp (-b * (-x) ^ 2) = -(x * Real.exp (-b * x ^ 2)) := by
    intro x; ring_nf
  have h := integral_neg_eq_self (fun x : ℝ => x * Real.exp (-b * x ^ 2)) volume
  simp_rw [hodd, integral_neg] at h
  linarith

/-- 1D odd cubic Gaussian moment $\int_{\mathbb{R}} x^3 e^{-b x^2}\,dx = 0$. -/
lemma integral_cube_mul_exp_neg_mul_sq (b : ℝ) :
    (∫ x : ℝ, x ^ 3 * Real.exp (-b * x ^ 2)) = 0 := by
  have hodd : ∀ x : ℝ, (-x) ^ 3 * Real.exp (-b * (-x) ^ 2) = -(x ^ 3 * Real.exp (-b * x ^ 2)) := by
    intro x; ring_nf
  have h := integral_neg_eq_self (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) volume
  simp_rw [hodd, integral_neg] at h
  linarith

/-- Elementary integrability of $x^k e^{-b x^2}$ on $\mathbb{R}$ for any $k \in \mathbb{N}$ and $b > 0$. -/
lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k * Real.exp (-b * x ^ 2)) := by
  have hb2 : 0 < b / 2 := half_pos hb
  have hbase : Integrable (fun x : ℝ => Real.exp (-(b / 2) * x ^ 2)) :=
    integrable_exp_neg_mul_sq hb2
  have h1 : ∀ x : ℝ, |x| ≤ 1 + x ^ 2 := by
    intro x
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]; nlinarith
    · rw [abs_of_neg hx]; nlinarith
  have hstep : ∀ x : ℝ, (1 + x ^ 2) ≤ (1 + 2 * ((k : ℝ) + 1) / b) *
      Real.exp (b / (2 * ((k : ℝ) + 1)) * x ^ 2) := by
    intro x
    set a : ℝ := b / (2 * ((k : ℝ) + 1))
    have ha : 0 < a := by positivity
    have hexp : 1 + a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by
      linarith [Real.add_one_le_exp (a * x ^ 2)]
    have h1le : (1 : ℝ) ≤ Real.exp (a * x ^ 2) := by
      have : 0 ≤ a * x ^ 2 := by positivity
      linarith
    have hx2 : x ^ 2 ≤ a⁻¹ * Real.exp (a * x ^ 2) := by
      have : a * x ^ 2 ≤ Real.exp (a * x ^ 2) := by linarith
      calc x ^ 2 = a⁻¹ * (a * x ^ 2) := by field_simp [ha.ne']
        _ ≤ a⁻¹ * Real.exp (a * x ^ 2) := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr ha.le)
    have ha_inv : a⁻¹ = 2 * ((k : ℝ) + 1) / b := by simp [a]
    rw [← ha_inv]
    linarith
  set C : ℝ := (1 + 2 * ((k : ℝ) + 1) / b) ^ k
  refine (hbase.const_mul C).mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · exact ((continuous_pow k).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
    have hpow : |x| ^ k ≤ C * Real.exp ((b / 2) * x ^ 2) := by
      calc |x| ^ k ≤ (1 + x ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg x) (h1 x) k
        _ ≤ ((1 + 2 * ((k : ℝ) + 1) / b) * Real.exp (b / (2 * ((k : ℝ) + 1)) * x ^ 2)) ^ k :=
            pow_le_pow_left₀ (by positivity) (hstep x) k
        _ = C * (Real.exp (b / (2 * ((k : ℝ) + 1)) * x ^ 2)) ^ k := by rw [mul_pow]
        _ = C * Real.exp ((k : ℝ) * (b / (2 * ((k : ℝ) + 1)) * x ^ 2)) := by rw [← Real.exp_natCast_mul]
        _ ≤ C * Real.exp ((b / 2) * x ^ 2) := by
            apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
            have hk_le : (k : ℝ) / ((k : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
            have hrewrite : (k : ℝ) * (b / (2 * ((k : ℝ) + 1)) * x ^ 2) =
                ((k : ℝ) / ((k : ℝ) + 1)) * ((b / 2) * x ^ 2) := by
              have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
            rw [hrewrite]
            calc ((k : ℝ) / ((k : ℝ) + 1)) * ((b / 2) * x ^ 2)
                ≤ 1 * ((b / 2) * x ^ 2) := mul_le_mul_of_nonneg_right hk_le (by positivity)
              _ = (b / 2) * x ^ 2 := one_mul _
    calc |x| ^ k * Real.exp (-b * x ^ 2)
        ≤ (C * Real.exp ((b / 2) * x ^ 2)) * Real.exp (-b * x ^ 2) :=
          mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
      _ = C * Real.exp (-(b / 2) * x ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- 1D Gaussian second moment $\int_{\mathbb{R}} x^2 e^{-b x^2}\,dx = \frac{1}{2 b}\sqrt{\frac{\pi}{b}}$ for $b > 0$. -/
lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t => -(1 / (2 * b)) * (t * Real.exp (-b * t ^ 2)))
        (x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)) x := by
    intro x
    have h1 : HasDerivAt (fun t => -(1 / (2 * b)) * t) (-(1 / (2 * b))) x := by
      simpa using (hasDerivAt_id x).const_mul (-(1 / (2 * b)))
    have h2 : HasDerivAt (fun t => Real.exp (-b * t ^ 2))
        (Real.exp (-b * x ^ 2) * (-(2 * b * x))) x := by
      have hsq : HasDerivAt (fun t => -b * t ^ 2) (-(2 * b * x)) x := by
        have h := (hasDerivAt_pow 2 x).const_mul (-b)
        convert h using 1; ring
      exact hsq.exp
    have hmul := h1.mul h2
    have hfn : (fun t => -(1 / (2 * b)) * (t * Real.exp (-b * t ^ 2))) =
        (fun t => -(1 / (2 * b)) * t * Real.exp (-b * t ^ 2)) := by
      ext t; ring
    rw [hfn]
    convert hmul using 1
    field_simp [hb.ne']; ring
  have hint0 : Integrable (fun x : ℝ => -(1 / (2 * b)) * (x * Real.exp (-b * x ^ 2))) := by
    have h1 : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
      simpa using integrable_pow_mul_exp_neg_mul_sq hb 1
    exact h1.const_mul _
  have hint1 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hint2 : Integrable (fun x : ℝ => (1 / (2 * b)) * Real.exp (-b * x ^ 2)) :=
    (integrable_exp_neg_mul_sq hb).const_mul _
  have hzero : (∫ x : ℝ, (x ^ 2 * Real.exp (-b * x ^ 2) -
      (1 / (2 * b)) * Real.exp (-b * x ^ 2))) = 0 :=
    integral_eq_zero_of_hasDerivAt_of_integrable hderiv (hint1.sub hint2) hint0
  rw [integral_sub hint1 hint2, integral_const_mul, integral_gaussian] at hzero
  linarith

/-- Helper: integrability of a separable 3D function over `Vel = EuclideanSpace ℝ (Fin 3)`. -/
lemma integrable_vel_separable {f0 f1 f2 : ℝ → ℝ}
    (hf0 : Integrable f0) (hf1 : Integrable f1) (hf2 : Integrable f2) :
    Integrable (fun v : Vel => f0 (v 0) * f1 (v 1) * f2 (v 2)) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  rw [← hmp.integrable_comp_emb hemb]
  have hfn : ((fun v : Vel => f0 (v 0) * f1 (v 1) * f2 (v 2)) ∘ @WithLp.toLp 2 (Fin 3 → ℝ)) =
      (fun x : Fin 3 → ℝ => ∏ i : Fin 3, (![f0, f1, f2] i) (x i)) := by
    ext x; simp [Fin.prod_univ_three]
  rw [hfn]
  refine Integrable.fintype_prod (f := fun i : Fin 3 => ![f0, f1, f2] i) (fun i => ?_)
  fin_cases i <;> simpa

/-- Helper: factorizing a separable 3D integral over `Vel = EuclideanSpace ℝ (Fin 3)`. -/
lemma integral_vel_separable (f0 f1 f2 : ℝ → ℝ) :
    (∫ v : Vel, f0 (v 0) * f1 (v 1) * f2 (v 2)) =
      (∫ x : ℝ, f0 x) * (∫ y : ℝ, f1 y) * (∫ z : ℝ, f2 z) := by
  have hmp := PiLp.volume_preserving_toLp (Fin 3)
  have hemb : MeasurableEmbedding (@WithLp.toLp 2 (Fin 3 → ℝ)) :=
    (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
  rw [← hmp.integral_comp hemb]
  have hfn : (fun x : Fin 3 → ℝ =>
      f0 ((WithLp.toLp 2 x) 0) * f1 ((WithLp.toLp 2 x) 1) * f2 ((WithLp.toLp 2 x) 2)) =
      (fun x : Fin 3 → ℝ => ∏ i : Fin 3, (![f0, f1, f2] i) (x i)) := by
    ext x
    simp [Fin.prod_univ_three]
  rw [hfn]
  change (∫ x : Fin 3 → ℝ, ∏ i : Fin 3, (![f0, f1, f2] i) (x i) ∂(Measure.pi fun _ => volume)) = _
  rw [MeasureTheory.integral_fintype_prod_eq_prod]
  simp [Fin.prod_univ_three]

/-- Helper: rewriting `(2πθ)^(3/2) = (√(2πθ))^3`. -/
lemma rpow_three_halves_eq_sqrt_cube {x : ℝ} (hx : 0 < x) :
    x ^ ((3 : ℝ) / 2) = Real.sqrt x * Real.sqrt x * Real.sqrt x := by
  rw [show ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add hx,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  nth_rw 1 [← Real.mul_self_sqrt hx.le]

/-- Helper: subtracting 4 integrable functions under an integral. -/
lemma integral_sub4 {f0 f1 f2 f3 : Vel → ℝ}
    (h0 : Integrable f0) (h1 : Integrable f1) (h2 : Integrable f2) (h3 : Integrable f3) :
    (∫ v : Vel, f0 v - f1 v - f2 v - f3 v) =
      (∫ v, f0 v) - (∫ v, f1 v) - (∫ v, f2 v) - (∫ v, f3 v) := by
  have h01 : Integrable (fun v => f0 v - f1 v) := h0.sub h1
  have h012 : Integrable (fun v => f0 v - f1 v - f2 v) := h01.sub h2
  rw [integral_sub h012 h3, integral_sub h01 h2, integral_sub h0 h1]

/-- Helper: adding 5 integrable functions under an integral. -/
lemma integral_add5 {f1 f2 f3 f4 f5 : Vel → ℝ}
    (h1 : Integrable f1) (h2 : Integrable f2) (h3 : Integrable f3)
    (h4 : Integrable f4) (h5 : Integrable f5) :
    (∫ v : Vel, f1 v + f2 v + f3 v + f4 v + f5 v) =
      (∫ v, f1 v) + (∫ v, f2 v) + (∫ v, f3 v) + (∫ v, f4 v) + (∫ v, f5 v) := by
  have h12 : Integrable (fun v => f1 v + f2 v) := h1.add h2
  have h123 : Integrable (fun v => f1 v + f2 v + f3 v) := h12.add h3
  have h1234 : Integrable (fun v => f1 v + f2 v + f3 v + f4 v) := h123.add h4
  rw [integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

/-- Helper: Gaussian exponent factorization for shifted local Maxwellian. -/
lemma exp_neg_norm_sq_div_two_temp (θ : ℝ) (v : Vel) :
    Real.exp (-(‖v‖ ^ 2) / (2 * θ)) =
      Real.exp (-((2 * θ)⁻¹) * (v 0) ^ 2) *
      Real.exp (-((2 * θ)⁻¹) * (v 1) ^ 2) *
      Real.exp (-((2 * θ)⁻¹) * (v 2) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Real.norm_eq_abs, sq_abs]
  rw [div_eq_mul_inv]
  ring

/-- Shifted Gaussian normalization: $\int_{\mathbb{R}^3} M_U(v)\,dv = \rho$. -/
theorem integral_localMaxwellian {U : EulerState} (hU : U.IsPhysical) :
    (∫ v : Vel, localMaxwellian U v) = U.ρ := by
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  set b : ℝ := (2 * U.temp)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have hshift := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun v : Vel => localMaxwellian U v) (U.bulkVel • e1)
  rw [← hshift]
  have hpt : ∀ v : Vel, localMaxwellian U (v + U.bulkVel • e1) =
      (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) *
        (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) := by
    intro v
    unfold localMaxwellian
    rw [add_sub_cancel_right, exp_neg_norm_sq_div_two_temp]
  simp_rw [hpt, integral_const_mul]
  rw [integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
        (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
      integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi * U.temp) := by
    congr 1; dsimp only [b]; field_simp [hθ.ne']
  rw [hsqrt, rpow_three_halves_eq_sqrt_cube (by positivity)]
  have hne : Real.sqrt (2 * Real.pi * U.temp) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne]

/-- Exact moments of a planar local Maxwellian: $\mathcal{M} M_U = U$. -/
theorem moments_localMaxwellian {U : EulerState} (hU : U.IsPhysical) :
    moments (localMaxwellian U) = U := by
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  have hρ : 0 < U.ρ := hU.1
  set b : ℝ := (2 * U.temp)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set c : ℝ := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi * U.temp) := by
    congr 1; dsimp only [b]; field_simp [hθ.ne']
  have hc_mul : c * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) = U.ρ := by
    rw [hsqrt]
    simp only [c, rpow_three_halves_eq_sqrt_cube (show 0 < 2 * Real.pi * U.temp by positivity)]
    have hne : Real.sqrt (2 * Real.pi * U.temp) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have hI0 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hI1 : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq hb 1
  have hI2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  ext
  · exact integral_localMaxwellian hU
  · change (∫ v : Vel, v 0 * localMaxwellian U v) = U.m
    have hshift := integral_add_right_eq_self (μ := (volume : Measure Vel))
      (fun v : Vel => v 0 * localMaxwellian U v) (U.bulkVel • e1)
    rw [← hshift]
    have hpt : ∀ v : Vel, (v + U.bulkVel • e1) 0 * localMaxwellian U (v + U.bulkVel • e1) =
        c * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) +
        (c * U.bulkVel) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) := by
      intro v
      unfold localMaxwellian
      rw [add_sub_cancel_right, exp_neg_norm_sq_div_two_temp]
      have hv0 : (v + U.bulkVel • e1) 0 = v 0 + U.bulkVel := by simp [e1]
      rw [hv0]
      simp only [c, b]; ring
    simp_rw [hpt]
    rw [integral_add ((integrable_vel_separable hI1 hI0 hI0).const_mul c)
          ((integrable_vel_separable hI0 hI0 hI0).const_mul _),
        integral_const_mul, integral_const_mul]
    rw [integral_vel_separable (fun x => x * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_id_mul_exp_neg_mul_sq, integral_gaussian]
    simp only [zero_mul, mul_zero, zero_add]
    calc c * U.bulkVel * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b))
        = U.bulkVel * (c * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b))) := by ring
      _ = U.bulkVel * U.ρ := by rw [hc_mul]
      _ = U.m := by simp [EulerState.bulkVel]; field_simp [hρ.ne']
  · change (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian U v) = U.E
    have hshift := integral_add_right_eq_self (μ := (volume : Measure Vel))
      (fun v : Vel => (1 / 2 : ℝ) * ‖v‖ ^ 2 * localMaxwellian U v) (U.bulkVel • e1)
    rw [← hshift]
    have hpt : ∀ v : Vel, (1 / 2 : ℝ) * ‖v + U.bulkVel • e1‖ ^ 2 * localMaxwellian U (v + U.bulkVel • e1) =
        (c / 2) * (((v 0) ^ 2 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) +
        (c / 2) * (Real.exp (-b * (v 0) ^ 2) * ((v 1) ^ 2 * Real.exp (-b * (v 1) ^ 2)) * Real.exp (-b * (v 2) ^ 2)) +
        (c / 2) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * ((v 2) ^ 2 * Real.exp (-b * (v 2) ^ 2))) +
        (c * U.bulkVel) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) +
        (c / 2 * U.bulkVel ^ 2) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) := by
      intro v
      unfold localMaxwellian
      rw [add_sub_cancel_right, exp_neg_norm_sq_div_two_temp]
      have hnsq : ‖v + U.bulkVel • e1‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 + 2 * U.bulkVel * v 0 + U.bulkVel ^ 2 := by
        simp only [EuclideanSpace.norm_sq_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          e1, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        norm_num [Fin.ext_iff]; ring
      rw [hnsq]; simp only [c, b]; ring
    simp_rw [hpt]
    rw [integral_add5
          ((integrable_vel_separable hI2 hI0 hI0).const_mul (c / 2))
          ((integrable_vel_separable hI0 hI2 hI0).const_mul (c / 2))
          ((integrable_vel_separable hI0 hI0 hI2).const_mul (c / 2))
          ((integrable_vel_separable hI1 hI0 hI0).const_mul (c * U.bulkVel))
          ((integrable_vel_separable hI0 hI0 hI0).const_mul (c / 2 * U.bulkVel ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [integral_vel_separable (fun x => x ^ 2 * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
          (fun x => x ^ 2 * Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => x ^ 2 * Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => x * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_sq_mul_exp_neg_mul_sq hb, integral_id_mul_exp_neg_mul_sq, integral_gaussian]
    simp only [zero_mul, mul_zero, add_zero]
    have h12b : 1 / (2 * b) = U.temp := by simp only [b]; field_simp [hθ.ne']
    rw [h12b]
    have hcomb :
        c / 2 * (U.temp * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) +
        c / 2 * (Real.sqrt (Real.pi / b) * (U.temp * Real.sqrt (Real.pi / b)) * Real.sqrt (Real.pi / b)) +
        c / 2 * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * (U.temp * Real.sqrt (Real.pi / b))) +
        c / 2 * U.bulkVel ^ 2 * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) =
        (3 / 2 * U.temp + 1 / 2 * U.bulkVel ^ 2) *
          (c * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b))) := by ring
    rw [hcomb, hc_mul]
    unfold EulerState.temp EulerState.bulkVel
    field_simp [hρ.ne']; ring

/-- Exact Boltzmann entropy density of a planar local Maxwellian: $\mathcal{H}_1[M_U] = \eta(U)$. -/
theorem boltzmannH_localMaxwellian {U : EulerState} (hU : U.IsPhysical) :
    boltzmannH (localMaxwellian U) = eulerEntropy U := by
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  have hρ : 0 < U.ρ := hU.1
  set b : ℝ := (2 * U.temp)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set α : ℝ := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hα : 0 < α := div_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi * U.temp) := by
    congr 1; dsimp only [b]; field_simp [hθ.ne']
  have hα_mul : α * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) = U.ρ := by
    rw [hsqrt]
    simp only [α, rpow_three_halves_eq_sqrt_cube (show 0 < 2 * Real.pi * U.temp by positivity)]
    have hne : Real.sqrt (2 * Real.pi * U.temp) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
  have hI0 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hI2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hExpFactor : ∀ v : Vel, localMaxwellian U (v + U.bulkVel • e1) =
      α * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) := by
    intro v
    unfold localMaxwellian
    rw [add_sub_cancel_right, exp_neg_norm_sq_div_two_temp]
  unfold boltzmannH xlogx eulerEntropy
  have hshift := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun v : Vel => localMaxwellian U v * Real.log (localMaxwellian U v)) (U.bulkVel • e1)
  rw [← hshift]
  have hpt : ∀ v : Vel,
      localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1)) =
      (Real.log α * α) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
      (α / (2 * U.temp)) * (((v 0) ^ 2 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
      (α / (2 * U.temp)) * (Real.exp (-b * (v 0) ^ 2) * ((v 1) ^ 2 * Real.exp (-b * (v 1) ^ 2)) * Real.exp (-b * (v 2) ^ 2)) -
      (α / (2 * U.temp)) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * ((v 2) ^ 2 * Real.exp (-b * (v 2) ^ 2))) := by
    intro v
    have hM : localMaxwellian U (v + U.bulkVel • e1) = α * Real.exp (-(‖v‖ ^ 2) / (2 * U.temp)) := by
      unfold localMaxwellian; rw [add_sub_cancel_right]
    have hlogM : Real.log (localMaxwellian U (v + U.bulkVel • e1)) =
        Real.log α - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / (2 * U.temp) := by
      rw [hM, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
          EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]; ring
    rw [hlogM, hExpFactor v]
    ring
  simp_rw [hpt]
  rw [integral_sub4
        ((integrable_vel_separable hI0 hI0 hI0).const_mul (Real.log α * α))
        ((integrable_vel_separable hI2 hI0 hI0).const_mul (α / (2 * U.temp)))
        ((integrable_vel_separable hI0 hI2 hI0).const_mul (α / (2 * U.temp)))
        ((integrable_vel_separable hI0 hI0 hI2).const_mul (α / (2 * U.temp))),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  rw [integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
        (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
      integral_vel_separable (fun x => x ^ 2 * Real.exp (-b * x ^ 2))
        (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
      integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
        (fun x => x ^ 2 * Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
      integral_vel_separable (fun x => Real.exp (-b * x ^ 2))
        (fun x => Real.exp (-b * x ^ 2)) (fun x => x ^ 2 * Real.exp (-b * x ^ 2)),
      integral_sq_mul_exp_neg_mul_sq hb, integral_gaussian]
  have h12b : 1 / (2 * b) = U.temp := by simp only [b]; field_simp [hθ.ne']
  rw [h12b]
  have hcomb :
      Real.log α * α * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) -
      α / (2 * U.temp) * (U.temp * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b)) -
      α / (2 * U.temp) * (Real.sqrt (Real.pi / b) * (U.temp * Real.sqrt (Real.pi / b)) * Real.sqrt (Real.pi / b)) -
      α / (2 * U.temp) * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * (U.temp * Real.sqrt (Real.pi / b))) =
      (Real.log α - 3 / 2) *
        (α * (Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b) * Real.sqrt (Real.pi / b))) := by
    field_simp [hθ.ne']; ring
  rw [hcomb, hα_mul]
  simp only [α]; ring

/-- Exact Boltzmann entropy flux of a planar local Maxwellian: $\mathcal{J}_1[M_U] = q(U) = u\,\eta(U)$. -/
theorem boltzmannJ_localMaxwellian {U : EulerState} (hU : U.IsPhysical) :
    boltzmannJ (localMaxwellian U) = eulerEntropyFlux U := by
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  have hρ : 0 < U.ρ := hU.1
  set b : ℝ := (2 * U.temp)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set α : ℝ := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hα : 0 < α := div_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hI0 : Integrable (fun x : ℝ => Real.exp (-b * x ^ 2)) := integrable_exp_neg_mul_sq hb
  have hI1 : Integrable (fun x : ℝ => x * Real.exp (-b * x ^ 2)) := by
    simpa using integrable_pow_mul_exp_neg_mul_sq hb 1
  have hI2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 2
  have hI3 : Integrable (fun x : ℝ => x ^ 3 * Real.exp (-b * x ^ 2)) :=
    integrable_pow_mul_exp_neg_mul_sq hb 3
  have hExpFactor : ∀ v : Vel, localMaxwellian U (v + U.bulkVel • e1) =
      α * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) := by
    intro v
    unfold localMaxwellian
    rw [add_sub_cancel_right, exp_neg_norm_sq_div_two_temp]
  unfold boltzmannJ eulerEntropyFlux
  rw [← boltzmannH_localMaxwellian hU]
  unfold boltzmannH xlogx
  have hshift := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun v : Vel => v 0 * (localMaxwellian U v * Real.log (localMaxwellian U v))) (U.bulkVel • e1)
  have hshiftH := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun v : Vel => localMaxwellian U v * Real.log (localMaxwellian U v)) (U.bulkVel • e1)
  rw [← hshift, ← hshiftH]
  have hodd_zero : (∫ v : Vel, v 0 * (localMaxwellian U (v + U.bulkVel • e1) *
      Real.log (localMaxwellian U (v + U.bulkVel • e1)))) = 0 := by
    have hpt : ∀ v : Vel,
        v 0 * (localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1))) =
        (Real.log α * α) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * (((v 0) ^ 3 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * ((v 1) ^ 2 * Real.exp (-b * (v 1) ^ 2)) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * ((v 2) ^ 2 * Real.exp (-b * (v 2) ^ 2))) := by
      intro v
      have hM : localMaxwellian U (v + U.bulkVel • e1) = α * Real.exp (-(‖v‖ ^ 2) / (2 * U.temp)) := by
        unfold localMaxwellian; rw [add_sub_cancel_right]
      have hlogM : Real.log (localMaxwellian U (v + U.bulkVel • e1)) =
          Real.log α - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / (2 * U.temp) := by
        rw [hM, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [hlogM, hExpFactor v]; ring
    simp_rw [hpt]
    rw [integral_sub4
          ((integrable_vel_separable hI1 hI0 hI0).const_mul (Real.log α * α))
          ((integrable_vel_separable hI3 hI0 hI0).const_mul (α / (2 * U.temp)))
          ((integrable_vel_separable hI1 hI2 hI0).const_mul (α / (2 * U.temp)))
          ((integrable_vel_separable hI1 hI0 hI2).const_mul (α / (2 * U.temp))),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    rw [integral_vel_separable (fun x => x * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => x ^ 3 * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => x * Real.exp (-b * x ^ 2))
          (fun x => x ^ 2 * Real.exp (-b * x ^ 2)) (fun x => Real.exp (-b * x ^ 2)),
        integral_vel_separable (fun x => x * Real.exp (-b * x ^ 2))
          (fun x => Real.exp (-b * x ^ 2)) (fun x => x ^ 2 * Real.exp (-b * x ^ 2)),
        integral_id_mul_exp_neg_mul_sq, integral_cube_mul_exp_neg_mul_sq]
    ring
  have hint_odd : Integrable (fun v : Vel =>
      v 0 * (localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1)))) := by
    have hpt : (fun v : Vel =>
        v 0 * (localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1)))) =
        (fun v : Vel =>
        (Real.log α * α) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * (((v 0) ^ 3 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * ((v 1) ^ 2 * Real.exp (-b * (v 1) ^ 2)) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * ((v 0 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * ((v 2) ^ 2 * Real.exp (-b * (v 2) ^ 2)))) := by
      ext v
      have hM : localMaxwellian U (v + U.bulkVel • e1) = α * Real.exp (-(‖v‖ ^ 2) / (2 * U.temp)) := by
        unfold localMaxwellian; rw [add_sub_cancel_right]
      have hlogM : Real.log (localMaxwellian U (v + U.bulkVel • e1)) =
          Real.log α - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / (2 * U.temp) := by
        rw [hM, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [hlogM, hExpFactor v]; ring
    rw [hpt]
    exact (((integrable_vel_separable hI1 hI0 hI0).const_mul _).sub
      ((integrable_vel_separable hI3 hI0 hI0).const_mul _)).sub
      ((integrable_vel_separable hI1 hI2 hI0).const_mul _) |>.sub
      ((integrable_vel_separable hI1 hI0 hI2).const_mul _)
  have hint_even : Integrable (fun v : Vel =>
      U.bulkVel * (localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1)))) := by
    have hpt : (fun v : Vel =>
        localMaxwellian U (v + U.bulkVel • e1) * Real.log (localMaxwellian U (v + U.bulkVel • e1))) =
        (fun v : Vel =>
        (Real.log α * α) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * (((v 0) ^ 2 * Real.exp (-b * (v 0) ^ 2)) * Real.exp (-b * (v 1) ^ 2) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * (Real.exp (-b * (v 0) ^ 2) * ((v 1) ^ 2 * Real.exp (-b * (v 1) ^ 2)) * Real.exp (-b * (v 2) ^ 2)) -
        (α / (2 * U.temp)) * (Real.exp (-b * (v 0) ^ 2) * Real.exp (-b * (v 1) ^ 2) * ((v 2) ^ 2 * Real.exp (-b * (v 2) ^ 2)))) := by
      ext v
      have hM : localMaxwellian U (v + U.bulkVel • e1) = α * Real.exp (-(‖v‖ ^ 2) / (2 * U.temp)) := by
        unfold localMaxwellian; rw [add_sub_cancel_right]
      have hlogM : Real.log (localMaxwellian U (v + U.bulkVel • e1)) =
          Real.log α - ((v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2) / (2 * U.temp) := by
        rw [hM, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp,
            EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp only [Real.norm_eq_abs, sq_abs]; ring
      rw [hlogM, hExpFactor v]; ring
    refine Integrable.const_mul ?_ U.bulkVel
    rw [hpt]
    exact (((integrable_vel_separable hI0 hI0 hI0).const_mul _).sub
      ((integrable_vel_separable hI2 hI0 hI0).const_mul _)).sub
      ((integrable_vel_separable hI0 hI2 hI0).const_mul _) |>.sub
      ((integrable_vel_separable hI0 hI0 hI2).const_mul _)
  have hsplit : ∀ v : Vel,
      (v + U.bulkVel • e1) 0 * (localMaxwellian U (v + U.bulkVel • e1) *
        Real.log (localMaxwellian U (v + U.bulkVel • e1))) =
      v 0 * (localMaxwellian U (v + U.bulkVel • e1) *
        Real.log (localMaxwellian U (v + U.bulkVel • e1))) +
      U.bulkVel * (localMaxwellian U (v + U.bulkVel • e1) *
        Real.log (localMaxwellian U (v + U.bulkVel • e1))) := by
    intro v
    have hv0 : (v + U.bulkVel • e1) 0 = v 0 + U.bulkVel := by simp [e1]
    rw [hv0]; ring
  simp_rw [hsplit]
  rw [integral_add hint_odd hint_even, hodd_zero, zero_add, integral_const_mul]

/-- Exact decomposition $\mathcal{H}_1[F_0] = \eta(\mathcal{M} F_0) + H_0$ when $\mathcal{M} F_0$ is physical (Proof of Thm 1.4(i)). -/
theorem boltzmannH_eq_eulerEntropy_add_initialRelEntropy
    {F0 : Vel → ℝ} {U0 : EulerState} (hU0 : U0.IsPhysical)
    (hmom : moments F0 = U0)
    (hInt1 : Integrable F0) (hInt2 : Integrable (fun v : Vel => v 0 * F0 v))
    (hInt3 : Integrable (fun v : Vel => ‖v‖ ^ 2 * F0 v))
    (hIntH : Integrable (fun v : Vel => F0 v * Real.log (F0 v))) :
    boltzmannH F0 = eulerEntropy U0 +
      ∫ v : Vel, F0 v * Real.log (F0 v / localMaxwellian U0 v) := by
  have hθ : 0 < U0.temp := EulerState.temp_pos hU0
  have hρ : 0 < U0.ρ := hU0.1
  set α : ℝ := U0.ρ / (2 * Real.pi * U0.temp) ^ ((3 : ℝ) / 2)
  have hα : 0 < α := div_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  have hnorm_e1 : ‖e1‖ = 1 := by simp [e1]
  have hlog_pt : ∀ v : Vel,
      F0 v * Real.log (F0 v / localMaxwellian U0 v) =
      F0 v * Real.log (F0 v) -
        (Real.log α * F0 v -
          (1 / (2 * U0.temp)) * (‖v‖ ^ 2 * F0 v - 2 * U0.bulkVel * (v 0 * F0 v) + U0.bulkVel ^ 2 * F0 v)) := by
    intro v
    have hMpos : 0 < localMaxwellian U0 v := localMaxwellian_pos hU0 v
    by_cases h0 : F0 v = 0
    · simp [h0]
    · rw [Real.log_div h0 hMpos.ne']
      have hM : localMaxwellian U0 v = α * Real.exp (-(‖v - U0.bulkVel • e1‖ ^ 2) / (2 * U0.temp)) := rfl
      have hlogM : Real.log (localMaxwellian U0 v) =
          Real.log α - (‖v - U0.bulkVel • e1‖ ^ 2) / (2 * U0.temp) := by
        rw [hM, Real.log_mul hα.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
      have hsq : ‖v - U0.bulkVel • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * U0.bulkVel * v 0 + U0.bulkVel ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hnorm_e1, mul_one, sq_abs,
            inner_smul_right, show inner ℝ v e1 = v 0 by
              simp [e1, EuclideanSpace.inner_single_right]]
        ring
      rw [hlogM, hsq]; ring
  have hIntM : Integrable (fun v : Vel =>
      Real.log α * F0 v -
        (1 / (2 * U0.temp)) * (‖v‖ ^ 2 * F0 v - 2 * U0.bulkVel * (v 0 * F0 v) + U0.bulkVel ^ 2 * F0 v)) := by
    have ha := hInt1.const_mul (Real.log α)
    have hb := hInt3.sub (hInt2.const_mul (2 * U0.bulkVel))
    have hc := (hb.add (hInt1.const_mul (U0.bulkVel ^ 2))).const_mul (1 / (2 * U0.temp))
    exact ha.sub hc
  have hIntVal : (∫ v : Vel,
      (Real.log α * F0 v -
        (1 / (2 * U0.temp)) * (‖v‖ ^ 2 * F0 v - 2 * U0.bulkVel * (v 0 * F0 v) + U0.bulkVel ^ 2 * F0 v))) =
      eulerEntropy U0 := by
    have ha := hInt1.const_mul (Real.log α)
    have hb1 : Integrable (fun v : Vel => ‖v‖ ^ 2 * F0 v - 2 * U0.bulkVel * (v 0 * F0 v)) :=
      hInt3.sub (hInt2.const_mul (2 * U0.bulkVel))
    have hb2 : Integrable (fun v : Vel =>
        (‖v‖ ^ 2 * F0 v - 2 * U0.bulkVel * (v 0 * F0 v)) + U0.bulkVel ^ 2 * F0 v) :=
      hb1.add (hInt1.const_mul (U0.bulkVel ^ 2))
    rw [integral_sub ha (hb2.const_mul _), integral_const_mul, integral_const_mul,
        integral_add hb1 (hInt1.const_mul _), integral_sub hInt3 (hInt2.const_mul _),
        integral_const_mul, integral_const_mul]
    have hρeq : (∫ v : Vel, F0 v) = U0.ρ := congrArg EulerState.ρ hmom
    have hmeq : (∫ v : Vel, v 0 * F0 v) = U0.m := congrArg EulerState.m hmom
    have hEeq : (∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F0 v) = U0.E := congrArg EulerState.E hmom
    have h3eq : (∫ v : Vel, ‖v‖ ^ 2 * F0 v) = 2 * U0.E := by
      have h : (∫ v : Vel, (1 / 2 : ℝ) * (‖v‖ ^ 2 * F0 v)) = U0.E := by
        simpa [mul_assoc] using hEeq
      rw [integral_const_mul] at h; linarith
    rw [hρeq, hmeq, h3eq]
    have hrat : (1 / (2 * U0.temp)) * (2 * U0.E - 2 * U0.bulkVel * U0.m + U0.bulkVel ^ 2 * U0.ρ) =
        (3 / 2 : ℝ) * U0.ρ := by
      have hpos : 2 * U0.ρ * U0.E - U0.m ^ 2 ≠ 0 := by linarith [hU0.2]
      unfold EulerState.temp EulerState.bulkVel
      field_simp [hρ.ne', hpos]
      ring
    rw [hrat]
    unfold eulerEntropy
    simp only [α]
    ring
  simp_rw [hlog_pt]
  rw [integral_sub hIntH hIntM, hIntVal]
  unfold boltzmannH xlogx
  ring

end HardSphereEuler
