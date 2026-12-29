-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Witness
public import HardSphereEuler.Proofs.KernelAndBoost
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Lemmas 2.2 & 2.4: Hard-Sphere Collision Frequency Bounds and Bilinear Collision Bounds

- `lem_nu_bounds` (Lemma 2.2, eq. 2.12): $\nu_0 \langle v \rangle \le \nu(v) \le \nu_1 \langle v \rangle$
  at $\bar u = 0$, with explicit constants
  $\nu_0 = \frac{\pi}{2}\bar\rho\min(1, 2\sqrt{2\bar\theta/\pi})$,
  $\nu_1 = \pi\bar\rho(1 + 2\sqrt{2\bar\theta/\pi})$.
- `lem_nu_bounds_boosted`: Arbitrary bulk velocity $\bar u \in \mathbb{R}$, including the laboratory
  drift bound $|v_1| \le \nu_0^{-1}(1 + |\bar u|)\nu(v)$ (eq. 4.1).
- `lem_Q_bounds` (Lemma 2.4): Multiplicative Gaussian bounds for $Q^\pm, Q$ in
  $w_q$ and bilinear $V'$ bound $\|Q^\pm(f, g)\|_{V'} \le C_V(\|f\|_V \|g\|_H + \|f\|_H \|g\|_V)$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-! ### Auxiliary lemmas -/

/-- Total mass of the sphere measure, as a real number. -/
private noncomputable def SK : ℝ := ((sphereSurfaceMeasure 3) Set.univ).toReal

private lemma SK_nonneg : 0 ≤ SK := by
  first
    | exact ENNReal.toReal_nonneg

private lemma SK_ofReal : (sphereSurfaceMeasure 3) Set.univ = ENNReal.ofReal SK := by
  first
    | exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm

private lemma one_le_br (v : Vel) : 1 ≤ velBracket v := by
  first
    | have h : (1 : ℝ) ^ 2 ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
      exact (le_abs_self _).trans (Real.abs_le_sqrt h)

private lemma norm_le_br (v : Vel) : ‖v‖ ≤ velBracket v := by
  first
    | have h : ‖v‖ ^ 2 ≤ 1 + ‖v‖ ^ 2 := by linarith
      exact (le_abs_self _).trans (Real.abs_le_sqrt h)

private lemma br_le (v : Vel) : velBracket v ≤ 1 + ‖v‖ := by
  first
    | have h := norm_nonneg v
      exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

private lemma norm_sub_le_br (v w : Vel) : ‖v - w‖ ≤ velBracket v * (1 + ‖w‖) := by
  first
    | have h1 := norm_sub_le v w
      have h2 := norm_le_br v
      have h3 := mul_nonneg (norm_nonneg w) (sub_nonneg.mpr (one_le_br v))
      nlinarith

private lemma inv_bd {n B N : ℝ} (hn : 0 < n) (h : n * B ≤ N) : B ≤ n⁻¹ * N := by
  first
    | have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hn.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hn.ne', one_mul] at h1

private lemma inner_bd (z : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) : |inner ℝ z σ| ≤ ‖z‖ := by
  first
    | have h := abs_real_inner_le_norm z σ
      rwa [hσ, mul_one] at h

/-! ### Gaussian integrals -/

private lemma gauss_integral {b : ℝ} (hb : 0 < b) :
    (∫ v : Vel, Real.exp (-b * ‖v‖ ^ 2)) = (Real.pi / b) ^ ((3 : ℝ) / 2) := by
  first
    | have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hb
      have e : ((Module.finrank ℝ Vel : ℕ) : ℝ) = 3 := by simp
      rw [e] at h
      exact h

private lemma gauss_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => Real.exp (-b * ‖v‖ ^ 2)) := by
  first
    | by_contra hn
      have h1 := gauss_integral hb
      rw [integral_undef hn] at h1
      have h2 : 0 < (Real.pi / b) ^ ((3 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
      linarith

private lemma gauss_moment_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => ‖v‖ * Real.exp (-b * ‖v‖ ^ 2)) := by
  first
    | have hi := (gauss_integrable (half_pos hb)).const_mul (1 + 2 / b)
      refine hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (Filter.Eventually.of_forall fun v => ?_)
      show ‖‖v‖ * Real.exp (-b * ‖v‖ ^ 2)‖ ≤ (1 + 2 / b) * Real.exp (-(b / 2) * ‖v‖ ^ 2)
      have h1 := Real.add_one_le_exp (b / 2 * ‖v‖ ^ 2)
      have h4 : 0 < 2 / b := div_pos two_pos hb
      have hbb : 2 / b * (b / 2) = 1 := by field_simp
      have h5 : 0 ≤ b / 2 * ‖v‖ ^ 2 := by positivity
      have h3 : (1 + 2 / b) * (b / 2 * ‖v‖ ^ 2 + 1) = 1 + 2 / b + ‖v‖ ^ 2 + b / 2 * ‖v‖ ^ 2 := by
        linear_combination (‖v‖ ^ 2) * hbb
      have h6 : (1 + 2 / b) * (b / 2 * ‖v‖ ^ 2 + 1)
          ≤ (1 + 2 / b) * Real.exp (b / 2 * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      have h2 : ‖v‖ ≤ (1 + 2 / b) * Real.exp (b / 2 * ‖v‖ ^ 2) := by
        nlinarith [sq_nonneg (‖v‖ - 1)]
      have h7 : Real.exp (-b * ‖v‖ ^ 2)
          = Real.exp (-(b / 2) * ‖v‖ ^ 2) * Real.exp (-(b / 2) * ‖v‖ ^ 2) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have h8 : Real.exp (b / 2 * ‖v‖ ^ 2) * Real.exp (-(b / 2) * ‖v‖ ^ 2) = 1 := by
        have hz : b / 2 * ‖v‖ ^ 2 + -(b / 2) * ‖v‖ ^ 2 = 0 := by ring
        rw [← Real.exp_add, hz, Real.exp_zero]
      have hE : 0 ≤ Real.exp (-(b / 2) * ‖v‖ ^ 2) := (Real.exp_pos _).le
      have h9 : ‖v‖ * Real.exp (-(b / 2) * ‖v‖ ^ 2) ≤ 1 + 2 / b := by
        calc ‖v‖ * Real.exp (-(b / 2) * ‖v‖ ^ 2)
            ≤ ((1 + 2 / b) * Real.exp (b / 2 * ‖v‖ ^ 2)) * Real.exp (-(b / 2) * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h2 hE
          _ = (1 + 2 / b) * (Real.exp (b / 2 * ‖v‖ ^ 2) * Real.exp (-(b / 2) * ‖v‖ ^ 2)) := by ring
          _ = 1 + 2 / b := by rw [h8, mul_one]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), h7, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h9 hE

private lemma ball_vol : (volume (Metric.ball (0 : Vel) 1)).toReal = 4 * Real.pi / 3 := by
  first
    | have hp : (0 : ℝ) ≤ Real.pi * 4 / 3 := by positivity
      rw [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal zero_le_one, ENNReal.toReal_ofReal hp]
      ring
    | have hp : (0 : ℝ) ≤ Real.pi * 4 / 3 := by positivity
      have hp' : (0 : ℝ) ≤ 4 / 3 * Real.pi := by positivity
      have hp'' : (0 : ℝ) ≤ 4 * Real.pi / 3 := by positivity
      simp [EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_ofReal, hp, hp', hp'']
      try ring

private lemma radial_moment {b : ℝ} (hb : 0 < b) :
    (∫ y in Set.Ioi (0 : ℝ), y ^ 2 • (y * Real.exp (-b * y ^ 2))) = (b ^ 2)⁻¹ * (1 / 2) := by
  first
    | have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 3) (b := b)
        (by norm_num) (by norm_num) hb
      have ha : -((3 : ℝ) + 1) / 2 = -2 := by norm_num
      have ha' : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
      have hG : Real.Gamma 2 = 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
          mul_one]
      rw [ha, ha', hG, Real.rpow_neg hb.le, Real.rpow_two, mul_one] at h
      rw [← h]
      refine setIntegral_congr_fun measurableSet_Ioi (fun y _ => ?_)
      show y ^ 2 • (y * Real.exp (-b * y ^ 2)) = y ^ (3 : ℝ) * Real.exp (-b * y ^ (2 : ℝ))
      have h3 : y ^ (3 : ℝ) = y ^ 3 := by exact_mod_cast Real.rpow_natCast y 3
      rw [h3, Real.rpow_two, smul_eq_mul]
      ring

private lemma gauss_moment {b : ℝ} (hb : 0 < b) :
    (∫ v : Vel, ‖v‖ * Real.exp (-b * ‖v‖ ^ 2)) = 2 * Real.pi / b ^ 2 := by
  first
    | have h := integral_fun_norm_addHaar (volume : Measure Vel)
        (fun r : ℝ => r * Real.exp (-b * r ^ 2))
      have e : Module.finrank ℝ Vel = 3 := by simp
      rw [e] at h
      have h' : (∫ v : Vel, ‖v‖ * Real.exp (-b * ‖v‖ ^ 2))
          = 3 • (volume (Metric.ball (0 : Vel) 1)).toReal •
            ∫ y in Set.Ioi (0 : ℝ), y ^ 2 • (y * Real.exp (-b * y ^ 2)) := h
      rw [h', ball_vol, radial_moment hb, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring

private lemma const_one {ρ θ : ℝ} (hθ : 0 < θ) :
    ρ / (2 * Real.pi * θ) ^ ((3 : ℝ) / 2) * (Real.pi / (1 / (2 * θ))) ^ ((3 : ℝ) / 2) = ρ := by
  first
    | have h : Real.pi / (1 / (2 * θ)) = 2 * Real.pi * θ := by
        rw [div_div_eq_mul_div, div_one]
        ring
      have hT : 0 < 2 * Real.pi * θ := mul_pos (mul_pos two_pos Real.pi_pos) hθ
      have hne : (2 * Real.pi * θ) ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
      rw [h, div_mul_eq_mul_div, div_eq_iff hne]

private lemma const_two {ρ θ : ℝ} (hθ : 0 < θ) :
    ρ / (2 * Real.pi * θ) ^ ((3 : ℝ) / 2) * (2 * Real.pi / (1 / (2 * θ)) ^ 2)
      = ρ * (2 * Real.sqrt (2 * θ / Real.pi)) := by
  first
    | have hpi := Real.pi_pos
      have hT : 0 < 2 * Real.pi * θ := mul_pos (mul_pos two_pos hpi) hθ
      have hr : (2 * Real.pi * θ) ^ ((3 : ℝ) / 2)
          = (2 * Real.pi * θ) * Real.sqrt (2 * Real.pi * θ) := by
        have h32 : ((3 : ℝ) / 2) = 1 + 1 / 2 := by norm_num
        rw [Real.sqrt_eq_rpow, h32, Real.rpow_add hT, Real.rpow_one]
      have hsq : 2 * θ / Real.pi * (2 * Real.pi * θ) = (2 * θ) ^ 2 := by
        have hpp : Real.pi * Real.pi⁻¹ = 1 := mul_inv_cancel₀ hpi.ne'
        rw [div_eq_mul_inv]
        linear_combination (4 * θ ^ 2) * hpp
      have hs : Real.sqrt (2 * θ / Real.pi) * Real.sqrt (2 * Real.pi * θ) = 2 * θ := by
        rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * θ / Real.pi), hsq,
          Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * θ)]
      have hs0 : 0 < Real.sqrt (2 * Real.pi * θ) := Real.sqrt_pos.mpr hT
      have hk : 2 * Real.pi / (1 / (2 * θ)) ^ 2 = 8 * Real.pi * θ ^ 2 := by
        rw [one_div, inv_pow, div_inv_eq_mul]
        ring
      rw [hr, hk, div_mul_eq_mul_div, div_eq_iff (mul_pos hT hs0).ne']
      linear_combination (-(ρ * 2 * (2 * Real.pi * θ))) * hs

private lemma maxw_form {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) :
    ∃ b c : ℝ, 0 < b ∧ (∀ w : Vel, localMaxwellian U w = c * Real.exp (-b * ‖w‖ ^ 2)) ∧
      c * (Real.pi / b) ^ ((3 : ℝ) / 2) = U.ρ ∧
      c * (2 * Real.pi / b ^ 2) = U.ρ * (2 * Real.sqrt (2 * U.temp / Real.pi)) := by
  first
    | have hθ : 0 < U.temp := EulerState.temp_pos hU
      refine ⟨1 / (2 * U.temp), U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2), by positivity,
        fun w => ?_, const_one hθ, const_two hθ⟩
      have he : -(‖w‖ ^ 2) / (2 * U.temp) = -(1 / (2 * U.temp)) * ‖w‖ ^ 2 := by ring
      simp only [localMaxwellian, h0, zero_smul, sub_zero]
      rw [he]

private lemma maxw_facts {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) :
    Continuous (localMaxwellian U) ∧
    (∀ w : Vel, localMaxwellian U (-w) = localMaxwellian U w) ∧
    Integrable (localMaxwellian U) ∧
    Integrable (fun w : Vel => ‖w‖ * localMaxwellian U w) ∧
    (∫ w : Vel, localMaxwellian U w) = U.ρ ∧
    (∫ w : Vel, ‖w‖ * localMaxwellian U w)
      = U.ρ * (2 * Real.sqrt (2 * U.temp / Real.pi)) := by
  first
    | obtain ⟨b, c, hb, hform, hc1, hc2⟩ := maxw_form hU h0
      have hfun : localMaxwellian U = fun w : Vel => c * Real.exp (-b * ‖w‖ ^ 2) := funext hform
      have hmom : (fun w : Vel => ‖w‖ * localMaxwellian U w)
          = fun w : Vel => c * (‖w‖ * Real.exp (-b * ‖w‖ ^ 2)) := by
        funext w
        rw [hform w]
        ring
      refine ⟨?_, fun w => ?_, ?_, ?_, ?_, ?_⟩
      · rw [hfun]
        fun_prop
      · rw [hform, hform, norm_neg]
      · rw [hfun]
        exact (gauss_integrable hb).const_mul c
      · rw [hmom]
        exact (gauss_moment_integrable hb).const_mul c
      · rw [hfun, integral_const_mul, gauss_integral hb, hc1]
      · rw [hmom, integral_const_mul, gauss_moment hb, hc2]

private lemma kernel_integrable {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0)
    (v : Vel) : Integrable (fun w : Vel => ‖v - w‖ * localMaxwellian U w) := by
  first
    | obtain ⟨hc, -, h1, h2, -, -⟩ := maxw_facts hU h0
      refine ((h1.const_mul ‖v‖).add h2).mono'
        (Continuous.aestronglyMeasurable (((continuous_const.sub continuous_id).norm).mul hc))
        (Filter.Eventually.of_forall fun w => ?_)
      have hp := (localMaxwellian_pos hU w).le
      show ‖‖v - w‖ * localMaxwellian U w‖
        ≤ ‖v‖ * localMaxwellian U w + ‖w‖ * localMaxwellian U w
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hp), ← add_mul]
      exact mul_le_mul_of_nonneg_right (norm_sub_le v w) hp

private lemma parallelogram_bd (v w : Vel) : ‖v‖ + ‖w‖ ≤ ‖v - w‖ + ‖v + w‖ := by
  first
    | have ha : ‖(2 : ℝ) • v‖ ≤ ‖v - w‖ + ‖v + w‖ := by
        have h : (2 : ℝ) • v = (v - w) + (v + w) := by
          rw [two_smul]
          abel
        rw [h]
        exact norm_add_le _ _
      have hb : ‖(2 : ℝ) • w‖ ≤ ‖v + w‖ + ‖v - w‖ := by
        have h : (2 : ℝ) • w = (v + w) - (v - w) := by
          rw [two_smul]
          abel
        rw [h]
        exact norm_sub_le _ _
      have h2 : ‖(2 : ℝ)‖ = 2 := Real.norm_of_nonneg (by norm_num)
      rw [norm_smul, h2] at ha hb
      linarith

private lemma kernel_upper {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) (v : Vel) :
    (∫ w : Vel, ‖v - w‖ * localMaxwellian U w)
      ≤ velBracket v * (U.ρ + U.ρ * (2 * Real.sqrt (2 * U.temp / Real.pi))) := by
  first
    | obtain ⟨-, -, h1, h2, h3, h4⟩ := maxw_facts hU h0
      have hi : Integrable (fun w : Vel =>
          velBracket v * (localMaxwellian U w + ‖w‖ * localMaxwellian U w)) :=
        (h1.add h2).const_mul (velBracket v)
      have h : (∫ w : Vel, ‖v - w‖ * localMaxwellian U w)
          ≤ ∫ w : Vel, velBracket v * (localMaxwellian U w + ‖w‖ * localMaxwellian U w) := by
        refine integral_mono (kernel_integrable hU h0 v) hi (fun w => ?_)
        show ‖v - w‖ * localMaxwellian U w
          ≤ velBracket v * (localMaxwellian U w + ‖w‖ * localMaxwellian U w)
        have hh := mul_le_mul_of_nonneg_right (norm_sub_le_br v w) (localMaxwellian_pos hU w).le
        linarith
      rwa [integral_const_mul, integral_add h1 h2, h3, h4] at h

private lemma kernel_lower {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) (v : Vel) :
    ‖v‖ * U.ρ + U.ρ * (2 * Real.sqrt (2 * U.temp / Real.pi))
      ≤ 2 * ∫ w : Vel, ‖v - w‖ * localMaxwellian U w := by
  first
    | obtain ⟨-, heven, h1, h2, h3, h4⟩ := maxw_facts hU h0
      have hk := kernel_integrable hU h0 v
      have hneg : (∫ w : Vel, ‖v + w‖ * localMaxwellian U w)
          = ∫ w : Vel, ‖v - w‖ * localMaxwellian U w := by
        have h := integral_neg_eq_self (fun w : Vel => ‖v - w‖ * localMaxwellian U w)
          (volume : Measure Vel)
        simp only [sub_neg_eq_add, heven] at h
        exact h
      have hk' : Integrable (fun w : Vel => ‖v + w‖ * localMaxwellian U w) := by
        have h := hk.comp_neg
        simp only [sub_neg_eq_add, heven] at h
        exact h
      have h1' : Integrable (fun w : Vel => ‖v‖ * localMaxwellian U w) := h1.const_mul ‖v‖
      have h : (∫ w : Vel, (‖v‖ * localMaxwellian U w + ‖w‖ * localMaxwellian U w))
          ≤ ∫ w : Vel, (‖v - w‖ * localMaxwellian U w + ‖v + w‖ * localMaxwellian U w) := by
        refine integral_mono (h1'.add h2) (hk.add hk') (fun w => ?_)
        show ‖v‖ * localMaxwellian U w + ‖w‖ * localMaxwellian U w
          ≤ ‖v - w‖ * localMaxwellian U w + ‖v + w‖ * localMaxwellian U w
        have hh := mul_le_mul_of_nonneg_right (parallelogram_bd v w) (localMaxwellian_pos hU w).le
        linarith
      rw [integral_add h1' h2, integral_add hk hk', integral_const_mul, h3, h4, hneg] at h
      linarith

/-- **Lemma 2.2 (Collision frequency bounds at $\bar u = 0$, eq. 2.12).** -/
theorem lem_nu_bounds {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0) :
    ∀ v : Vel,
      nuLowerConst Ubar * velBracket v ≤ collFreq (localMaxwellian Ubar) v ∧
      collFreq (localMaxwellian Ubar) v ≤ nuUpperConst Ubar * velBracket v := by
  first
    | intro v
      have hpi := Real.pi_pos
      have hρ : 0 < Ubar.ρ := hU.1
      have hθ : 0 < Ubar.temp := EulerState.temp_pos hU
      have hup := kernel_upper hU h0 v
      have hlo := kernel_lower hU h0 v
      have hm : 0 ≤ 2 * Real.sqrt (2 * Ubar.temp / Real.pi) := by positivity
      unfold nuLowerConst nuUpperConst collFreq
      generalize (∫ w : Vel, ‖v - w‖ * localMaxwellian Ubar w) = I at hup hlo ⊢
      generalize 2 * Real.sqrt (2 * Ubar.temp / Real.pi) = m at hup hlo hm ⊢
      constructor
      · have hk1 : min 1 m ≤ 1 := min_le_left _ _
        have hk2 : min 1 m ≤ m := min_le_right _ _
        have hk0 : 0 ≤ min 1 m := le_min zero_le_one hm
        have hs1 : min 1 m * velBracket v ≤ min 1 m * (1 + ‖v‖) :=
          mul_le_mul_of_nonneg_left (br_le v) hk0
        have hs2 : min 1 m * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hk1 (norm_nonneg v)
        have hs3 : min 1 m * velBracket v ≤ ‖v‖ + m := by linarith
        have hs4 : Ubar.ρ * (min 1 m * velBracket v) ≤ Ubar.ρ * (‖v‖ + m) :=
          mul_le_mul_of_nonneg_left hs3 hρ.le
        have hs5 : Ubar.ρ * (min 1 m * velBracket v) ≤ 2 * I := by linarith
        have hs6 := mul_le_mul_of_nonneg_left hs5 (half_pos hpi).le
        linarith
      · have hs := mul_le_mul_of_nonneg_left hup hpi.le
        linarith

/-- Rest-frame state with the same density and temperature. -/
private noncomputable def restState (U : EulerState) : EulerState :=
  ⟨U.ρ, 0, 3 / 2 * U.ρ * U.temp⟩

private lemma restState_phys {U : EulerState} (hU : U.IsPhysical) : (restState U).IsPhysical := by
  first
    | have hρ : 0 < U.ρ := hU.1
      have hθ : 0 < U.temp := EulerState.temp_pos hU
      refine ⟨hρ, ?_⟩
      show (0 : ℝ) ^ 2 < 2 * U.ρ * (3 / 2 * U.ρ * U.temp)
      have h : 0 < 2 * U.ρ * (3 / 2 * U.ρ * U.temp) := by positivity
      linarith

private lemma restState_bulk (U : EulerState) : (restState U).bulkVel = 0 := by
  first
    | show (0 : ℝ) / U.ρ = 0
      exact zero_div _

private lemma restState_temp {U : EulerState} (hU : U.IsPhysical) :
    (restState U).temp = U.temp := by
  first
    | have hρ : 0 < U.ρ := hU.1
      show (2 * U.ρ * (3 / 2 * U.ρ * U.temp) - (0 : ℝ) ^ 2) / (3 * U.ρ ^ 2) = U.temp
      have hne : (3 * U.ρ ^ 2) ≠ 0 := by positivity
      rw [div_eq_iff hne]
      ring

private lemma restState_maxw {U : EulerState} (hU : U.IsPhysical) :
    localMaxwellian (restState U) = velShift U.bulkVel (localMaxwellian U) := by
  first
    | funext w
      have hd : (restState U).ρ = U.ρ := rfl
      simp only [localMaxwellian, velShift, restState_bulk, restState_temp hU, hd, zero_smul,
        sub_zero, add_sub_cancel_right]

private lemma coord_bd (x : Vel) : |x 0| ≤ ‖x‖ := by
  first
    | exact PiLp.norm_apply_le x 0
    | simpa using PiLp.norm_apply_le x 0

/-- **Lemma 2.2 (Boosted collision frequency and laboratory drift bounds, arbitrary $\bar u \in \mathbb{R}$).** -/
theorem lem_nu_bounds_boosted {Ubar : EulerState} (hU : Ubar.IsPhysical) :
    ∀ v : Vel,
      nuLowerConst Ubar * velBracket (v - Ubar.bulkVel • e1) ≤
        collFreq (localMaxwellian Ubar) v ∧
      collFreq (localMaxwellian Ubar) v ≤
        nuUpperConst Ubar * velBracket (v - Ubar.bulkVel • e1) ∧
      |v 0| ≤ (nuLowerConst Ubar)⁻¹ * (1 + |Ubar.bulkVel|) *
        collFreq (localMaxwellian Ubar) v := by
  first
    | intro v
      have h := lem_nu_bounds (restState_phys hU) (restState_bulk Ubar) (v - Ubar.bulkVel • e1)
      have hd : (restState Ubar).ρ = Ubar.ρ := rfl
      have hlc : nuLowerConst (restState Ubar) = nuLowerConst Ubar := by
        unfold nuLowerConst
        rw [restState_temp hU, hd]
      have huc : nuUpperConst (restState Ubar) = nuUpperConst Ubar := by
        unfold nuUpperConst
        rw [restState_temp hU, hd]
      rw [restState_maxw hU, collFreq_velShift, sub_add_cancel, hlc, huc] at h
      refine ⟨h.1, h.2, ?_⟩
      have hB := inv_bd (nuLowerConst_pos hU) h.1
      have hc : (v - Ubar.bulkVel • e1) 0 = v 0 - Ubar.bulkVel := by simp [e1]
      have h1 := coord_bd (v - Ubar.bulkVel • e1)
      rw [hc] at h1
      have h2 := norm_le_br (v - Ubar.bulkVel • e1)
      have h3 := one_le_br (v - Ubar.bulkVel • e1)
      have h4 := abs_nonneg Ubar.bulkVel
      have h5 : |v 0| ≤ |v 0 - Ubar.bulkVel| + |Ubar.bulkVel| := by
        have a1 := abs_le.mp (le_refl |v 0 - Ubar.bulkVel|)
        have a2 := abs_le.mp (le_refl |Ubar.bulkVel|)
        exact abs_le.mpr ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
      have h6 : |Ubar.bulkVel| * 1 ≤ |Ubar.bulkVel| * velBracket (v - Ubar.bulkVel • e1) :=
        mul_le_mul_of_nonneg_left h3 h4
      have h7 := mul_le_mul_of_nonneg_left hB (by linarith : 0 ≤ 1 + |Ubar.bulkVel|)
      linarith
/-! ### Part 1 of Lemma 2.4: pointwise Gaussian bounds -/

private lemma measurable_post : Measurable
    (fun q : (Vel × Vel) × Vel => elasticPostVel q.1.1 q.1.2 q.2) := by
  first
    | have h : Continuous (fun q : (Vel × Vel) × Vel =>
          q.1.1 - (inner ℝ (q.1.1 - q.1.2) q.2 : ℝ) • q.2) := by fun_prop
      exact h.measurable

private lemma measurable_postStar : Measurable
    (fun q : (Vel × Vel) × Vel => elasticPostVelStar q.1.1 q.1.2 q.2) := by
  first
    | have h : Continuous (fun q : (Vel × Vel) × Vel =>
          q.1.2 + (inner ℝ (q.1.1 - q.1.2) q.2 : ℝ) • q.2) := by fun_prop
      exact h.measurable

private lemma ae_post {P : Vel → Prop} (hP : ∀ᵐ v : Vel, P v) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
      P (elasticPostVel v w σ) ∧ P (elasticPostVelStar v w σ) := by
  first
    | obtain ⟨s, hsP, hsm, hs0⟩ :
          ∃ s : Set Vel, (∀ v, v ∉ s → P v) ∧ MeasurableSet s ∧ volume s = 0 := by
        refine ⟨toMeasurable volume {v : Vel | ¬ P v}, fun v hv => ?_,
          measurableSet_toMeasurable _ _, ?_⟩
        · by_contra h
          have hm : v ∈ {v : Vel | ¬ P v} := h
          exact hv (subset_toMeasurable volume {v : Vel | ¬ P v} hm)
        · rw [measure_toMeasurable]
          exact ae_iff.mp hP
      have hs' : ∀ᵐ v : Vel, v ∉ s := by
        first
          | exact compl_mem_ae_iff.mpr hs0
          | (rw [ae_iff]
             simpa using hs0)
      have hq : ∀ᵐ p : Vel × Vel ∂((volume : Measure Vel).prod volume), p.1 ∉ s ∧ p.2 ∉ s := by
        have a1 := (Measure.quasiMeasurePreserving_fst
          (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))).ae hs'
        have a2 := (Measure.quasiMeasurePreserving_snd
          (μ := (volume : Measure Vel)) (ν := (volume : Measure Vel))).ae hs'
        filter_upwards [a1, a2] with p b1 b2
        exact ⟨b1, b2⟩
      have hk1 : ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
          ∀ᵐ p : Vel × Vel ∂((volume : Measure Vel).prod volume),
            elasticPostVel p.1 p.2 σ ∉ s ∧ elasticPostVelStar p.1 p.2 σ ∉ s := by
        filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
        have hq' : ∀ᵐ p : Vel × Vel, p.1 ∉ s ∧ p.2 ∉ s := hq
        have h : ∀ᵐ p : Vel × Vel, (elasticCollisionEquiv σ hσ p).1 ∉ s ∧
            (elasticCollisionEquiv σ hσ p).2 ∉ s :=
          (measurePreserving_elasticCollisionEquiv σ hσ).quasiMeasurePreserving.ae
            (p := fun p : Vel × Vel => p.1 ∉ s ∧ p.2 ∉ s) hq'
        have h' : ∀ᵐ p : Vel × Vel,
            elasticPostVel p.1 p.2 σ ∉ s ∧ elasticPostVelStar p.1 p.2 σ ∉ s := by
          refine h.mono fun p hp => ?_
          rw [elasticCollisionEquiv_apply] at hp
          exact hp
        exact h'
      have hsw : Measurable (fun x : Vel × (Vel × Vel) => (x.2, x.1)) :=
        measurable_snd.prodMk measurable_fst
      have hmeas : MeasurableSet {x : Vel × (Vel × Vel) |
          elasticPostVel x.2.1 x.2.2 x.1 ∉ s ∧ elasticPostVelStar x.2.1 x.2.2 x.1 ∉ s} :=
        ((measurable_post.comp hsw) hsm.compl).inter ((measurable_postStar.comp hsw) hsm.compl)
      have hk2 : ∀ᵐ p : Vel × Vel ∂((volume : Measure Vel).prod volume),
          ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
            elasticPostVel p.1 p.2 σ ∉ s ∧ elasticPostVelStar p.1 p.2 σ ∉ s :=
        (Measure.ae_ae_comm (p := fun (σ : Vel) (p : Vel × Vel) =>
          elasticPostVel p.1 p.2 σ ∉ s ∧ elasticPostVelStar p.1 p.2 σ ∉ s) hmeas).mp hk1
      have hk3 : ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
          elasticPostVel v w σ ∉ s ∧ elasticPostVelStar v w σ ∉ s :=
        Measure.ae_ae_of_ae_prod hk2
      filter_upwards [hk3] with v hv
      filter_upwards [hv] with w hw
      filter_upwards [hw] with σ hσ
      exact ⟨hsP _ hσ.1, hsP _ hσ.2⟩

private lemma jap_integrable {q : ℝ} (hq : 0 < q) :
    Integrable (fun w : Vel => (1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2)) := by
  first
    | refine ((gauss_integrable hq).add (gauss_moment_integrable hq)).congr
        (Filter.Eventually.of_forall fun w => ?_)
      show Real.exp (-q * ‖w‖ ^ 2) + ‖w‖ * Real.exp (-q * ‖w‖ ^ 2)
        = (1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2)
      ring

private lemma Q_aux {q : ℝ} (hq : 0 < q) (v : Vel) {T : Vel → Vel → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ᵐ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3), |T w σ| ≤ D * Real.exp (-q * ‖w‖ ^ 2)) :
    |∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * T w σ ∂(sphereSurfaceMeasure 3))|
      ≤ SK * (D * (velBracket v * ∫ w : Vel, (1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2))) := by
  first
    | have hi : Integrable (fun w : Vel =>
          (SK * (D * velBracket v)) * ((1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2))) :=
        (jap_integrable hq).const_mul _
      have h1 : ∀ᵐ w : Vel, ‖∫ σ : Vel, |inner ℝ (v - w) σ| * T w σ ∂(sphereSurfaceMeasure 3)‖
          ≤ (SK * (D * velBracket v)) * ((1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2)) := by
        filter_upwards [h] with w hw
        have hE : 0 ≤ Real.exp (-q * ‖w‖ ^ 2) := (Real.exp_pos _).le
        have hin : ∀ᵐ σ ∂(sphereSurfaceMeasure 3), ‖|inner ℝ (v - w) σ| * T w σ‖
            ≤ ‖v - w‖ * (D * Real.exp (-q * ‖w‖ ^ 2)) := by
          filter_upwards [hw, ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ h2 hσ
          rw [Real.norm_eq_abs, abs_mul, abs_abs]
          exact mul_le_mul (inner_bd (v - w) hσ) h2 (abs_nonneg _) (norm_nonneg _)
        have h3 : ‖∫ σ : Vel, |inner ℝ (v - w) σ| * T w σ ∂(sphereSurfaceMeasure 3)‖
            ≤ ‖v - w‖ * (D * Real.exp (-q * ‖w‖ ^ 2)) * SK :=
          norm_integral_le_of_norm_le_const hin
        have h4 : ‖v - w‖ * (D * Real.exp (-q * ‖w‖ ^ 2) * SK)
            ≤ velBracket v * (1 + ‖w‖) * (D * Real.exp (-q * ‖w‖ ^ 2) * SK) :=
          mul_le_mul_of_nonneg_right (norm_sub_le_br v w)
            (mul_nonneg (mul_nonneg hD hE) SK_nonneg)
        linarith
      have h5 := norm_integral_le_of_norm_le hi h1
      rw [integral_const_mul, Real.norm_eq_abs] at h5
      linarith

private lemma W_pos (q : ℝ) (v : Vel) : 0 < weightQ0 q v := by
  first
    | exact Real.exp_pos _

private lemma W_inv (q : ℝ) (v : Vel) : (weightQ0 q v)⁻¹ = Real.exp (-q * ‖v‖ ^ 2) := by
  first
    | rw [weightQ0, ← Real.exp_neg]
      congr 1
      ring

private lemma W_mul (q : ℝ) (v w : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    weightQ0 q (elasticPostVel v w σ) * weightQ0 q (elasticPostVelStar v w σ)
      = weightQ0 q v * weightQ0 q w := by
  first
    | unfold weightQ0
      rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
        norm_sq_elasticPostVel_add_norm_sq v w hσ]

private lemma prod_bd {a b W1 W2 Wv Ww M1 M2 : ℝ} (h1 : 0 < W1) (h2 : 0 < W2) (hv : 0 < Wv)
    (hw : 0 < Ww) (hM1 : 0 ≤ M1) (ha : W1 * |a| ≤ M1) (hb : W2 * |b| ≤ M2)
    (e : W1 * W2 = Wv * Ww) : |a * b| ≤ M1 * M2 * Wv⁻¹ * Ww⁻¹ := by
  first
    | have h := mul_le_mul ha hb (mul_nonneg h2.le (abs_nonneg b)) hM1
      have h' : |a * b| * (Wv * Ww) ≤ M1 * M2 := by
        rw [abs_mul, ← e]
        linarith
      have h3 : M1 * M2 * Wv⁻¹ * Ww⁻¹ = M1 * M2 / (Wv * Ww) := by
        rw [div_eq_mul_inv, mul_inv]
        ring
      rw [h3, le_div_iff₀ (mul_pos hv hw)]
      exact h'

private lemma abs_two {x y c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) : |x + y| ≤ 2 * c := by
  first
    | have a := abs_le.mp hx
      have b := abs_le.mp hy
      exact abs_le.mpr ⟨by linarith [a.1, b.1], by linarith [a.2, b.2]⟩

private lemma abs_four {x y z t c : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) (hz : |z| ≤ c)
    (ht : |t| ≤ c) : |x + y - z - t| ≤ 4 * c := by
  first
    | have a := abs_le.mp hx
      have b := abs_le.mp hy
      have a' := abs_le.mp hz
      have b' := abs_le.mp ht
      exact abs_le.mpr ⟨by linarith [a.1, b.1, a'.2, b'.2], by linarith [a.2, b.2, a'.1, b'.1]⟩

private lemma Q_assemble {W M n X E N : ℝ} (hW : 0 < W) (hn : 0 ≤ n) (hM : 0 ≤ M)
    (hX : |X| ≤ SK * ((n * M * W⁻¹) * E)) (hE : SK * E ≤ N) :
    W * |(1 / 4 : ℝ) * X| ≤ n / 4 * N * M := by
  first
    | have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
      rw [abs_mul, abs_of_nonneg h14]
      have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hX h14) hW.le
      have hw : W * W⁻¹ = 1 := mul_inv_cancel₀ hW.ne'
      have h2 : W * (1 / 4 * (SK * ((n * M * W⁻¹) * E))) = n / 4 * M * (SK * E) := by
        linear_combination (1 / 4 * SK * n * M * E) * hw
      have h3 := mul_le_mul_of_nonneg_left hE (by positivity : 0 ≤ n / 4 * M)
      rw [h2] at h1
      linarith

private lemma Q_part1 {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0)
    {q : ℝ} (hq : 0 < q) :
    ∃ CQ > 0,
      (∀ (g1 g2 : Vel → ℝ) (M1 M2 : ℝ),
        0 ≤ M1 → 0 ≤ M2 →
        Measurable g1 → Measurable g2 →
        (∀ᵐ v : Vel, weightQ0 q v * |g1 v| ≤ M1) →
        (∀ᵐ v : Vel, weightQ0 q v * |g2 v| ≤ M2) →
        ∀ᵐ v : Vel,
          weightQ0 q v * |boltzmannQPlus g1 g2 v| ≤
            (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1 * M2 ∧
          weightQ0 q v * |boltzmannQMinus g1 g2 v| ≤
            (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1 * M2 ∧
          weightQ0 q v * |boltzmannQ g1 g2 v| ≤
            CQ * collFreq (localMaxwellian Ubar) v * M1 * M2) ∧
      (∀ (g1 : Vel → ℝ) (M1 : ℝ),
        0 ≤ M1 → Measurable g1 →
        (∀ᵐ v : Vel, weightQ0 q v * |g1 v| ≤ M1) →
        ∀ v : Vel,
          |collFreq g1 v| ≤ (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1) := by
  first
    | obtain ⟨J, hJd⟩ : ∃ J : ℝ, J = ∫ w : Vel, (1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2) := ⟨_, rfl⟩
      have hJ : 0 ≤ J := by
        rw [hJd]
        exact integral_nonneg fun w =>
          mul_nonneg (by linarith [norm_nonneg w]) (Real.exp_pos _).le
      have hn0 := nuLowerConst_pos hU
      have hc0 : 0 ≤ SK * J * (nuLowerConst Ubar)⁻¹ :=
        mul_nonneg (mul_nonneg SK_nonneg hJ) (inv_nonneg.mpr hn0.le)
      let CQ := max (SK * J * (nuLowerConst Ubar)⁻¹ + 1)
        (2 * Real.pi * J * (nuLowerConst Ubar)⁻¹ + 1)
      have hCQ_pos : 0 < CQ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hCQ_ge1 : SK * J * (nuLowerConst Ubar)⁻¹ + 1 ≤ CQ := le_max_left _ _
      have hCQ_ge2 : 2 * Real.pi * J * (nuLowerConst Ubar)⁻¹ + 1 ≤ CQ := le_max_right _ _
      refine ⟨CQ, hCQ_pos, ?_, ?_⟩
      · intro g1 g2 M1 M2 hM1 hM2 _ _ hg1 hg2
        filter_upwards [hg1, hg2, ae_post hg1, ae_post hg2] with v h1 h2 p1 p2
        have hW := W_pos q v
        have hM : 0 ≤ M1 * M2 := mul_nonneg hM1 hM2
        have hWi : 0 ≤ (weightQ0 q v)⁻¹ := (inv_pos.mpr hW).le
        have hlow := (lem_nu_bounds hU h0 v).1
        have hB := inv_bd hn0 hlow
        have hB1 := one_le_br v
        have hν0 : 0 ≤ collFreq (localMaxwellian Ubar) v :=
          le_trans (mul_nonneg hn0.le (by linarith)) hlow
        have hE : SK * (velBracket v * J)
            ≤ CQ * collFreq (localMaxwellian Ubar) v := by
          have a := mul_le_mul_of_nonneg_left hB (mul_nonneg SK_nonneg hJ)
          have b := mul_le_mul_of_nonneg_right hCQ_ge1 hν0
          linarith
        have G : ∀ᵐ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
            |g1 (elasticPostVel v w σ) * g2 (elasticPostVelStar v w σ)|
                ≤ M1 * M2 * (weightQ0 q v)⁻¹ * Real.exp (-q * ‖w‖ ^ 2) ∧
            |g2 (elasticPostVel v w σ) * g1 (elasticPostVelStar v w σ)|
                ≤ M1 * M2 * (weightQ0 q v)⁻¹ * Real.exp (-q * ‖w‖ ^ 2) := by
          filter_upwards [p1, p2] with w a1 a2
          filter_upwards [a1, a2, ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ b1 b2 hσ
          have t1 := prod_bd (W_pos q _) (W_pos q _) hW (W_pos q w) hM1 b1.1 b2.2 (W_mul q v w hσ)
          have t2 := prod_bd (W_pos q _) (W_pos q _) hW (W_pos q w) hM2 b2.1 b1.2 (W_mul q v w hσ)
          rw [W_inv q w] at t1 t2
          rw [mul_comm M2 M1] at t2
          exact ⟨t1, t2⟩
        have L : ∀ᵐ w : Vel,
            |g1 v * g2 w| ≤ M1 * M2 * (weightQ0 q v)⁻¹ * Real.exp (-q * ‖w‖ ^ 2) ∧
            |g2 v * g1 w| ≤ M1 * M2 * (weightQ0 q v)⁻¹ * Real.exp (-q * ‖w‖ ^ 2) := by
          filter_upwards [hg1, hg2] with w b1 b2
          have t1 := prod_bd hW (W_pos q w) hW (W_pos q w) hM1 h1 b2 rfl
          have t2 := prod_bd hW (W_pos q w) hW (W_pos q w) hM2 h2 b1 rfl
          rw [W_inv q w] at t1 t2
          rw [mul_comm M2 M1] at t2
          exact ⟨t1, t2⟩
        have hD2 : 0 ≤ 2 * (M1 * M2) * (weightQ0 q v)⁻¹ :=
          mul_nonneg (mul_nonneg zero_le_two hM) hWi
        have hD4 : (0 : ℝ) ≤ 4 * (M1 * M2) * (weightQ0 q v)⁻¹ :=
          mul_nonneg (mul_nonneg (by norm_num) hM) hWi
        refine ⟨?_, ?_, ?_⟩
        · have t := Q_aux hq v (T := fun w σ =>
            g1 (elasticPostVel v w σ) * g2 (elasticPostVelStar v w σ) +
            g2 (elasticPostVel v w σ) * g1 (elasticPostVelStar v w σ)) hD2 (by
              filter_upwards [G] with w hw
              filter_upwards [hw] with σ hs
              have a := abs_two hs.1 hs.2
              linarith)
          rw [← hJd] at t
          have t' := Q_assemble hW zero_le_two hM t hE
          have t'' : weightQ0 q v * |boltzmannQPlus g1 g2 v|
              ≤ 2 / 4 * (CQ * collFreq (localMaxwellian Ubar) v) * (M1 * M2) := t'
          linarith
        · have t := Q_aux hq v (T := fun w _ => g1 v * g2 w + g2 v * g1 w) hD2 (by
              filter_upwards [L] with w hw
              refine Filter.Eventually.of_forall fun σ => ?_
              have a := abs_two hw.1 hw.2
              linarith)
          rw [← hJd] at t
          have t' := Q_assemble hW zero_le_two hM t hE
          have t'' : weightQ0 q v * |boltzmannQMinus g1 g2 v|
              ≤ 2 / 4 * (CQ * collFreq (localMaxwellian Ubar) v) * (M1 * M2) := t'
          linarith
        · have t := Q_aux hq v (T := fun w σ =>
            g1 (elasticPostVel v w σ) * g2 (elasticPostVelStar v w σ) +
            g2 (elasticPostVel v w σ) * g1 (elasticPostVelStar v w σ) -
            g1 v * g2 w - g2 v * g1 w) hD4 (by
              filter_upwards [G, L] with w hw hl
              filter_upwards [hw] with σ hs
              have a := abs_four hs.1 hs.2 hl.1 hl.2
              linarith)
          rw [← hJd] at t
          have t' := Q_assemble hW (by norm_num : (0 : ℝ) ≤ 4) hM t hE
          have t'' : weightQ0 q v * |boltzmannQ g1 g2 v|
              ≤ 4 / 4 * (CQ * collFreq (localMaxwellian Ubar) v) * (M1 * M2) := t'
          linarith
      · intro g1 M1 hM1 _ hg1 v
        have hlow := (lem_nu_bounds hU h0 v).1
        have hB := inv_bd hn0 hlow
        have hB1 := one_le_br v
        have hν0 : 0 ≤ collFreq (localMaxwellian Ubar) v :=
          le_trans (mul_nonneg hn0.le (by linarith)) hlow
        have hi : Integrable (fun w : Vel =>
            (velBracket v * M1) * ((1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2))) :=
          (jap_integrable hq).const_mul _
        have hdom : ∀ᵐ w : Vel, ‖‖v - w‖ * g1 w‖ ≤
            (velBracket v * M1) * ((1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2)) := by
          filter_upwards [hg1] with w hw
          have hWw := W_pos q w
          have hgw : |g1 w| ≤ M1 * Real.exp (-q * ‖w‖ ^ 2) := by
            rw [← W_inv q w]
            exact (le_mul_inv_iff₀ hWw).mpr (by linarith)
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
          calc ‖v - w‖ * |g1 w|
              ≤ (velBracket v * (1 + ‖w‖)) * (M1 * Real.exp (-q * ‖w‖ ^ 2)) :=
                mul_le_mul (norm_sub_le_br v w) hgw (abs_nonneg _)
                  (mul_nonneg (by linarith) (by linarith [norm_nonneg w]))
            _ = (velBracket v * M1) * ((1 + ‖w‖) * Real.exp (-q * ‖w‖ ^ 2)) := by ring
        have hint : |∫ w : Vel, ‖v - w‖ * g1 w| ≤ velBracket v * M1 * J := by
          have h1 := norm_integral_le_of_norm_le hi hdom
          rw [Real.norm_eq_abs, integral_const_mul, ← hJd] at h1
          exact h1
        unfold collFreq
        rw [abs_mul, abs_of_pos Real.pi_pos]
        have hstep1 : Real.pi * |∫ w : Vel, ‖v - w‖ * g1 w| ≤
            Real.pi * J * velBracket v * M1 := by
          have := mul_le_mul_of_nonneg_left hint Real.pi_pos.le
          linarith
        have hstep2 : Real.pi * J * velBracket v * M1 ≤
            (Real.pi * J * (nuLowerConst Ubar)⁻¹) * collFreq (localMaxwellian Ubar) v * M1 := by
          have h1 := mul_le_mul_of_nonneg_left hB (mul_nonneg Real.pi_pos.le hJ)
          have h2 := mul_le_mul_of_nonneg_right h1 hM1
          linarith
        have hstep3 : Real.pi * J * (nuLowerConst Ubar)⁻¹ ≤ (1 / 2 : ℝ) * CQ := by linarith
        exact hstep1.trans (hstep2.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hstep3 hν0) hM1))

/-! ### Part 2 of Lemma 2.4: the bilinear bound -/

private lemma cs_lintegral {α : Type*} [MeasurableSpace α] (m : Measure α) {F G : α → ℝ}
    (hF : Measurable F) (hG : Measurable G) :
    (∫⁻ x, ENNReal.ofReal (|F x| * |G x|) ∂m) ^ 2
      ≤ (∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂m) * (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂m) := by
  first
    | have hpq : Real.HolderConjugate 2 2 := by
        first
          | exact Real.HolderConjugate.two_two
          | exact Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
          | constructor <;> norm_num
      have hF' : AEMeasurable (fun x => ENNReal.ofReal |F x|) m :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hF)).aemeasurable
      have hG' : AEMeasurable (fun x => ENNReal.ofReal |G x|) m :=
        (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hG)).aemeasurable
      have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m hpq hF' hG'
      have he : ∀ r : ℝ, ENNReal.ofReal |r| ^ (2 : ℝ) = ENNReal.ofReal (r ^ 2) := fun r => by
        rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg r) zero_le_two, Real.rpow_two, sq_abs]
      have hm : ∀ x, ENNReal.ofReal (|F x| * |G x|)
          = ENNReal.ofReal |F x| * ENNReal.ofReal |G x| :=
        fun x => ENNReal.ofReal_mul (abs_nonneg _)
      simp only [he, Pi.mul_apply] at h
      simp only [hm]
      have hhalf : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a => by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num
      calc (∫⁻ x, ENNReal.ofReal |F x| * ENNReal.ofReal |G x| ∂m) ^ 2
          ≤ ((∫⁻ x, ENNReal.ofReal (F x ^ 2) ∂m) ^ (1 / 2 : ℝ)
              * (∫⁻ x, ENNReal.ofReal (G x ^ 2) ∂m) ^ (1 / 2 : ℝ)) ^ 2 := by
            exact pow_le_pow_left' h 2
        _ = _ := by rw [mul_pow, hhalf, hhalf]

private lemma inner_meas (v : Vel) :
    Measurable (fun p : Vel × Vel => |inner ℝ (v - p.1) p.2|) := by
  first
    | have h : Continuous (fun p : Vel × Vel => |(inner ℝ (v - p.1) p.2 : ℝ)|) := by fun_prop
      exact h.measurable

private lemma mass_bd {μ : Vel → ℝ} (hμ : ∀ w, 0 < μ w) (hμm : Measurable μ) (v : Vel) {N : ℝ}
    (hint : Integrable (fun w : Vel => ‖v - w‖ * μ w))
    (hNb : (∫ w : Vel, ‖v - w‖ * μ w) ≤ N) :
    (∫⁻ p : Vel × Vel, ENNReal.ofReal (|inner ℝ (v - p.1) p.2| * μ p.1)
      ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3))) ≤ ENNReal.ofReal (SK * N) := by
  first
    | have hm : Measurable (fun p : Vel × Vel =>
          ENNReal.ofReal (|inner ℝ (v - p.1) p.2| * μ p.1)) :=
        ENNReal.measurable_ofReal.comp ((inner_meas v).mul (hμm.comp measurable_fst))
      rw [lintegral_prod _ hm.aemeasurable]
      have h1 : ∀ w : Vel, (∫⁻ σ : Vel, ENNReal.ofReal (|inner ℝ (v - w) σ| * μ w)
          ∂(sphereSurfaceMeasure 3)) ≤ ENNReal.ofReal (‖v - w‖ * μ w) * ENNReal.ofReal SK := by
        intro w
        calc (∫⁻ σ : Vel, ENNReal.ofReal (|inner ℝ (v - w) σ| * μ w) ∂(sphereSurfaceMeasure 3))
            ≤ ∫⁻ _σ : Vel, ENNReal.ofReal (‖v - w‖ * μ w) ∂(sphereSurfaceMeasure 3) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
              exact ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right (inner_bd (v - w) hσ) (hμ w).le)
          _ = _ := by rw [lintegral_const, SK_ofReal]
      have hnn : ∀ᵐ w : Vel, 0 ≤ ‖v - w‖ * μ w :=
        Filter.Eventually.of_forall fun w => mul_nonneg (norm_nonneg _) (hμ w).le
      calc _ ≤ ∫⁻ w : Vel, ENNReal.ofReal (‖v - w‖ * μ w) * ENNReal.ofReal SK := lintegral_mono h1
        _ = ENNReal.ofReal (∫ w : Vel, ‖v - w‖ * μ w) * ENNReal.ofReal SK := by
            rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
              ofReal_integral_eq_lintegral_ofReal hint hnn]
        _ ≤ ENNReal.ofReal N * ENNReal.ofReal SK :=
            mul_le_mul' (ENNReal.ofReal_le_ofReal hNb) le_rfl
        _ = ENNReal.ofReal (SK * N) := by rw [mul_comm, ← ENNReal.ofReal_mul SK_nonneg]

private lemma cs_point {μ : Vel → ℝ} (hμ : ∀ w, 0 < μ w) (hμm : Measurable μ) (v : Vel) {N : ℝ}
    (hint : Integrable (fun w : Vel => ‖v - w‖ * μ w))
    (hNb : (∫ w : Vel, ‖v - w‖ * μ w) ≤ N)
    {A : Vel → Vel → ℝ} (hA : Measurable (fun p : Vel × Vel => A p.1 p.2)) :
    ENNReal.ofReal
      ((∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * A w σ ∂(sphereSurfaceMeasure 3))) ^ 2)
      ≤ ENNReal.ofReal (SK * N) *
        (∫⁻ p : Vel × Vel, ENNReal.ofReal (|inner ℝ (v - p.1) p.2| * (A p.1 p.2) ^ 2 / μ p.1)
          ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3))) := by
  first
    | have hk := inner_meas v
      have hμ1 : Measurable (fun p : Vel × Vel => μ p.1) := hμm.comp measurable_fst
      have hF : Measurable (fun p : Vel × Vel => Real.sqrt (|inner ℝ (v - p.1) p.2| * μ p.1)) :=
        Real.continuous_sqrt.measurable.comp (hk.mul hμ1)
      have hG : Measurable (fun p : Vel × Vel =>
          Real.sqrt (|inner ℝ (v - p.1) p.2| * (A p.1 p.2) ^ 2 / μ p.1)) :=
        Real.continuous_sqrt.measurable.comp ((hk.mul (hA.pow_const 2)).div hμ1)
      have hcs := cs_lintegral ((volume : Measure Vel).prod (sphereSurfaceMeasure 3)) hF hG
      have hsF : ∀ p : Vel × Vel, Real.sqrt (|inner ℝ (v - p.1) p.2| * μ p.1) ^ 2
          = |inner ℝ (v - p.1) p.2| * μ p.1 :=
        fun p => Real.sq_sqrt (mul_nonneg (abs_nonneg _) (hμ _).le)
      have hsG : ∀ p : Vel × Vel,
          Real.sqrt (|inner ℝ (v - p.1) p.2| * (A p.1 p.2) ^ 2 / μ p.1) ^ 2
          = |inner ℝ (v - p.1) p.2| * (A p.1 p.2) ^ 2 / μ p.1 :=
        fun p => Real.sq_sqrt
          (div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hμ _).le)
      have hFG : ∀ p : Vel × Vel, |Real.sqrt (|inner ℝ (v - p.1) p.2| * μ p.1)| *
          |Real.sqrt (|inner ℝ (v - p.1) p.2| * (A p.1 p.2) ^ 2 / μ p.1)|
          = |(|inner ℝ (v - p.1) p.2| * A p.1 p.2)| := by
        intro p
        have hm : μ p.1 * (μ p.1)⁻¹ = 1 := mul_inv_cancel₀ (hμ p.1).ne'
        rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
          ← Real.sqrt_mul (mul_nonneg (abs_nonneg _) (hμ _).le),
          ← Real.sqrt_sq_eq_abs (|inner ℝ (v - p.1) p.2| * A p.1 p.2)]
        refine congrArg Real.sqrt ?_
        rw [div_eq_mul_inv]
        linear_combination (|inner ℝ (v - p.1) p.2| ^ 2 * (A p.1 p.2) ^ 2) * hm
      simp only [hsF, hsG, hFG] at hcs
      have hmA : Measurable (fun p : Vel × Vel =>
          ENNReal.ofReal |(|inner ℝ (v - p.1) p.2| * A p.1 p.2)|) :=
        ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hk.mul hA))
      have hstep : ENNReal.ofReal
          |∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * A w σ ∂(sphereSurfaceMeasure 3))|
          ≤ ∫⁻ p : Vel × Vel, ENNReal.ofReal |(|inner ℝ (v - p.1) p.2| * A p.1 p.2)|
            ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)) := by
        have e1 : (∫⁻ p : Vel × Vel, ENNReal.ofReal |(|inner ℝ (v - p.1) p.2| * A p.1 p.2)|
            ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)))
            = ∫⁻ w : Vel, (∫⁻ σ : Vel, ENNReal.ofReal |(|inner ℝ (v - w) σ| * A w σ)|
              ∂(sphereSurfaceMeasure 3)) := lintegral_prod _ hmA.aemeasurable
        have e2 : ∀ w : Vel,
            ‖∫ σ : Vel, |inner ℝ (v - w) σ| * A w σ ∂(sphereSurfaceMeasure 3)‖ₑ
            ≤ ∫⁻ σ : Vel, ENNReal.ofReal |(|inner ℝ (v - w) σ| * A w σ)|
              ∂(sphereSurfaceMeasure 3) := fun w =>
          (enorm_integral_le_lintegral_enorm _).trans
            (le_of_eq (lintegral_congr fun σ => Real.enorm_eq_ofReal_abs _))
        rw [e1, ← Real.enorm_eq_ofReal_abs]
        exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => e2 w)
      have hsq : ∀ X : ℝ, ENNReal.ofReal (X ^ 2) = ENNReal.ofReal |X| ^ 2 := fun X => by
        rw [← sq_abs X, ENNReal.ofReal_pow (abs_nonneg X)]
      rw [hsq]
      exact ((pow_le_pow_left' hstep 2).trans hcs).trans
        (mul_le_mul' (mass_bd hμ hμm v hint hNb) le_rfl)
private lemma integral_le_of_lint {F : Vel → ℝ} (hF : ∀ v, 0 ≤ F v) {R : ℝ} (hR : 0 ≤ R)
    (h : (∫⁻ v : Vel, ENNReal.ofReal (F v)) ≤ ENNReal.ofReal R) : (∫ v : Vel, F v) ≤ R := by
  first
    | by_cases hi : Integrable F
      · rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hF)] at h
        exact (ENNReal.ofReal_le_ofReal_iff hR).mp h
      · rw [integral_undef hi]
        exact hR

private lemma reorder {H : Vel → Vel → Vel → ℝ≥0∞}
    (hH : Measurable (fun q : (Vel × Vel) × Vel => H q.1.1 q.1.2 q.2)) :
    (∫⁻ v : Vel, (∫⁻ p : Vel × Vel, H v p.1 p.2
        ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3))))
      = ∫⁻ σ : Vel, (∫⁻ p : Vel × Vel, H p.1 p.2 σ ∂((volume : Measure Vel).prod volume))
        ∂(sphereSurfaceMeasure 3) := by
  first
    | have h1 : ∀ v : Vel, (∫⁻ p : Vel × Vel, H v p.1 p.2
          ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)))
          = ∫⁻ w : Vel, (∫⁻ σ : Vel, H v w σ ∂(sphereSurfaceMeasure 3)) := by
        intro v
        have hm : Measurable (fun p : Vel × Vel => H v p.1 p.2) :=
          hH.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        exact lintegral_prod _ hm.aemeasurable
      have h2 : Measurable (fun p : Vel × Vel =>
          ∫⁻ σ : Vel, H p.1 p.2 σ ∂(sphereSurfaceMeasure 3)) := hH.lintegral_prod_right'
      have h3 : (∫⁻ p : Vel × Vel, (∫⁻ σ : Vel, H p.1 p.2 σ ∂(sphereSurfaceMeasure 3))
          ∂((volume : Measure Vel).prod volume))
          = ∫⁻ v : Vel, (∫⁻ w : Vel, (∫⁻ σ : Vel, H v w σ ∂(sphereSurfaceMeasure 3))) :=
        lintegral_prod _ h2.aemeasurable
      rw [lintegral_congr h1, ← h3]
      exact lintegral_lintegral_swap (f := fun (p : Vel × Vel) (σ : Vel) => H p.1 p.2 σ)
        hH.aemeasurable

private lemma vprime_bound {μ : Vel → ℝ} (hμ : ∀ w, 0 < μ w) (hμm : Measurable μ)
    (hker : ∀ v : Vel, Integrable (fun w : Vel => ‖v - w‖ * μ w))
    (hν : ∀ v : Vel, 0 < collFreq μ v)
    {A : Vel → Vel → Vel → ℝ}
    (hA : Measurable (fun q : (Vel × Vel) × Vel => A q.1.1 q.1.2 q.2)) {R : ℝ} (hR : 0 ≤ R)
    (hs : ∀ σ : Vel, ‖σ‖ = 1 →
      (∫⁻ p : Vel × Vel, ENNReal.ofReal
        (|inner ℝ (p.1 - p.2) σ| * (A p.1 p.2 σ) ^ 2 / (μ p.1 * μ p.2))
        ∂((volume : Measure Vel).prod volume)) ≤ ENNReal.ofReal R) :
    normVPrime μ (fun v : Vel => (1 / 4 : ℝ) *
      ∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * A v w σ ∂(sphereSurfaceMeasure 3)))
      ≤ Real.sqrt (SK / (16 * Real.pi) * (R * SK)) := by
  first
    | have hpi := Real.pi_pos
      have hc1 : 0 ≤ SK / (16 * Real.pi) := div_nonneg SK_nonneg (by positivity)
      have hpt : ∀ v : Vel, ENNReal.ofReal (((1 / 4 : ℝ) *
          ∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * A v w σ ∂(sphereSurfaceMeasure 3))) ^ 2
            / (collFreq μ v * μ v))
          ≤ ENNReal.ofReal (SK / (16 * Real.pi)) *
            ∫⁻ p : Vel × Vel, ENNReal.ofReal
              (|inner ℝ (v - p.1) p.2| * (A v p.1 p.2) ^ 2 / (μ v * μ p.1))
              ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)) := by
        intro v
        have hv := hν v
        have hm := hμ v
        have hAv : Measurable (fun p : Vel × Vel => A v p.1 p.2) :=
          hA.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
        have hN : (∫ w : Vel, ‖v - w‖ * μ w) ≤ collFreq μ v / Real.pi := by
          rw [le_div_iff₀ hpi]
          exact le_of_eq (mul_comm _ _)
        have hcs := cs_point hμ hμm v (hker v) hN hAv
        have hM : (∫⁻ p : Vel × Vel, ENNReal.ofReal
              (|inner ℝ (v - p.1) p.2| * (A v p.1 p.2) ^ 2 / (μ v * μ p.1))
              ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)))
            = ENNReal.ofReal (μ v)⁻¹ * ∫⁻ p : Vel × Vel, ENNReal.ofReal
              (|inner ℝ (v - p.1) p.2| * (A v p.1 p.2) ^ 2 / μ p.1)
              ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3)) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun p => ?_
          rw [← ENNReal.ofReal_mul (inv_pos.mpr hm).le]
          congr 1
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
          ring
        have hq : 0 ≤ 1 / (16 * (collFreq μ v * μ v)) := by positivity
        rw [hM]
        generalize (∫⁻ p : Vel × Vel, ENNReal.ofReal
              (|inner ℝ (v - p.1) p.2| * (A v p.1 p.2) ^ 2 / μ p.1)
              ∂((volume : Measure Vel).prod (sphereSurfaceMeasure 3))) = L at hcs ⊢
        generalize (∫ w : Vel, (∫ σ : Vel, |inner ℝ (v - w) σ| * A v w σ
              ∂(sphereSurfaceMeasure 3))) = X at hcs ⊢
        have hE1 : ((1 / 4 : ℝ) * X) ^ 2 / (collFreq μ v * μ v)
            = 1 / (16 * (collFreq μ v * μ v)) * X ^ 2 := by
          field_simp
          try ring
        have hE2 : 1 / (16 * (collFreq μ v * μ v)) * (SK * (collFreq μ v / Real.pi))
            = SK / (16 * Real.pi) * (μ v)⁻¹ := by
          field_simp
          try ring
        rw [hE1, ENNReal.ofReal_mul hq]
        refine (mul_le_mul' le_rfl hcs).trans (le_of_eq ?_)
        calc ENNReal.ofReal (1 / (16 * (collFreq μ v * μ v))) *
              (ENNReal.ofReal (SK * (collFreq μ v / Real.pi)) * L)
            = ENNReal.ofReal (1 / (16 * (collFreq μ v * μ v))) *
              ENNReal.ofReal (SK * (collFreq μ v / Real.pi)) * L := (mul_assoc _ _ _).symm
          _ = ENNReal.ofReal (SK / (16 * Real.pi) * (μ v)⁻¹) * L := by
              rw [← ENNReal.ofReal_mul hq, hE2]
          _ = ENNReal.ofReal (SK / (16 * Real.pi)) * ENNReal.ofReal (μ v)⁻¹ * L := by
              rw [ENNReal.ofReal_mul hc1]
          _ = ENNReal.ofReal (SK / (16 * Real.pi)) * (ENNReal.ofReal (μ v)⁻¹ * L) :=
              mul_assoc _ _ _
      have hHm : Measurable (fun q : (Vel × Vel) × Vel => ENNReal.ofReal
          (|inner ℝ (q.1.1 - q.1.2) q.2| * (A q.1.1 q.1.2 q.2) ^ 2 / (μ q.1.1 * μ q.1.2))) := by
        have hc : Continuous (fun q : (Vel × Vel) × Vel =>
          |(inner ℝ (q.1.1 - q.1.2) q.2 : ℝ)|) := by fun_prop
        have hd : Measurable (fun q : (Vel × Vel) × Vel => μ q.1.1 * μ q.1.2) :=
          (hμm.comp (measurable_fst.comp measurable_fst)).mul
            (hμm.comp (measurable_snd.comp measurable_fst))
        exact ENNReal.measurable_ofReal.comp ((hc.measurable.mul (hA.pow_const 2)).div hd)
      have hre := reorder (H := fun v w σ => ENNReal.ofReal
          (|inner ℝ (v - w) σ| * (A v w σ) ^ 2 / (μ v * μ w))) hHm
      have hsph : (∫⁻ σ : Vel, (∫⁻ p : Vel × Vel, ENNReal.ofReal
          (|inner ℝ (p.1 - p.2) σ| * (A p.1 p.2 σ) ^ 2 / (μ p.1 * μ p.2))
          ∂((volume : Measure Vel).prod volume)) ∂(sphereSurfaceMeasure 3))
          ≤ ENNReal.ofReal R * ENNReal.ofReal SK := by
        calc _ ≤ ∫⁻ _σ : Vel, ENNReal.ofReal R ∂(sphereSurfaceMeasure 3) := by
              refine lintegral_mono_ae ?_
              filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
              exact hs σ hσ
          _ = _ := by rw [lintegral_const, SK_ofReal]
      unfold normVPrime
      refine Real.sqrt_le_sqrt (integral_le_of_lint (fun v => ?_)
        (mul_nonneg hc1 (mul_nonneg hR SK_nonneg)) ?_)
      · exact div_nonneg (sq_nonneg _) (mul_pos (hν v) (hμ v)).le
      · refine (lintegral_mono fun v => hpt v).trans ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul hc1,
          ENNReal.ofReal_mul hR]
        exact mul_le_mul' le_rfl (hre.le.trans hsph)

private lemma loss_sigma {μ ν f g : Vel → ℝ} {n0 : ℝ} (hμ : ∀ w, 0 < μ w)
    (hν : ∀ w : Vel, ‖w‖ ≤ n0⁻¹ * ν w)
    (haV : Integrable (fun v : Vel => ν v * f v ^ 2 / μ v))
    (hbV : Integrable (fun v : Vel => ν v * g v ^ 2 / μ v))
    (haH : Integrable (fun v : Vel => f v ^ 2 / μ v))
    (hbH : Integrable (fun v : Vel => g v ^ 2 / μ v))
    {σ : Vel} (hσ : ‖σ‖ = 1) :
    (∫⁻ p : Vel × Vel, ENNReal.ofReal
      (|inner ℝ (p.1 - p.2) σ| * (f p.1 * g p.2 + g p.1 * f p.2) ^ 2 / (μ p.1 * μ p.2))
      ∂((volume : Measure Vel).prod volume))
      ≤ ENNReal.ofReal (4 * n0⁻¹ *
        ((∫ v : Vel, ν v * f v ^ 2 / μ v) * (∫ v : Vel, g v ^ 2 / μ v) +
         (∫ v : Vel, f v ^ 2 / μ v) * (∫ v : Vel, ν v * g v ^ 2 / μ v))) := by
  first
    | have i1 : Integrable (fun p : Vel × Vel =>
          (ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := by
        first
          | exact haV.mul_prod hbH
          | exact haV.prod_mul hbH
      have i2 : Integrable (fun p : Vel × Vel =>
          (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := by
        first
          | exact hbV.mul_prod haH
          | exact hbV.prod_mul haH
      have i3 : Integrable (fun p : Vel × Vel =>
          (f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := by
        first
          | exact haH.mul_prod hbV
          | exact haH.prod_mul hbV
      have i4 : Integrable (fun p : Vel × Vel =>
          (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := by
        first
          | exact hbH.mul_prod haV
          | exact hbH.prod_mul haV
      have i12 : Integrable (fun p : Vel × Vel =>
          (ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2) +
          (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := i1.add i2
      have i34 : Integrable (fun p : Vel × Vel =>
          (f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2) +
          (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2))
          ((volume : Measure Vel).prod volume) := i3.add i4
      have iG : Integrable (fun p : Vel × Vel => (2 * n0⁻¹) *
          (((ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2) +
            (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2)) +
           ((f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2) +
            (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2))))
          ((volume : Measure Vel).prod volume) := (i12.add i34).const_mul (2 * n0⁻¹)
      have j1 : (∫ p : Vel × Vel, (ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2)
          ∂((volume : Measure Vel).prod volume))
          = (∫ v : Vel, ν v * f v ^ 2 / μ v) * (∫ v : Vel, g v ^ 2 / μ v) :=
        integral_prod_mul (fun v : Vel => ν v * f v ^ 2 / μ v) (fun v : Vel => g v ^ 2 / μ v)
      have j2 : (∫ p : Vel × Vel, (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2)
          ∂((volume : Measure Vel).prod volume))
          = (∫ v : Vel, ν v * g v ^ 2 / μ v) * (∫ v : Vel, f v ^ 2 / μ v) :=
        integral_prod_mul (fun v : Vel => ν v * g v ^ 2 / μ v) (fun v : Vel => f v ^ 2 / μ v)
      have j3 : (∫ p : Vel × Vel, (f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2)
          ∂((volume : Measure Vel).prod volume))
          = (∫ v : Vel, f v ^ 2 / μ v) * (∫ v : Vel, ν v * g v ^ 2 / μ v) :=
        integral_prod_mul (fun v : Vel => f v ^ 2 / μ v) (fun v : Vel => ν v * g v ^ 2 / μ v)
      have j4 : (∫ p : Vel × Vel, (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2)
          ∂((volume : Measure Vel).prod volume))
          = (∫ v : Vel, g v ^ 2 / μ v) * (∫ v : Vel, ν v * f v ^ 2 / μ v) :=
        integral_prod_mul (fun v : Vel => g v ^ 2 / μ v) (fun v : Vel => ν v * f v ^ 2 / μ v)
      have hpt : ∀ p : Vel × Vel,
          |inner ℝ (p.1 - p.2) σ| * (f p.1 * g p.2 + g p.1 * f p.2) ^ 2 / (μ p.1 * μ p.2)
          ≤ (2 * n0⁻¹) *
          (((ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2) +
            (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2)) +
           ((f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2) +
            (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2))) := by
        intro p
        have k1 : |inner ℝ (p.1 - p.2) σ| ≤ n0⁻¹ * ν p.1 + n0⁻¹ * ν p.2 :=
          (inner_bd (p.1 - p.2) hσ).trans
            ((norm_sub_le p.1 p.2).trans (add_le_add (hν p.1) (hν p.2)))
        have k2 : (f p.1 * g p.2 + g p.1 * f p.2) ^ 2
            ≤ 2 * (f p.1 * g p.2) ^ 2 + 2 * (g p.1 * f p.2) ^ 2 := by
          nlinarith [sq_nonneg (f p.1 * g p.2 - g p.1 * f p.2)]
        have k3 := mul_le_mul k1 k2 (sq_nonneg _) ((abs_nonneg _).trans k1)
        have k4 := mul_le_mul_of_nonneg_right k3
          (inv_nonneg.mpr (mul_pos (hμ p.1) (hμ p.2)).le)
        rw [div_eq_mul_inv]
        refine k4.trans (le_of_eq ?_)
        rw [mul_inv]
        ring
      have hnn : ∀ p : Vel × Vel, 0 ≤ (2 * n0⁻¹) *
          (((ν p.1 * f p.1 ^ 2 / μ p.1) * (g p.2 ^ 2 / μ p.2) +
            (ν p.1 * g p.1 ^ 2 / μ p.1) * (f p.2 ^ 2 / μ p.2)) +
           ((f p.1 ^ 2 / μ p.1) * (ν p.2 * g p.2 ^ 2 / μ p.2) +
            (g p.1 ^ 2 / μ p.1) * (ν p.2 * f p.2 ^ 2 / μ p.2))) := fun p =>
        le_trans (div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))
          (mul_pos (hμ p.1) (hμ p.2)).le) (hpt p)
      refine (lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hpt p)).trans ?_
      rw [← ofReal_integral_eq_lintegral_ofReal iG (Filter.Eventually.of_forall hnn),
        integral_const_mul, integral_add i12 i34, integral_add i1 i2, integral_add i3 i4,
        j1, j2, j3, j4]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring

private lemma gain_sigma {μ f g : Vel → ℝ} (hμm : Measurable μ) (hf : Measurable f)
    (hg : Measurable g) {σ : Vel} (hσ : ‖σ‖ = 1)
    (hbal : ∀ v w : Vel,
      μ (elasticPostVel v w σ) * μ (elasticPostVelStar v w σ) = μ v * μ w) :
    (∫⁻ p : Vel × Vel, ENNReal.ofReal
      (|inner ℝ (p.1 - p.2) σ| *
        (f (elasticPostVel p.1 p.2 σ) * g (elasticPostVelStar p.1 p.2 σ) +
         g (elasticPostVel p.1 p.2 σ) * f (elasticPostVelStar p.1 p.2 σ)) ^ 2 /
        (μ p.1 * μ p.2)) ∂((volume : Measure Vel).prod volume))
      = ∫⁻ p : Vel × Vel, ENNReal.ofReal
      (|inner ℝ (p.1 - p.2) σ| * (f p.1 * g p.2 + g p.1 * f p.2) ^ 2 / (μ p.1 * μ p.2))
      ∂((volume : Measure Vel).prod volume) := by
  first
    | have hc : Continuous (fun p : Vel × Vel => |(inner ℝ (p.1 - p.2) σ : ℝ)|) := by fun_prop
      have hn : Measurable (fun p : Vel × Vel => f p.1 * g p.2 + g p.1 * f p.2) :=
        ((hf.comp measurable_fst).mul (hg.comp measurable_snd)).add
          ((hg.comp measurable_fst).mul (hf.comp measurable_snd))
      have hd : Measurable (fun p : Vel × Vel => μ p.1 * μ p.2) :=
        (hμm.comp measurable_fst).mul (hμm.comp measurable_snd)
      have hB : Measurable (fun p : Vel × Vel => ENNReal.ofReal
          (|inner ℝ (p.1 - p.2) σ| * (f p.1 * g p.2 + g p.1 * f p.2) ^ 2 / (μ p.1 * μ p.2))) :=
        ENNReal.measurable_ofReal.comp ((hc.measurable.mul (hn.pow_const 2)).div hd)
      have h := (measurePreserving_elasticCollisionEquiv σ hσ).lintegral_comp hB
      refine Eq.trans (lintegral_congr fun p => ?_) h
      simp only [elasticCollisionEquiv_apply, inner_elasticPostVel_sub_eq_neg _ _ hσ, abs_neg, hbal]

private lemma sqrt_final {a b c d C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hC : 0 ≤ C) : Real.sqrt (C * (a * b + c * d))
      ≤ (Real.sqrt C + 1) * (Real.sqrt a * Real.sqrt b + Real.sqrt c * Real.sqrt d) := by
  first
    | have h1 : 0 ≤ Real.sqrt a * Real.sqrt b := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h2 : 0 ≤ Real.sqrt c * Real.sqrt d := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h3 : (Real.sqrt a * Real.sqrt b) ^ 2 = a * b := by
        rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
      have h4 : (Real.sqrt c * Real.sqrt d) ^ 2 = c * d := by
        rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt hd]
      have h5 : Real.sqrt (a * b + c * d)
          ≤ Real.sqrt a * Real.sqrt b + Real.sqrt c * Real.sqrt d := by
        refine Real.sqrt_le_iff.mpr ⟨add_nonneg h1 h2, ?_⟩
        nlinarith [mul_nonneg h1 h2]
      rw [Real.sqrt_mul hC]
      have h6 := mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg C)
      linarith

private lemma Q_part2 {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0) :
    ∃ CV > 0, ∀ (f g : Vel → ℝ),
        Measurable f → Measurable g →
        Integrable (fun v => collFreq (localMaxwellian Ubar) v * (f v) ^ 2 / localMaxwellian Ubar v) →
        Integrable (fun v => collFreq (localMaxwellian Ubar) v * (g v) ^ 2 / localMaxwellian Ubar v) →
        normVPrime (localMaxwellian Ubar) (boltzmannQPlus f g) ≤
          CV * (normV (localMaxwellian Ubar) f * normH (localMaxwellian Ubar) g +
                normH (localMaxwellian Ubar) f * normV (localMaxwellian Ubar) g) ∧
        normVPrime (localMaxwellian Ubar) (boltzmannQMinus f g) ≤
          CV * (normV (localMaxwellian Ubar) f * normH (localMaxwellian Ubar) g +
                normH (localMaxwellian Ubar) f * normV (localMaxwellian Ubar) g) := by
  first
    | have hn0 := nuLowerConst_pos hU
      have hpi := Real.pi_pos
      have hbal : ∀ σ : Vel, ‖σ‖ = 1 → ∀ v w : Vel,
          localMaxwellian Ubar (elasticPostVel v w σ) *
            localMaxwellian Ubar (elasticPostVelStar v w σ)
          = localMaxwellian Ubar v * localMaxwellian Ubar w :=
        fun σ hσ v w => localMaxwellian_mul_elasticPostVel Ubar v w hσ
      have hμ : ∀ w : Vel, 0 < localMaxwellian Ubar w := fun w => localMaxwellian_pos hU w
      have hμm : Measurable (localMaxwellian Ubar) := (maxw_facts hU h0).1.measurable
      have hker := fun v : Vel => kernel_integrable hU h0 v
      have hB : ∀ v : Vel, velBracket v
          ≤ (nuLowerConst Ubar)⁻¹ * collFreq (localMaxwellian Ubar) v :=
        fun v => inv_bd hn0 (lem_nu_bounds hU h0 v).1
      have hνp : ∀ v : Vel, 0 < collFreq (localMaxwellian Ubar) v := fun v =>
        lt_of_lt_of_le (mul_pos hn0 (lt_of_lt_of_le one_pos (one_le_br v)))
          (lem_nu_bounds hU h0 v).1
      have hνn : ∀ v : Vel, ‖v‖ ≤ (nuLowerConst Ubar)⁻¹ * collFreq (localMaxwellian Ubar) v :=
        fun v => (norm_le_br v).trans (hB v)
      have hHint : ∀ k : Vel → ℝ, Measurable k →
          Integrable (fun v => collFreq (localMaxwellian Ubar) v * (k v) ^ 2
            / localMaxwellian Ubar v) →
          Integrable (fun v => (k v) ^ 2 / localMaxwellian Ubar v) := by
        intro k hk hi
        refine (hi.const_mul (nuLowerConst Ubar)⁻¹).mono'
          ((hk.pow_const 2).div hμm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        have hnn : 0 ≤ (k v) ^ 2 / localMaxwellian Ubar v := div_nonneg (sq_nonneg _) (hμ v).le
        show ‖(k v) ^ 2 / localMaxwellian Ubar v‖ ≤ (nuLowerConst Ubar)⁻¹ *
          (collFreq (localMaxwellian Ubar) v * (k v) ^ 2 / localMaxwellian Ubar v)
        rw [Real.norm_of_nonneg hnn]
        have h1 := mul_le_mul_of_nonneg_right ((one_le_br v).trans (hB v)) hnn
        rw [one_mul] at h1
        refine h1.trans (le_of_eq ?_)
        ring
      have hC : 0 ≤ SK / (16 * Real.pi) * (4 * (nuLowerConst Ubar)⁻¹ * SK) :=
        mul_nonneg (div_nonneg SK_nonneg (by positivity))
          (mul_nonneg (by positivity) SK_nonneg)
      refine ⟨Real.sqrt (SK / (16 * Real.pi) * (4 * (nuLowerConst Ubar)⁻¹ * SK)) + 1,
        add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos, ?_⟩
      intro f g hf hg hfV hgV
      have hfH := hHint f hf hfV
      have hgH := hHint g hg hgV
      have a0 : 0 ≤ ∫ v : Vel, collFreq (localMaxwellian Ubar) v * (f v) ^ 2
          / localMaxwellian Ubar v := integral_nonneg fun v =>
        div_nonneg (mul_nonneg (hνp v).le (sq_nonneg _)) (hμ v).le
      have d0 : 0 ≤ ∫ v : Vel, collFreq (localMaxwellian Ubar) v * (g v) ^ 2
          / localMaxwellian Ubar v := integral_nonneg fun v =>
        div_nonneg (mul_nonneg (hνp v).le (sq_nonneg _)) (hμ v).le
      have c0 : 0 ≤ ∫ v : Vel, (f v) ^ 2 / localMaxwellian Ubar v :=
        integral_nonneg fun v => div_nonneg (sq_nonneg _) (hμ v).le
      have b0 : 0 ≤ ∫ v : Vel, (g v) ^ 2 / localMaxwellian Ubar v :=
        integral_nonneg fun v => div_nonneg (sq_nonneg _) (hμ v).le
      have hloss := fun (σ : Vel) (hσ : ‖σ‖ = 1) =>
        loss_sigma hμ hνn hfV hgV hfH hgH hσ
      have hR : 0 ≤ 4 * (nuLowerConst Ubar)⁻¹ *
          ((∫ v : Vel, collFreq (localMaxwellian Ubar) v * (f v) ^ 2 / localMaxwellian Ubar v) *
            (∫ v : Vel, (g v) ^ 2 / localMaxwellian Ubar v) +
           (∫ v : Vel, (f v) ^ 2 / localMaxwellian Ubar v) *
            (∫ v : Vel, collFreq (localMaxwellian Ubar) v * (g v) ^ 2
              / localMaxwellian Ubar v)) :=
        mul_nonneg (by positivity) (add_nonneg (mul_nonneg a0 b0) (mul_nonneg c0 d0))
      have hfin := sqrt_final a0 b0 c0 d0 hC
      have hring : ∀ x : ℝ, SK / (16 * Real.pi) * (4 * (nuLowerConst Ubar)⁻¹ * x * SK)
          = SK / (16 * Real.pi) * (4 * (nuLowerConst Ubar)⁻¹ * SK) * x := fun x => by ring
      have hApost : Measurable (fun q : (Vel × Vel) × Vel =>
          f (elasticPostVel q.1.1 q.1.2 q.2) * g (elasticPostVelStar q.1.1 q.1.2 q.2) +
          g (elasticPostVel q.1.1 q.1.2 q.2) * f (elasticPostVelStar q.1.1 q.1.2 q.2)) :=
        ((hf.comp measurable_post).mul (hg.comp measurable_postStar)).add
          ((hg.comp measurable_post).mul (hf.comp measurable_postStar))
      have hApre : Measurable (fun q : (Vel × Vel) × Vel =>
          f q.1.1 * g q.1.2 + g q.1.1 * f q.1.2) :=
        ((hf.comp (measurable_fst.comp measurable_fst)).mul
          (hg.comp (measurable_snd.comp measurable_fst))).add
          ((hg.comp (measurable_fst.comp measurable_fst)).mul
            (hf.comp (measurable_snd.comp measurable_fst)))
      constructor
      · have t := vprime_bound hμ hμm hker hνp
          (A := fun v w σ => f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ) +
            g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)) hApost hR
          (fun σ hσ => (gain_sigma hμm hf hg hσ (hbal σ hσ)).le.trans (hloss σ hσ))
        rw [hring] at t
        exact t.trans hfin
      · have t := vprime_bound hμ hμm hker hνp
          (A := fun v w _ => f v * g w + g v * f w) hApre hR hloss
        rw [hring] at t
        exact t.trans hfin

/-- **Lemma 2.4 (Quadratic Gaussian, bilinear $V'$, and frequency collision bounds).** -/
theorem lem_Q_bounds {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    ∃ CQ > 0, ∃ CV > 0,
      (∀ (g1 g2 : Vel → ℝ) (M1 M2 : ℝ),
        0 ≤ M1 → 0 ≤ M2 →
        Measurable g1 → Measurable g2 →
        (∀ᵐ v : Vel, weightQ0 q v * |g1 v| ≤ M1) →
        (∀ᵐ v : Vel, weightQ0 q v * |g2 v| ≤ M2) →
        ∀ᵐ v : Vel,
          weightQ0 q v * |boltzmannQPlus g1 g2 v| ≤
            (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1 * M2 ∧
          weightQ0 q v * |boltzmannQMinus g1 g2 v| ≤
            (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1 * M2 ∧
          weightQ0 q v * |boltzmannQ g1 g2 v| ≤
            CQ * collFreq (localMaxwellian Ubar) v * M1 * M2) ∧
      (∀ (f g : Vel → ℝ),
        Measurable f → Measurable g →
        Integrable (fun v => collFreq (localMaxwellian Ubar) v * (f v) ^ 2 / localMaxwellian Ubar v) →
        Integrable (fun v => collFreq (localMaxwellian Ubar) v * (g v) ^ 2 / localMaxwellian Ubar v) →
        normVPrime (localMaxwellian Ubar) (boltzmannQPlus f g) ≤
          CV * (normV (localMaxwellian Ubar) f * normH (localMaxwellian Ubar) g +
                normH (localMaxwellian Ubar) f * normV (localMaxwellian Ubar) g) ∧
        normVPrime (localMaxwellian Ubar) (boltzmannQMinus f g) ≤
          CV * (normV (localMaxwellian Ubar) f * normH (localMaxwellian Ubar) g +
                normH (localMaxwellian Ubar) f * normV (localMaxwellian Ubar) g)) ∧
      (∀ (g1 : Vel → ℝ) (M1 : ℝ),
        0 ≤ M1 → Measurable g1 →
        (∀ᵐ v : Vel, weightQ0 q v * |g1 v| ≤ M1) →
        ∀ v : Vel,
          |collFreq g1 v| ≤ (1 / 2 : ℝ) * CQ * collFreq (localMaxwellian Ubar) v * M1) := by
  first
    | have hθ : 0 < Ubar.temp := EulerState.temp_pos hU
      have hq : 0 < q := lt_trans (by positivity) hq1
      obtain ⟨CQ, hCQ, h1, h3⟩ := Q_part1 hU h0 hq
      obtain ⟨CV, hCV, h2⟩ := Q_part2 hU h0
      exact ⟨CQ, hCQ, CV, hCV, h1, h2, h3⟩

end HardSphereEuler
