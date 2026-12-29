-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.PeriodicSlab
public import HardSphereEuler.Proofs.NonEqUpgrade
public import HardSphereEuler.Proofs.V2BridgeHelpers
import HardSphereEuler.Proofs.MaxwellianEntropy
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

set_option maxHeartbeats 1600000

private def JointMeas (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)

private def GaussianBound (U : EulerState) (q T B : ℝ)
    (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
    weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ B

private noncomputable def relativeEnergy (U : EulerState) (v : Vel) : ℝ :=
  ‖v - U.bulkVel • e1‖ ^ 2

private noncomputable def maxwellCoeff (U : EulerState) : ℝ :=
  U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)

private lemma maxwellCoeff_pos {U : EulerState} (hU : U.IsPhysical) :
    0 < maxwellCoeff U := by
  have hθ := EulerState.temp_pos hU
  have hρ := hU.1
  unfold maxwellCoeff
  positivity

private lemma bridge_q_range {U : EulerState} (hU : U.IsPhysical)
    {β b : ℝ} (hβ : 0 < β) (hb : β < min b (1 / (4 * U.temp))) :
    1 / (4 * U.temp) < 1 / (4 * U.temp) + β ∧
      1 / (4 * U.temp) + β < 1 / (2 * U.temp) := by
  have hθ := EulerState.temp_pos hU
  have he : 1 / (2 * U.temp) = 2 * (1 / (4 * U.temp)) := by
    field_simp
    <;> ring
  constructor
  · linarith
  · rw [he]
    linarith [lt_of_lt_of_le hb (min_le_right _ _)]

private lemma relativeEnergy_upper (U : EulerState) (v : Vel) :
    relativeEnergy U v ≤ 2 * ‖v‖ ^ 2 + 2 * ‖U.bulkVel • e1‖ ^ 2 := by
  have h := norm_sub_le v (U.bulkVel • e1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold relativeEnergy
  nlinarith [sq_nonneg (‖v‖ - ‖U.bulkVel • e1‖)]

private lemma relativeEnergy_lower (U : EulerState) (v : Vel) :
    (3 / 4 : ℝ) * ‖v‖ ^ 2 ≤
      relativeEnergy U v + 3 * ‖U.bulkVel • e1‖ ^ 2 := by
  have h : ‖v‖ ≤ ‖v - U.bulkVel • e1‖ + ‖U.bulkVel • e1‖ := by
    simpa only [sub_add_cancel] using
      norm_add_le (v - U.bulkVel • e1) (U.bulkVel • e1)
  have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
  unfold relativeEnergy
  nlinarith [sq_nonneg (‖v - U.bulkVel • e1‖ - 3 * ‖U.bulkVel • e1‖)]

private lemma gaussian_upper_pointwise {U : EulerState} (hU : U.IsPhysical)
    {q M : ℝ} (hq : 0 < q) (hq' : q < 1 / (2 * U.temp))
    (hM : 0 ≤ M) {v : Vel} {f : ℝ}
    (hf : weightQ q U.bulkVel v * |f - localMaxwellian U v| ≤ M) :
    f ≤ (maxwellCoeff U + M) *
      Real.exp (3 * q * ‖U.bulkVel • e1‖ ^ 2) *
      Real.exp (-(((3 / 4 : ℝ) * q) * ‖v‖ ^ 2)) := by
  have hP := maxwellCoeff_pos hU
  have hE : 0 ≤ relativeEnergy U v := sq_nonneg _
  have hμ : localMaxwellian U v ≤
      maxwellCoeff U * Real.exp (-(q * relativeEnergy U v)) := by
    unfold localMaxwellian
    change maxwellCoeff U * Real.exp (-(relativeEnergy U v) / (2 * U.temp)) ≤ _
    apply mul_le_mul_of_nonneg_left _ hP.le
    apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_right hq'.le hE
    calc
      -(relativeEnergy U v) / (2 * U.temp) =
          -(1 / (2 * U.temp) * relativeEnergy U v) := by ring
      _ ≤ _ := by linarith
  have hd : |f - localMaxwellian U v| ≤
      M * Real.exp (-(q * relativeEnergy U v)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    exact hf
  have hs : -(q * relativeEnergy U v) ≤
      3 * q * ‖U.bulkVel • e1‖ ^ 2 + -(((3 / 4 : ℝ) * q) * ‖v‖ ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left (relativeEnergy_lower U v) hq.le]
  calc
    f ≤ (maxwellCoeff U + M) * Real.exp (-(q * relativeEnergy U v)) := by
      rw [add_mul]
      linarith [le_abs_self (f - localMaxwellian U v)]
    _ ≤ (maxwellCoeff U + M) *
        Real.exp (3 * q * ‖U.bulkVel • e1‖ ^ 2 +
          -(((3 / 4 : ℝ) * q) * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = _ := by
      rw [Real.exp_add]
      ring

private lemma gaussian_core {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq : 0 < q) :
    ∃ m > 0, ∀ {v : Vel} {f : ℝ},
      weightQ q U.bulkVel v * |f - localMaxwellian U v| ≤ m →
      relativeEnergy U v ≤ 16 → m ≤ f := by
  have hθ := EulerState.temp_pos hU
  have hP := maxwellCoeff_pos hU
  let m := maxwellCoeff U * Real.exp (-(16 : ℝ) / (2 * U.temp)) / 2
  have hm : 0 < m := by unfold m; positivity
  refine ⟨m, hm, ?_⟩
  intro v f hf hv
  have hw : 1 ≤ weightQ q U.bulkVel v := by
    unfold weightQ
    exact Real.one_le_exp_iff.mpr (by positivity)
  have hd : |f - localMaxwellian U v| ≤ m :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) hw) hf
  have hμ : 2 * m ≤ localMaxwellian U v := by
    unfold m
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] <;>
      first
      | exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (div_le_div_of_nonneg_right (neg_le_neg hv) (by positivity))) hP.le
      | skip
  linarith [(abs_le.mp hd).1]

private lemma collision_shell_geometry (U : EulerState) (v w ω : Vel)
    (hv : 16 ≤ relativeEnergy U v) (hw : relativeEnergy U w ≤ 1 / 4)
    (hω : ‖ω‖ = 1)
    (ha : ‖v - U.bulkVel • e1‖ / 2 ≤ |inner ℝ (v - U.bulkVel • e1) ω|)
    (hb : |inner ℝ (v - U.bulkVel • e1) ω| ≤ 3 * ‖v - U.bulkVel • e1‖ / 4) :
    ‖v - U.bulkVel • e1‖ / 4 ≤ |inner ℝ (v - w) ω| ∧
    1 ≤ relativeEnergy U (elasticPostVel v w ω) ∧
    relativeEnergy U (elasticPostVel v w ω) ≤ relativeEnergy U v - 1 ∧
    1 ≤ relativeEnergy U (elasticPostVelStar v w ω) ∧
    relativeEnergy U (elasticPostVelStar v w ω) ≤ relativeEnergy U v - 1 ∧
    relativeEnergy U (elasticPostVel v w ω) +
      relativeEnergy U (elasticPostVelStar v w ω) ≤ relativeEnergy U v + 1 / 2 := by
  let u := U.bulkVel • e1
  let x := v - u
  let y := w - u
  let a := inner ℝ x ω
  let c := inner ℝ (v - w) ω
  change 16 ≤ ‖x‖ ^ 2 at hv
  change ‖y‖ ^ 2 ≤ 1 / 4 at hw
  change ‖x‖ / 2 ≤ |a| at ha
  change |a| ≤ 3 * ‖x‖ / 4 at hb
  have hxy : x - y = v - w := by
    unfold x y
    abel
  have hd : a - c = inner ℝ y ω := by
    unfold a c
    rw [← hxy, inner_sub_left x y ω]
    ring
  have hd' : |a - c| ≤ ‖y‖ := by
    rw [hd]
    simpa only [Real.norm_eq_abs, hω, mul_one] using norm_inner_le_norm (𝕜 := ℝ) y ω
  have hxs : 4 ≤ ‖x‖ := by
    nlinarith [norm_nonneg x]
  have hys : ‖y‖ ≤ 1 / 2 := by
    nlinarith [norm_nonneg y]
  have htri : |a| ≤ |a - c| + |c| := by
    simpa only [sub_add_cancel] using abs_add_le (a - c) c
  have hc : ‖x‖ / 4 ≤ |c| := by
    linarith only [hxs, hys, htri, ha, hd']
  have ha₂ := pow_le_pow_left₀ (by positivity : 0 ≤ ‖x‖ / 2) ha 2
  have hb₂ := pow_le_pow_left₀ (abs_nonneg a) hb 2
  have hd₂ := pow_le_pow_left₀ (abs_nonneg (a - c)) hd' 2
  rw [sq_abs] at ha₂ hb₂ hd₂
  have hpost : elasticPostVel x y ω = elasticPostVel v w ω - u := by
    rw [elasticPostVel_apply, elasticPostVel_apply, hxy]
    unfold x
    abel
  have hstar : elasticPostVelStar x y ω = elasticPostVelStar v w ω - u := by
    rw [elasticPostVelStar_apply, elasticPostVelStar_apply, hxy]
    unfold y
    abel
  have hsum :
      relativeEnergy U (elasticPostVel v w ω) +
        relativeEnergy U (elasticPostVelStar v w ω) = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have hh := norm_sq_elasticPostVel_add_norm_sq x y hω
    rw [hpost, hstar] at hh
    exact hh
  have he :
      relativeEnergy U (elasticPostVel v w ω) =
        ‖x‖ ^ 2 - a ^ 2 + (a - c) ^ 2 := by
    have he' : elasticPostVel v w ω - u = x - c • ω := by
      unfold x c
      rw [elasticPostVel_apply]
      abel
    change ‖elasticPostVel v w ω - u‖ ^ 2 = _
    rw [he', norm_sub_sq_real, inner_smul_right, norm_smul, hω,
      mul_one, Real.norm_eq_abs, sq_abs]
    unfold a
    ring
  change ‖x‖ / 4 ≤ |c| ∧
    1 ≤ relativeEnergy U (elasticPostVel v w ω) ∧
    relativeEnergy U (elasticPostVel v w ω) ≤ ‖x‖ ^ 2 - 1 ∧
    1 ≤ relativeEnergy U (elasticPostVelStar v w ω) ∧
    relativeEnergy U (elasticPostVelStar v w ω) ≤ ‖x‖ ^ 2 - 1 ∧
    relativeEnergy U (elasticPostVel v w ω) +
      relativeEnergy U (elasticPostVelStar v w ω) ≤ ‖x‖ ^ 2 + 1 / 2
  refine ⟨hc, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [he, hb₂, hv, sq_nonneg (a - c)]
  · linarith only [he, ha₂, hd₂, hw, hv]
  · linarith only [hsum, he, ha₂, hd₂, hv]
  · linarith only [hsum, he, hb₂, hw, hv, sq_nonneg (a - c)]
  · linarith only [hsum, hw]

private lemma orthogonal_unit (x : Vel) (hx : ‖x‖ = 1) :
    ∃ y : Vel, ‖y‖ = 1 ∧ inner ℝ x y = 0 := by
  have hex : ∃ z : Vel, z - inner ℝ x z • x ≠ 0 := by
    by_contra! h
    have he (z : Vel) : z = inner ℝ x z • x := sub_eq_zero.mp (h z)
    let a : Vel := WithLp.toLp 2 ![1, 0, 0]
    let b : Vel := WithLp.toLp 2 ![0, 1, 0]
    have ha : (1 : ℝ) = inner ℝ x a * x 0 :=
      congrArg (fun v : Vel => v 0) (he a)
    have hb : (0 : ℝ) = inner ℝ x b * x 0 :=
      congrArg (fun v : Vel => v 0) (he b)
    have hc : (1 : ℝ) = inner ℝ x b * x 1 :=
      congrArg (fun v : Vel => v 1) (he b)
    rcases mul_eq_zero.mp hb.symm with hz | hz
    · rw [hz, zero_mul] at hc
      exact one_ne_zero hc
    · rw [hz, mul_zero] at ha
      exact one_ne_zero ha
  obtain ⟨z, hz⟩ := hex
  let y := z - inner ℝ x z • x
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr hz
  have hxy : inner ℝ x y = 0 := by
    unfold y
    rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx]
    ring
  refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy),
      inv_mul_cancel₀ hy.ne']
  · rw [inner_smul_right, hxy, mul_zero]

private lemma angular_band_center (x : Vel) (hx : 0 < ‖x‖) :
    ∃ z : Vel, ‖z‖ = 1 / 2 ∧ inner ℝ x z = 3 / 10 * ‖x‖ := by
  let n := ‖x‖⁻¹ • x
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx),
      inv_mul_cancel₀ hx.ne']
  obtain ⟨y, hy, hny⟩ := orthogonal_unit n hn
  have hxn : x = ‖x‖ • n := by
    unfold n
    rw [smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  clear_value n
  let z := (3 / 10 : ℝ) • n + (2 / 5 : ℝ) • y
  have hzn : ‖z‖ ^ 2 = 1 / 4 := by
    unfold z
    rw [norm_add_sq_real, norm_smul, norm_smul, hn, hy,
      inner_smul_left, inner_smul_right, hny]
    norm_num [Real.norm_eq_abs]
  have hnz : inner ℝ n z = 3 / 10 := by
    unfold z
    rw [inner_add_right, inner_smul_right, inner_smul_right,
      real_inner_self_eq_norm_sq, hn, hny]
    norm_num
  refine ⟨z, by nlinarith [norm_nonneg z], ?_⟩
  calc
    inner ℝ x z = inner ℝ (‖x‖ • n) z := congrArg (fun w => inner ℝ w z) hxn
    _ = _ := by rw [inner_smul_left, hnz, conj_trivial]; ring

private def angularBand (x : Vel) : Set Vel :=
  {ω | ‖x‖ / 2 ≤ |inner ℝ x ω| ∧ |inner ℝ x ω| ≤ 3 * ‖x‖ / 4}

private lemma angularBand_measurable (x : Vel) :
    MeasurableSet (angularBand x) := by
  have h : Measurable (fun ω : Vel => |inner ℝ x ω|) := by fun_prop
  exact (measurableSet_le measurable_const h).inter
    (measurableSet_le h measurable_const)

private lemma angular_band_ball (x z : Vel) (hx : 0 < ‖x‖)
    (hz : ‖z‖ = 1 / 2) (hxz : inner ℝ x z = 3 / 10 * ‖x‖) :
    Metric.ball z (1 / 100) ⊆
      (fun y : Vel => ‖y‖⁻¹ • y) ⁻¹' angularBand x ∩ puncturedUnitBall 3 := by
  intro y hy
  have hd : ‖y - z‖ < 1 / 100 := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have htri : |‖y‖ - ‖z‖| ≤ ‖y - z‖ := abs_norm_sub_norm_le _ _
  obtain ⟨hl, hu⟩ := abs_le.mp htri
  have hyl : 49 / 100 < ‖y‖ := by linarith
  have hyu : ‖y‖ < 51 / 100 := by linarith
  have hyp : 0 < ‖y‖ := by linarith
  have hi := abs_real_inner_le_norm x (y - z)
  rw [inner_sub_right, hxz] at hi
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  have hsmall := mul_lt_mul_of_pos_left hd hx
  have h₁ : ‖x‖ / 2 * ‖y‖ ≤ inner ℝ x y := by
    nlinarith [mul_lt_mul_of_pos_left hyu hx]
  have h₂ : inner ℝ x y ≤ 3 * ‖x‖ / 4 * ‖y‖ := by
    nlinarith [mul_lt_mul_of_pos_left hyl hx]
  have hpos : 0 ≤ inner ℝ x y :=
    le_trans (by positivity) h₁
  refine ⟨?_, mem_puncturedUnitBall.mpr
    ⟨by linarith, norm_pos_iff.mp hyp⟩⟩
  change ‖x‖ / 2 ≤ |inner ℝ x (‖y‖⁻¹ • y)| ∧
    |inner ℝ x (‖y‖⁻¹ • y)| ≤ 3 * ‖x‖ / 4
  rw [inner_smul_right, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hyp.le) hpos),
    mul_comm, ← div_eq_mul_inv]
  exact ⟨(le_div_iff₀ hyp).mpr h₁, (div_le_iff₀ hyp).mpr h₂⟩

private lemma angular_band_mass :
    ∃ m > 0, ∀ x : Vel, 0 < ‖x‖ →
      m ≤ (sphereSurfaceMeasure 3 (angularBand x)).toReal := by
  let r : ℝ := 1 / 100
  have hr : 0 < r := by norm_num [r]
  let W := volume (Metric.ball (0 : Vel) r)
  have hW : 0 < W :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr⟩
  have hWf : W ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨3 * W.toReal, mul_pos (by norm_num)
    (ENNReal.toReal_pos hW.ne' hWf), ?_⟩
  intro x hx
  obtain ⟨z, hz, hxz⟩ := angular_band_center x hx
  have hvol : volume (Metric.ball z r) = W := by
    have hm := (measurePreserving_add_left (volume : Measure Vel) z).map_eq
    have he := congrArg (fun μ : Measure Vel => μ (Metric.ball z r)) hm
    change (volume.map (fun w : Vel => z + w)) (Metric.ball z r) =
      volume (Metric.ball z r) at he
    have hadd : Measurable (fun w : Vel => z + w) := by fun_prop
    rw [Measure.map_apply hadd Metric.isOpen_ball.measurableSet] at he
    have hpre : (fun w : Vel => z + w) ⁻¹' Metric.ball z r =
        Metric.ball (0 : Vel) r := by
      ext w
      simp [Metric.mem_ball, dist_eq_norm]
    rw [hpre] at he
    exact he.symm
  have hm : Measurable (fun y : Vel => ‖y‖⁻¹ • y) :=
    continuous_norm.measurable.inv.smul measurable_id
  have hle : ENNReal.ofReal 3 * W ≤ sphereSurfaceMeasure 3 (angularBand x) := by
    rw [sphereSurfaceMeasure, Measure.smul_apply, smul_eq_mul,
      Measure.map_apply hm (angularBand_measurable x),
      Measure.restrict_apply (hm (angularBand_measurable x))]
    norm_num only [Nat.cast_ofNat]
    apply mul_le_mul_right
    rw [← hvol]
    exact measure_mono (angular_band_ball x z hx hz hxz)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3)] at h
  exact h

private lemma band_gaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun w : Vel => Real.exp (-a * ‖w‖ ^ 2)) := by
  by_contra h
  have he := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) ha
  rw [integral_undef h] at he
  have hp : 0 < (Real.pi / a) ^ ((Module.finrank ℝ Vel : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos ha) _
  exact hp.ne' he.symm

private lemma band_loss_majorant (u : Vel) {D a : ℝ}
    (hD : 0 < D) (ha : 0 < a) :
    ∃ H : Vel → ℝ, Integrable H ∧ (∀ w, 0 ≤ H w) ∧
      ∀ v w : Vel, ‖v - w‖ * (D * Real.exp (-a * ‖w‖ ^ 2)) ≤
        (1 + ‖v - u‖) * H w := by
  let C := 2 + ‖u‖ + 2 / a
  have hC : 0 < C := by unfold C; positivity
  let H := fun w : Vel => D * C * Real.exp (-(a / 2) * ‖w‖ ^ 2)
  refine ⟨H, (band_gaussian_integrable (half_pos ha)).const_mul (D * C),
    fun w => by unfold H; positivity, ?_⟩
  intro v w
  have htri : ‖v - w‖ ≤ ‖v - u‖ + (‖u‖ + ‖w‖) := by
    calc
      _ = ‖(v - u) + (u - w)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖v - u‖ + ‖u - w‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_right (norm_sub_le _ _) _
  have htri' : ‖v - w‖ ≤ (1 + ‖v - u‖) * (1 + ‖u‖ + ‖w‖) := by
    nlinarith [mul_nonneg (norm_nonneg (v - u)) (norm_nonneg u),
      mul_nonneg (norm_nonneg (v - u)) (norm_nonneg w)]
  have hca : 1 ≤ C * (a / 2) := by
    have he : 2 / a * (a / 2) = 1 := by field_simp
    unfold C
    nlinarith [mul_nonneg (norm_nonneg u) ha.le]
  have hc₀ : 2 + ‖u‖ ≤ C := le_add_of_nonneg_right (by positivity)
  have hc : 1 + ‖u‖ + ‖w‖ ≤ C * Real.exp (a / 2 * ‖w‖ ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (a / 2 * ‖w‖ ^ 2)) hC.le)
    nlinarith [mul_le_mul_of_nonneg_right hca (sq_nonneg ‖w‖),
      sq_nonneg (‖w‖ - 1)]
  calc
    _ ≤ ((1 + ‖v - u‖) * (C * Real.exp (a / 2 * ‖w‖ ^ 2))) *
        (D * Real.exp (-a * ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right
        (htri'.trans (mul_le_mul_of_nonneg_left hc (by positivity))) (by positivity)
    _ = (1 + ‖v - u‖) * (D * C *
        (Real.exp (a / 2 * ‖w‖ ^ 2) * Real.exp (-a * ‖w‖ ^ 2))) := by ring
    _ = _ := by
      rw [← Real.exp_add]
      have he : a / 2 * ‖w‖ ^ 2 + -a * ‖w‖ ^ 2 = -(a / 2) * ‖w‖ ^ 2 := by ring
      rw [he]

private def bandRegular (D a : ℝ) (g f : Vel → ℝ) (v : Vel) : Prop :=
  0 ≤ f v ∧ g v ≤ f v ∧ f v ≤ D ∧ f v ≤ D * Real.exp (-a * ‖v‖ ^ 2)

private def bandSection (D a : ℝ) (g f : Vel → ℝ) (v : Vel) : Prop :=
  bandRegular D a g f v ∧
    ∀ᵐ w : Vel, bandRegular D a g f w ∧
      ∀ᵐ ω ∂sphereSurfaceMeasure 3,
        bandRegular D a g f (elasticPostVel v w ω) ∧
        bandRegular D a g f (elasticPostVelStar v w ω)

private lemma bandSection_ae {D a : ℝ} {g f : Vel → ℝ}
    (hg : Measurable g) (hf : Measurable f)
    (h : ∀ᵐ v : Vel, bandRegular D a g f v) :
    ∀ᵐ v : Vel, bandSection D a g f v := by
  let P := bandRegular D a g f
  have hm : MeasurableSet {v | P v} := by
    unfold P bandRegular
    exact (measurableSet_le measurable_const hf).inter
      ((measurableSet_le hg hf).inter
        ((measurableSet_le hf measurable_const).inter
          (measurableSet_le hf (by fun_prop))))
  have hp : ∀ᵐ p : Vel × Vel, P p.1 ∧ P p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and
      (Measure.quasiMeasurePreserving_snd.ae h)
  let R := fun (p : Vel × Vel) (ω : Vel) =>
    P (elasticPostVel p.1 p.2 ω) ∧ P (elasticPostVelStar p.1 p.2 ω)
  have hmR : MeasurableSet {p : Vel × (Vel × Vel) | R p.2 p.1} := by
    have h₁ : Measurable (fun p : Vel × (Vel × Vel) =>
        elasticPostVel p.2.1 p.2.2 p.1) := by
      unfold elasticPostVel
      fun_prop
    have h₂ : Measurable (fun p : Vel × (Vel × Vel) =>
        elasticPostVelStar p.2.1 p.2.2 p.1) := by
      unfold elasticPostVelStar
      fun_prop
    exact (h₁ hm).inter (h₂ hm)
  have hpost : ∀ᵐ p ∂(sphereSurfaceMeasure 3).prod (volume : Measure (Vel × Vel)),
      R p.2 p.1 := by
    apply (Measure.ae_prod_iff_ae_ae hmR).mpr
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
    exact (measurePreserving_elasticCollisionEquiv ω hω).quasiMeasurePreserving.ae hp
  have hswap : ∀ᵐ p ∂(volume : Measure (Vel × Vel)).prod (sphereSurfaceMeasure 3),
      R p.1 p.2 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hpost
  have hboth : ∀ᵐ p : Vel × Vel, ∀ᵐ ω ∂sphereSurfaceMeasure 3, R p ω :=
    Measure.ae_ae_of_ae_prod hswap
  have hh : ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ ω ∂sphereSurfaceMeasure 3, R (v, w) ω :=
    Measure.ae_ae_of_ae_prod hboth
  filter_upwards [h, hh] with v hv hvw
  exact ⟨hv, h.and hvw⟩

private noncomputable def bandIntegrand (f : Vel → ℝ) (v w ω : Vel) : ℝ :=
  |inner ℝ (v - w) ω| *
    (f (elasticPostVel v w ω) * f (elasticPostVelStar v w ω) +
      f (elasticPostVel v w ω) * f (elasticPostVelStar v w ω) -
      f v * f w - f v * f w)

private lemma band_inner_integrable {D a : ℝ} {g f : Vel → ℝ}
    (hf : Measurable f) {v w : Vel}
    (hv : bandRegular D a g f v) (hw : bandRegular D a g f w)
    (hp : ∀ᵐ ω ∂sphereSurfaceMeasure 3,
      bandRegular D a g f (elasticPostVel v w ω) ∧
      bandRegular D a g f (elasticPostVelStar v w ω)) :
    Integrable (bandIntegrand f v w) (sphereSurfaceMeasure 3) := by
  have hm : Measurable (bandIntegrand f v w) := by
    unfold bandIntegrand elasticPostVel elasticPostVelStar
    fun_prop
  apply (integrable_const (μ := sphereSurfaceMeasure 3)
    (‖v - w‖ * (4 * D ^ 2))).mono' hm.aestronglyMeasurable
  filter_upwards [hp, ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω hn
  let y := elasticPostVel v w ω
  let z := elasticPostVelStar v w ω
  have h₁ : 0 ≤ f y * f z := mul_nonneg hω.1.1 hω.2.1
  have h₂ : f y * f z ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul hω.1.2.2.1 hω.2.2.2.1 hω.2.1
      (hω.1.1.trans hω.1.2.2.1)
  have h₃ : 0 ≤ f v * f w := mul_nonneg hv.1 hw.1
  have h₄ : f v * f w ≤ D ^ 2 := by
    rw [sq]
    exact mul_le_mul hv.2.2.1 hw.2.2.1 hw.1 (hv.1.trans hv.2.2.1)
  have hi : |inner ℝ (v - w) ω| ≤ ‖v - w‖ := by
    simpa only [hn, mul_one] using abs_real_inner_le_norm (v - w) ω
  change ‖|inner ℝ (v - w) ω| *
    (f y * f z + f y * f z - f v * f w - f v * f w)‖ ≤ ‖v - w‖ * (4 * D ^ 2)
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  exact mul_le_mul hi (abs_le.mpr ⟨by linarith, by linarith⟩)
    (abs_nonneg _) (norm_nonneg _)

private lemma band_static_sign {U : EulerState} {D a : ℝ}
    (hD : 0 < D) (ha : 0 < a) :
    ∃ K > 0, ∀ {g f : Vel → ℝ}, Measurable f → (∀ v, 0 ≤ g v) →
      ∀ {v : Vel} {b : ℝ}, bandSection D a g f v →
      16 ≤ relativeEnergy U v → f v ≤ b →
      (∀ w ω : Vel, relativeEnergy U w ≤ 1 / 4 → ‖ω‖ = 1 →
        ‖v - U.bulkVel • e1‖ / 2 ≤ |inner ℝ (v - U.bulkVel • e1) ω| →
        |inner ℝ (v - U.bulkVel • e1) ω| ≤ 3 * ‖v - U.bulkVel • e1‖ / 4 →
        K * (1 + ‖v - U.bulkVel • e1‖) * b ≤
          |inner ℝ (v - w) ω| *
            (g (elasticPostVel v w ω) * g (elasticPostVelStar v w ω))) →
      0 ≤ boltzmannQ f f v := by
  classical
  let u := U.bulkVel • e1
  let σ := sphereSurfaceMeasure 3
  let S := (σ Set.univ).toReal
  let B := Metric.ball u (1 / 2)
  let V := (volume B).toReal
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBf : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have hBp : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨u, Metric.mem_ball_self (by norm_num)⟩
  have hV : 0 < V := ENNReal.toReal_pos hBp.ne' hBf
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  obtain ⟨m, hm, hmass⟩ := angular_band_mass
  obtain ⟨H, hHi, hH, hdom⟩ := band_loss_majorant u hD ha
  let I := ∫ w : Vel, H w
  have hI : 0 ≤ I := integral_nonneg hH
  let K := (S * I + 1) / (V * m)
  have hK : 0 < K := by unfold K; positivity
  have hKm : V * m * K = S * I + 1 := by
    unfold K
    exact mul_div_cancel₀ _ (mul_pos hV hm).ne'
  refine ⟨K, hK, ?_⟩
  intro g f hf hg v b hsec hv hb hband
  let x := v - u
  let Z := (1 + ‖x‖) * b
  let A := angularBand x
  have hx : 0 < ‖x‖ := by
    change 16 ≤ ‖x‖ ^ 2 at hv
    nlinarith [norm_nonneg x]
  have hb0 := hsec.1.1.trans hb
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have hA : MeasurableSet A := angularBand_measurable x
  have hmA : m ≤ (σ A).toReal := hmass x hx
  let J := fun w : Vel => ∫ ω, bandIntegrand f v w ω ∂σ
  let P := B.indicator (fun _ : Vel => 2 * m * (K * Z))
  let N := fun w => 2 * S * Z * H w
  have hPi : Integrable P :=
    (integrableOn_const hBf).integrable_indicator hB
  have hNi : Integrable N := hHi.const_mul _
  have hbound : ∀ᵐ w : Vel, P w - N w ≤ J w := by
    filter_upwards [hsec.2] with w hw
    let c := if w ∈ B then K * Z else 0
    have hc0 : 0 ≤ c := by
      unfold c
      split <;> positivity
    let Q := A.indicator (fun _ : Vel => 2 * c)
    have hQi : Integrable Q σ :=
      (integrable_const (μ := σ) (2 * c)).indicator hA
    have hloss (ω : Vel) (hω : ‖ω‖ = 1) :
        |inner ℝ (v - w) ω| * (f v * f w) ≤ Z * H w := by
      have hi : |inner ℝ (v - w) ω| ≤ ‖v - w‖ := by
        simpa only [hω, mul_one] using abs_real_inner_le_norm (v - w) ω
      calc
        _ ≤ ‖v - w‖ * (b * (D * Real.exp (-a * ‖w‖ ^ 2))) :=
          mul_le_mul hi (mul_le_mul hb hw.1.2.2.2 hw.1.1 hb0)
            (mul_nonneg hsec.1.1 hw.1.1) (norm_nonneg _)
        _ = b * (‖v - w‖ * (D * Real.exp (-a * ‖w‖ ^ 2))) := by ring
        _ ≤ b * ((1 + ‖v - u‖) * H w) :=
          mul_le_mul_of_nonneg_left (hdom v w) hb0
        _ = _ := by unfold Z x; ring
    have hpoint : ∀ᵐ ω ∂σ, Q ω - 2 * (Z * H w) ≤ bandIntegrand f v w ω := by
      filter_upwards [hw.2, ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hp hω
      let y := elasticPostVel v w ω
      let z := elasticPostVelStar v w ω
      have hp0 : 0 ≤ |inner ℝ (v - w) ω| * (f y * f z) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg hp.1.1 hp.2.1)
      have hgain : Q ω ≤ 2 * (|inner ℝ (v - w) ω| * (f y * f z)) := by
        by_cases hωA : ω ∈ A
        · rw [show Q ω = 2 * c from Set.indicator_of_mem hωA _]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          unfold c
          split
          next hwB =>
            have hwE : relativeEnergy U w ≤ 1 / 4 := by
              have hh : ‖w - u‖ < 1 / 2 := by
                simpa only [B, Metric.mem_ball, dist_eq_norm] using hwB
              change ‖w - u‖ ^ 2 ≤ 1 / 4
              nlinarith [norm_nonneg (w - u)]
            have hgg := hband w ω hwE hω hωA.1 hωA.2
            calc
              K * Z = K * (1 + ‖v - u‖) * b := by unfold Z x; ring
              _ ≤ |inner ℝ (v - w) ω| * (g y * g z) := hgg
              _ ≤ _ := mul_le_mul_of_nonneg_left
                (mul_le_mul hp.1.2.1 hp.2.2.1 (hg _) hp.1.1) (abs_nonneg _)
          next => exact hp0
        · rw [show Q ω = 0 from Set.indicator_of_notMem hωA _]
          linarith
      change Q ω - 2 * (Z * H w) ≤ |inner ℝ (v - w) ω| *
        (f y * f z + f y * f z - f v * f w - f v * f w)
      linarith only [hgain, hloss ω hω]
    have hci : Integrable (fun _ : Vel => 2 * (Z * H w)) σ :=
      integrable_const _
    have hJ : (∫ ω, Q ω - 2 * (Z * H w) ∂σ) ≤ J w :=
      integral_mono_ae (hQi.sub hci)
        (band_inner_integrable hf hsec.1 hw.1 hw.2) hpoint
    apply le_trans _ hJ
    rw [integral_sub hQi hci]
    have hQ : (∫ ω, Q ω ∂σ) = (σ A).toReal * (2 * c) := by
      unfold Q
      rw [integral_indicator hA, setIntegral_const, smul_eq_mul]
      rfl
    have hconst : (∫ _ : Vel, 2 * (Z * H w) ∂σ) = S * (2 * (Z * H w)) := by
      rw [integral_const, smul_eq_mul]
      rfl
    have hP : P w = 2 * m * c := by
      by_cases hwB : w ∈ B
      · simp only [P, c, Set.indicator_of_mem hwB, if_pos hwB]
      · simp only [P, c, Set.indicator_of_notMem hwB, if_neg hwB, mul_zero]
    rw [hQ, hconst, hP]
    unfold N
    linarith only [mul_le_mul_of_nonneg_right hmA hc0]
  change 0 ≤ (1 / 4 : ℝ) * ∫ w : Vel, J w
  apply mul_nonneg (by norm_num)
  by_cases hJi : Integrable J
  · apply le_trans _ (integral_mono_ae (hPi.sub hNi) hJi hbound)
    have hP : (∫ w : Vel, P w) = V * (2 * m * (K * Z)) := by
      unfold P
      rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
      rfl
    have hN : (∫ w : Vel, N w) = 2 * S * Z * I := by
      unfold N I
      rw [integral_const_mul]
    change 0 ≤ ∫ w : Vel, P w - N w
    rw [integral_sub hPi hNi, hP, hN]
    linarith only [congrArg (fun r : ℝ => r * Z) hKm, hZ]
  · rw [integral_undef hJi]

open MeasureTheory.Measure in
private lemma band_ae_measurable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {P : X → Y → Prop}
    (hp : MeasurableSet {z : X × Y | P z.1 z.2}) :
    MeasurableSet {x : X | ∀ᵐ y ∂ν, P x y} := by
  have hm : Measurable (fun x : X =>
      ν (Prod.mk x ⁻¹' {z : X × Y | P z.1 z.2}ᶜ)) :=
    measurable_measure_prodMk_left hp.compl
  exact hm (measurableSet_singleton (0 : ℝ≥0∞))

private lemma band_section_measurable {D a : ℝ} {g : Vel → ℝ}
    (hg : Measurable g) {F : ℝ → ℝ → Vel → ℝ} (hm : JointMeas F) :
    MeasurableSet {p : ℝ × ℝ × Vel |
      bandSection D a g (F p.1 p.2.1) p.2.2} := by
  have hr {Y : Type} [MeasurableSpace Y]
      (s x : Y → ℝ) (v : Y → Vel)
      (hs : Measurable s) (hx : Measurable x) (hv : Measurable v) :
      MeasurableSet {y | bandRegular D a g (F (s y) (x y)) (v y)} := by
    have hf : Measurable (fun y => F (s y) (x y) (v y)) :=
      hm.comp (hs.prodMk (hx.prodMk hv))
    unfold bandRegular
    exact (measurableSet_le measurable_const hf).inter
      ((measurableSet_le (hg.comp hv) hf).inter
        ((measurableSet_le hf measurable_const).inter
          (measurableSet_le hf (by fun_prop))))
  let R := fun (p : ℝ × ℝ × Vel) (w ω : Vel) =>
    bandRegular D a g (F p.1 p.2.1) (elasticPostVel p.2.2 w ω) ∧
    bandRegular D a g (F p.1 p.2.1) (elasticPostVelStar p.2.2 w ω)
  have hR : MeasurableSet
      {z : ((ℝ × ℝ × Vel) × Vel) × Vel | R z.1.1 z.1.2 z.2} := by
    have h₁ := hr
      (fun z : ((ℝ × ℝ × Vel) × Vel) × Vel => z.1.1.1)
      (fun z => z.1.1.2.1)
      (fun z => elasticPostVel z.1.1.2.2 z.1.2 z.2)
      (by fun_prop) (by fun_prop) (by unfold elasticPostVel; fun_prop)
    have h₂ := hr
      (fun z : ((ℝ × ℝ × Vel) × Vel) × Vel => z.1.1.1)
      (fun z => z.1.1.2.1)
      (fun z => elasticPostVelStar z.1.1.2.2 z.1.2 z.2)
      (by fun_prop) (by fun_prop) (by unfold elasticPostVelStar; fun_prop)
    exact h₁.inter h₂
  have hω := band_ae_measurable (sphereSurfaceMeasure 3)
    (P := fun z : (ℝ × ℝ × Vel) × Vel => R z.1 z.2) hR
  have hw := hr
    (fun z : (ℝ × ℝ × Vel) × Vel => z.1.1)
    (fun z => z.1.2.1) (fun z => z.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  have hpair := band_ae_measurable (volume : Measure Vel)
    (P := fun (p : ℝ × ℝ × Vel) (w : Vel) =>
      bandRegular D a g (F p.1 p.2.1) w ∧
        ∀ᵐ ω ∂sphereSurfaceMeasure 3, R p w ω)
    (hw.inter hω)
  have hv := hr (fun p : ℝ × ℝ × Vel => p.1)
    (fun p => p.2.1) (fun p => p.2.2)
    (by fun_prop) (by fun_prop) (by fun_prop)
  exact hv.inter hpair

private lemma band_collision_measurable {F : ℝ → ℝ → Vel → ℝ}
    (hm : JointMeas F) :
    JointMeas (fun s x v => boltzmannQ (F s x) (F s x) v) := by
  let G := fun z : ((ℝ × ℝ × Vel) × Vel) × Vel =>
    bandIntegrand (F z.1.1.1 z.1.1.2.1) z.1.1.2.2 z.1.2 z.2
  have hG : Measurable G := by
    have happ (w : ((ℝ × ℝ × Vel) × Vel) × Vel → Vel)
        (hw : Measurable w) :
        Measurable (fun z => F z.1.1.1 z.1.1.2.1 (w z)) :=
      hm.comp (measurable_fst.fst.fst.prodMk
        (measurable_fst.fst.snd.fst.prodMk hw))
    have hy := happ (fun z => elasticPostVel z.1.1.2.2 z.1.2 z.2)
      (by unfold elasticPostVel; fun_prop)
    have hz := happ (fun z => elasticPostVelStar z.1.1.2.2 z.1.2 z.2)
      (by unfold elasticPostVelStar; fun_prop)
    have hv := happ (fun z => z.1.1.2.2) (by fun_prop)
    have hw := happ (fun z => z.1.2) (by fun_prop)
    have hi : Measurable (fun z : ((ℝ × ℝ × Vel) × Vel) × Vel =>
        |inner ℝ (z.1.1.2.2 - z.1.2) z.2|) := by fun_prop
    exact hi.mul ((((hy.mul hz).add (hy.mul hz)).sub (hv.mul hw)).sub
      (hv.mul hw))
  let H := fun z : (ℝ × ℝ × Vel) × Vel =>
    ∫ ω, G (z, ω) ∂sphereSurfaceMeasure 3
  have hH : Measurable H :=
    hG.stronglyMeasurable.integral_prod_right.measurable
  have hI : Measurable (fun p : ℝ × ℝ × Vel => ∫ w : Vel, H (p, w)) :=
    hH.stronglyMeasurable.integral_prod_right.measurable
  exact measurable_const.mul hI

private noncomputable def bandDuhamel (F : ℝ → ℝ → Vel → ℝ)
    (ε s : ℝ) (p : ℝ × Vel) : ℝ :=
  F 0 (p.1 - s * p.2 0) p.2 +
    ε⁻¹ * ∫ r in Set.Ioc 0 s,
      boltzmannQ (F r (p.1 - (s - r) * p.2 0))
        (F r (p.1 - (s - r) * p.2 0)) p.2

private lemma band_duhamel_measurable {F : ℝ → ℝ → Vel → ℝ}
    (hm : JointMeas F) (ε : ℝ) :
    Measurable (fun z : ℝ × ℝ × Vel => bandDuhamel F ε z.1 z.2) := by
  let A := {z : (ℝ × ℝ × Vel) × ℝ | z.2 ∈ Set.Ioc 0 z.1.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  let K := fun z : (ℝ × ℝ × Vel) × ℝ =>
    boltzmannQ (F z.2 (z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0))
      (F z.2 (z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0)) z.1.2.2
  have hK : Measurable K := by
    have hh : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ =>
        (z.2, z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0, z.1.2.2)) := by
      fun_prop
    exact (band_collision_measurable hm).comp hh
  have hI : Measurable (fun z : ℝ × ℝ × Vel =>
      ∫ r : ℝ, A.indicator K (z, r)) :=
    (show StronglyMeasurable (Function.uncurry (fun (z : ℝ × ℝ × Vel) (r : ℝ) => A.indicator K (z, r)))
      from (hK.indicator hA).stronglyMeasurable).integral_prod_right.measurable
  have hEq : (fun z : ℝ × ℝ × Vel => ∫ r in Set.Ioc 0 z.1, K (z, r)) =
      (fun z : ℝ × ℝ × Vel => ∫ r : ℝ, A.indicator K (z, r)) := by
    funext z
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : r ∈ Set.Ioc 0 z.1
    · have hh : (z, r) ∈ A := hr
      rw [Set.indicator_of_mem hr, Set.indicator_of_mem hh]
    · have hh : (z, r) ∉ A := hr
      rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hh]
  have hI' : Measurable (fun z : ℝ × ℝ × Vel =>
      ∫ r in Set.Ioc 0 z.1, K (z, r)) := hEq.symm ▸ hI
  have h₀ : Measurable (fun z : ℝ × ℝ × Vel =>
      F 0 (z.2.1 - z.1 * z.2.2 0) z.2.2) := by
    have hh : Measurable (fun z : ℝ × ℝ × Vel =>
        ((0 : ℝ), z.2.1 - z.1 * z.2.2 0, z.2.2)) := by fun_prop
    exact hm.comp hh
  exact h₀.add (measurable_const.mul hI')

private lemma band_shift_ae {P : ℝ × Vel → Prop}
    (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ p : ℝ × Vel, P p) (d : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - d * p.2 0, p.2) := by
  have hswap : ∀ᵐ p : Vel × ℝ, P (p.2, p.1) :=
    (show MeasurePreserving Prod.swap
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) from
        Measure.measurePreserving_swap).quasiMeasurePreserving.ae h
  have hsec : ∀ᵐ v : Vel, ∀ᵐ x : ℝ, P (x, v) :=
    Measure.ae_ae_of_ae_prod hswap
  have hmap : Measurable (fun p : Vel × ℝ => (p.2 - d * p.1 0, p.1)) := by
    fun_prop
  have hnew : ∀ᵐ p : Vel × ℝ, P (p.2 - d * p.1 0, p.1) := by
    apply (Measure.ae_prod_iff_ae_ae (hmap hm)).mpr
    filter_upwards [hsec] with v hv
    have hh : ∀ᵐ x : ℝ, P (-(d * v 0) + x, v) :=
      (measurePreserving_add_left (volume : Measure ℝ)
        (-(d * v 0))).quasiMeasurePreserving.ae hv
    filter_upwards [hh] with x hx
    simpa only [sub_eq_add_neg, add_comm] using hx
  exact (show MeasurePreserving Prod.swap
    ((volume : Measure ℝ).prod (volume : Measure Vel))
    ((volume : Measure Vel).prod (volume : Measure ℝ)) from
      Measure.measurePreserving_swap).quasiMeasurePreserving.ae hnew

private lemma band_flow_ae {P : ℝ → ℝ × Vel → Prop} {t : ℝ}
    (hm : MeasurableSet {z : ℝ × ℝ × Vel | P z.1 z.2})
    (h : ∀ s ∈ Set.Icc 0 t, ∀ᵐ p : ℝ × Vel, P s p) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      P s (p.1 - (t - s) * p.2 0, p.2) := by
  let ν := (volume : Measure ℝ).restrict (Set.Icc 0 t)
  have hmap : Measurable (fun z : ℝ × ℝ × Vel =>
      (z.1, z.2.1 - (t - z.1) * z.2.2 0, z.2.2)) := by fun_prop
  have hjoint : ∀ᵐ z ∂ν.prod (volume : Measure (ℝ × Vel)),
      P z.1 (z.2.1 - (t - z.1) * z.2.2 0, z.2.2) := by
    apply (Measure.ae_prod_iff_ae_ae (hmap hm)).mpr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hi : Measurable (fun p : ℝ × Vel => (s, p)) :=
      measurable_const.prodMk measurable_id
    exact band_shift_ae (P := P s) (hi hm) (h s hs) (t - s)
  have hswap : ∀ᵐ z ∂(volume : Measure (ℝ × Vel)).prod ν,
      P z.2 (z.1.1 - (t - z.2) * z.1.2 0, z.1.2) :=
    (show MeasurePreserving Prod.swap
      ((volume : Measure (ℝ × Vel)).prod ν)
      (ν.prod (volume : Measure (ℝ × Vel))) from
        Measure.measurePreserving_swap).quasiMeasurePreserving.ae hjoint
  exact Measure.ae_ae_of_ae_prod hswap

open intervalIntegral in
private lemma band_primitive_comparison {t a b c : ℝ} {Q : ℝ → ℝ}
    (ht : 0 ≤ t) (hc : 0 ≤ c) (ha : b ≤ a)
    (hsign : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      a + c * (∫ r in (0 : ℝ)..s, Q r) ≤ b → 0 ≤ Q s) :
    b ≤ a + c * (∫ r in (0 : ℝ)..t, Q r) := by
  by_cases hi : IntervalIntegrable Q volume 0 t
  · let H := fun s : ℝ => a + c * (∫ r in (0 : ℝ)..s, Q r)
    have hprim : ContinuousOn (fun s => ∫ r in (0 : ℝ)..s, Q r)
        (Set.Icc 0 t) := by
      rw [← Set.uIcc_of_le ht]
      exact continuousOn_primitive_interval' hi Set.left_mem_uIcc
    have hcont : ContinuousOn H (Set.Icc 0 t) :=
      continuousOn_const.add (continuousOn_const.mul hprim)
    have hrest : Continuous (fun s : Set.Icc 0 t => H s) :=
      continuousOn_iff_continuous_restrict.mp hcont
    let K := {s : Set.Icc 0 t | b ≤ H s}
    have hK : IsCompact K :=
      (isClosed_le continuous_const hrest).isCompact
    have hne : K.Nonempty := by
      refine ⟨⟨0, le_rfl, ht⟩, ?_⟩
      change b ≤ H 0
      simpa [H] using ha
    obtain ⟨u, hu, hmax⟩ := hK.exists_isMaxOn hne
      (continuous_subtype_val.continuousOn)
    have hsub : Set.Ioc (u : ℝ) t ⊆ Set.Icc 0 t :=
      fun _ hx => ⟨u.property.1.trans hx.1.le, hx.2⟩
    have hs' : ∀ᵐ s ∂volume.restrict (Set.Ioc (u : ℝ) t),
        H s ≤ b → 0 ≤ Q s :=
      hsign.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))
    have hnonneg : 0 ≤ ∫ r in (u : ℝ)..t, Q r := by
      rw [intervalIntegral.integral_of_le u.property.2]
      apply MeasureTheory.integral_nonneg_of_ae
      filter_upwards [hs', ae_restrict_mem measurableSet_Ioc] with s hs hsu
      apply hs
      by_contra! hlt
      have hmem : (⟨s, hsub hsu⟩ : Set.Icc 0 t) ∈ K := hlt.le
      have hle : s ≤ (u : ℝ) := hmax hmem
      exact (not_lt_of_ge hle) hsu.1
    have hfull := (intervalIntegrable_iff_integrableOn_Icc_of_le ht).mp hi
    have hi₀ : IntervalIntegrable Q volume 0 (u : ℝ) := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le u.property.1).mpr
      exact hfull.mono_set (Set.Icc_subset_Icc le_rfl u.property.2)
    have hi₁ : IntervalIntegrable Q volume (u : ℝ) t := by
      apply (intervalIntegrable_iff_integrableOn_Icc_of_le u.property.2).mpr
      exact hfull.mono_set (Set.Icc_subset_Icc u.property.1 le_rfl)
    change b ≤ a + c * (∫ r in (0 : ℝ)..(u : ℝ), Q r) at hu
    rw [← intervalIntegral.integral_add_adjacent_intervals hi₀ hi₁]
    linarith only [hu, mul_nonneg hc hnonneg]
  · rw [intervalIntegral.integral_undef hi, mul_zero, add_zero]
    exact ha

private lemma band_characteristic_comparison
    {T ε D a : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {g b : Vel → ℝ} (hg : Measurable g) (hb : Measurable b)
    {F : ℝ → ℝ → Vel → ℝ} (hm : JointMeas F)
    (hs : IsSignedIntegralSolOn ε 0 T F)
    (hreg : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      bandRegular D a g (F t p.1) p.2)
    (hinit : ∀ᵐ p : ℝ × Vel, b p.2 ≤ F 0 p.1 p.2) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      (∀ f : Vel → ℝ, Measurable f → bandSection D a g f p.2 →
        f p.2 ≤ b p.2 → 0 ≤ boltzmannQ f f p.2) →
      b p.2 ≤ F t p.1 p.2 := by
  intro t ht
  let P := fun (s : ℝ) (p : ℝ × Vel) =>
    bandSection D a g (F s p.1) p.2 ∧
      F s p.1 p.2 = bandDuhamel F ε s p
  have hsecM := band_section_measurable (D := D) (a := a) hg hm
  have hFm : Measurable (fun z : ℝ × ℝ × Vel => F z.1 z.2.1 z.2.2) := hm
  have hPm : MeasurableSet {z : ℝ × ℝ × Vel | P z.1 z.2} :=
    hsecM.inter (measurableSet_eq_fun hFm (band_duhamel_measurable hm ε))
  have hP : ∀ s ∈ Set.Icc 0 t, ∀ᵐ p : ℝ × Vel, P s p := by
    intro s hst
    have hsT : s ∈ Set.Icc 0 T := ⟨hst.1, hst.2.trans ht.2⟩
    have hi : Measurable (fun p : ℝ × Vel => (s, p)) :=
      measurable_const.prodMk measurable_id
    have hsec : ∀ᵐ p : ℝ × Vel,
        bandSection D a g (F s p.1) p.2 := by
      apply (Measure.ae_prod_iff_ae_ae (hi hsecM)).mpr
      have hh : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, bandRegular D a g (F s x) v :=
        Measure.ae_ae_of_ae_prod (hreg s hsT)
      filter_upwards [hh] with x hx
      have hfx : Measurable (F s x) :=
        hm.comp (measurable_const.prodMk
          (measurable_const.prodMk measurable_id))
      exact bandSection_ae hg hfx hx
    filter_upwards [hsec, hs s hsT] with p hp he
    refine ⟨hp, ?_⟩
    unfold bandDuhamel
    rw [sub_zero, intervalIntegral.integral_of_le hst.1] at he
    exact he
  have hpath := band_flow_ae (P := P) (t := t) hPm hP
  have hinitM : MeasurableSet {p : ℝ × Vel | b p.2 ≤ F 0 p.1 p.2} :=
    measurableSet_le (hb.comp measurable_snd)
      (hm.comp (measurable_const.prodMk measurable_id))
  have hstart := band_shift_ae
    (P := fun p : ℝ × Vel => b p.2 ≤ F 0 p.1 p.2) hinitM hinit t
  filter_upwards [hpath, hstart, hs t ht] with p hp h₀ hend
  intro hsign
  let X := fun s : ℝ => p.1 - (t - s) * p.2 0
  let Q := fun s : ℝ => boltzmannQ (F s (X s)) (F s (X s)) p.2
  let A := F 0 (p.1 - t * p.2 0) p.2
  have hsign' : ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      A + ε⁻¹ * (∫ r in (0 : ℝ)..s, Q r) ≤ b p.2 → 0 ≤ Q s := by
    filter_upwards [hp, ae_restrict_mem measurableSet_Icc] with s hsp hst
    intro hlow
    have hsec : bandSection D a g (F s (X s)) p.2 := hsp.1
    have he : F s (X s) p.2 = bandDuhamel F ε s (X s, p.2) := hsp.2
    have hfx : Measurable (F s (X s)) :=
      hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    apply hsign _ hfx hsec
    have hx0 : X s - s * p.2 0 = p.1 - t * p.2 0 := by
      unfold X
      ring
    have hxr (r : ℝ) : X s - (s - r) * p.2 0 = X r := by
      unfold X
      ring
    rw [he]
    simp only [bandDuhamel, hx0, hxr]
    rw [intervalIntegral.integral_of_le hst.1] at hlow
    exact hlow
  rw [sub_zero] at hend
  rw [hend]
  exact band_primitive_comparison (Q := Q) (a := A) (b := b p.2)
    (c := ε⁻¹) ht.1 (inv_nonneg.mpr hε.le) h₀ hsign'

private lemma collision_band_transfer {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ K > 0, ∀ {L T ε : ℝ}, 0 < L → 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F : ℝ → ℝ → Vel → ℝ}, JointMeas F →
      IsSpatiallyPeriodic L F → IsMildSolOn ε 0 T F →
      GaussianBound U q T 1 F →
      ∀ (g b : Vel → ℝ), Measurable g → Measurable b →
        (∀ v, 0 ≤ g v) → (∀ v, 0 ≤ b v) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, g p.2 ≤ F t p.1 p.2) →
        (∀ᵐ p : ℝ × Vel, b p.2 ≤ F 0 p.1 p.2) →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          16 ≤ relativeEnergy U p.2 →
          (∀ w ω : Vel, relativeEnergy U w ≤ 1 / 4 → ‖ω‖ = 1 →
            ‖p.2 - U.bulkVel • e1‖ / 2 ≤ |inner ℝ (p.2 - U.bulkVel • e1) ω| →
            |inner ℝ (p.2 - U.bulkVel • e1) ω| ≤ 3 * ‖p.2 - U.bulkVel • e1‖ / 4 →
            K * (1 + ‖p.2 - U.bulkVel • e1‖) * b p.2 ≤
              |inner ℝ (p.2 - w) ω| *
                (g (elasticPostVel p.2 w ω) * g (elasticPostVelStar p.2 w ω))) →
          b p.2 ≤ F t p.1 p.2 := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  let a := (3 / 4 : ℝ) * q
  let D := (maxwellCoeff U + 1) * Real.exp (3 * q * ‖U.bulkVel • e1‖ ^ 2)
  have ha : 0 < a := by unfold a; positivity
  have hP := maxwellCoeff_pos hU
  have hD : 0 < D := by unfold D; positivity
  obtain ⟨K, hK, hsign⟩ := band_static_sign (U := U) hD ha
  refine ⟨K, hK, ?_⟩
  intro L T ε hL hT hε hε1 F hm hp hs hbd g b hgm hbm hg hb hgl hb0 t ht
  have hreg : ∀ s ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      bandRegular D a g (F s p.1) p.2 := by
    intro s hst
    filter_upwards [hs.1 s hst, hgl s hst, hbd s hst] with p hn hl hw
    have hu : F s p.1 p.2 ≤ D * Real.exp (-a * ‖p.2‖ ^ 2) := by
      rw [neg_mul]
      exact gaussian_upper_pointwise hU hq hq2 zero_le_one hw
    have he : Real.exp (-a * ‖p.2‖ ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
    exact ⟨hn, hl, hu.trans (mul_le_of_le_one_right hD.le he), hu⟩
  filter_upwards [band_characteristic_comparison hT hε hgm hbm hm hs.2
    hreg hb0 t ht] with p h
  intro hv hband
  apply h
  intro f hf hsec hfb
  exact hsign hf hg hsec hv hfb hband

private lemma collision_shell_transfer {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ K > 0, ∀ {L T ε : ℝ}, 0 < L → 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F : ℝ → ℝ → Vel → ℝ}, JointMeas F →
      IsSpatiallyPeriodic L F → IsMildSolOn ε 0 T F →
      GaussianBound U q T 1 F →
      ∀ (g b : Vel → ℝ), Measurable g → Measurable b →
        (∀ v, 0 ≤ g v) → (∀ v, 0 ≤ b v) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, g p.2 ≤ F t p.1 p.2) →
        (∀ᵐ p : ℝ × Vel, b p.2 ≤ F 0 p.1 p.2) →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          16 ≤ relativeEnergy U p.2 →
          (∀ y z : Vel,
            1 ≤ relativeEnergy U y → relativeEnergy U y ≤ relativeEnergy U p.2 - 1 →
            1 ≤ relativeEnergy U z → relativeEnergy U z ≤ relativeEnergy U p.2 - 1 →
            relativeEnergy U y + relativeEnergy U z ≤ relativeEnergy U p.2 + 1 / 2 →
            K * b p.2 ≤ g y * g z) →
          b p.2 ≤ F t p.1 p.2 := by
  obtain ⟨K, hK, hband⟩ := collision_band_transfer hU hq1 hq2
  refine ⟨8 * K, by positivity, ?_⟩
  intro L T ε hL hT hε hε1 F hm hp hs hbd g b hgm hbm hg hb hgl hb0 t ht
  filter_upwards [hband hL hT hε hε1 hm hp hs hbd g b hgm hbm hg hb hgl hb0 t ht]
    with p h
  intro hv hprod
  apply h hv
  intro w ω hw hω ha ha'
  obtain ⟨hc, hy, hy', hz, hz', hsum⟩ :=
    collision_shell_geometry U p.2 w ω hv hw hω ha ha'
  have hpair := hprod _ _ hy hy' hz hz' hsum
  let r := ‖p.2 - U.bulkVel • e1‖
  have hr : 4 ≤ r := by
    change 16 ≤ r ^ 2 at hv
    have hr0 : 0 ≤ r := norm_nonneg _
    nlinarith
  have hscale : 1 + r ≤ 8 * |inner ℝ (p.2 - w) ω| := by
    change r / 4 ≤ _ at hc
    linarith
  calc
    _ ≤ K * (8 * |inner ℝ (p.2 - w) ω|) * b p.2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscale hK.le) (hb _)
    _ = |inner ℝ (p.2 - w) ω| * (8 * K * b p.2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpair (abs_nonneg _)

private lemma shell_product {a b K E Y Z : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : K ≤ a * Real.exp (b / 2))
    (hs : Y + Z ≤ E + 1 / 2) :
    K * (a * Real.exp (-(b * (E - 1)))) ≤
      (a * Real.exp (-(b * (Y - 1)))) *
      (a * Real.exp (-(b * (Z - 1)))) := by
  calc
    _ ≤ (a * Real.exp (b / 2)) * (a * Real.exp (-(b * (E - 1)))) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ = a ^ 2 * Real.exp (b / 2 + -(b * (E - 1))) := by
      rw [Real.exp_add]
      ring
    _ ≤ a ^ 2 * Real.exp (-(b * (Y - 1)) + -(b * (Z - 1))) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hs hb.le]
    _ = _ := by
      rw [Real.exp_add]
      ring

private lemma gaussian_barrier {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    {m : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hcore : ∀ {v : Vel} {f : ℝ},
      weightQ q U.bulkVel v * |f - localMaxwellian U v| ≤ m →
      relativeEnergy U v ≤ 16 → m ≤ f)
    {c0 C0 : ℝ} (hc0 : 0 < c0) (hC0 : 0 < C0) :
    ∃ a > 0, ∃ b > 0, ∀ {L T ε : ℝ}, 0 < L → 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F : ℝ → ℝ → Vel → ℝ}, JointMeas F →
      IsSpatiallyPeriodic L F → IsMildSolOn ε 0 T F →
      GaussianBound U q T m F →
      (∀ᵐ p : ℝ × Vel,
        c0 * Real.exp (-(C0 * relativeEnergy U p.2)) ≤ F 0 p.1 p.2) →
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        a * Real.exp (-(b * relativeEnergy U p.2)) ≤ F t p.1 p.2 := by
  obtain ⟨K, hK, hstep⟩ := collision_shell_transfer hU hq1 hq2
  let a := min m (c0 * Real.exp (-C0))
  have ha : 0 < a := lt_min hm (by positivity)
  have ham : a ≤ m := min_le_left _ _
  have hac : a ≤ c0 * Real.exp (-C0) := min_le_right _ _
  let b := C0 + 2 * (K / a)
  have hb : 0 < b := by unfold b; positivity
  have hbC : C0 ≤ b := by
    unfold b
    exact le_add_of_nonneg_right (by positivity)
  have hKa : K ≤ a * Real.exp (b / 2) := by
    have h1 : K / a ≤ b / 2 + 1 := by
      unfold b
      linarith
    have h2 := h1.trans (Real.add_one_le_exp (b / 2))
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp h2
  refine ⟨a, ha, b, hb, ?_⟩
  intro L T ε hL hT hε hε1 F hmeas hper hmild hbd hinit
  let E := relativeEnergy U
  let w := fun v : Vel => a * Real.exp (-(b * (E v - 1)))
  let B := fun v : Vel => if 1 ≤ E v then w v else 0
  have hEmeas : Measurable E := by
    unfold E relativeEnergy
    fun_prop
  have hwmeas : Measurable w := by
    unfold w
    fun_prop
  have hBmeas : Measurable B := by
    unfold B
    exact Measurable.ite (measurableSet_le measurable_const hEmeas)
      hwmeas measurable_const
  have hwpos : ∀ v, 0 < w v := by
    intro v
    unfold w
    positivity
  have hBpos : ∀ v, 0 ≤ B v := by
    intro v
    unfold B
    split
    · exact (hwpos v).le
    · exact le_rfl
  have hwle : ∀ v, 1 ≤ E v → w v ≤ a := by
    intro v hv
    have he : Real.exp (-(b * (E v - 1))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le (sub_nonneg.mpr hv)))
    exact (mul_le_of_le_one_right ha.le he)
  have hB0 : ∀ᵐ p : ℝ × Vel, B p.2 ≤ F 0 p.1 p.2 := by
    filter_upwards [hinit] with p hp
    apply le_trans _ hp
    change B p.2 ≤ c0 * Real.exp (-(C0 * E p.2))
    unfold B
    split
    next hv =>
      unfold w
      calc
        _ ≤ (c0 * Real.exp (-C0)) * Real.exp (-(b * (E p.2 - 1))) :=
          mul_le_mul_of_nonneg_right hac (Real.exp_pos _).le
        _ = c0 * Real.exp (-C0 + -(b * (E p.2 - 1))) := by
          rw [Real.exp_add, mul_assoc]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hc0.le
          apply Real.exp_le_exp.mpr
          nlinarith [mul_le_mul_of_nonneg_right hbC (sub_nonneg.mpr hv)]
    next => positivity
  have hbd1 : GaussianBound U q T 1 F := by
    intro t ht
    filter_upwards [hbd t ht] with p hp
    exact hp.trans hm1
  have hlevels : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      E p.2 ≤ 16 + (n : ℝ) → B p.2 ≤ F t p.1 p.2 := by
    intro n
    induction n with
    | zero =>
      intro t ht
      filter_upwards [hbd t ht, hmild.1 t ht] with p hp hn
      intro hE
      have he : E p.2 ≤ 16 := by simpa using hE
      unfold B
      split
      next hv => exact (hwle _ hv).trans (ham.trans (hcore hp he))
      next => exact hn
    | succ n ih =>
      let g := fun v : Vel => if E v ≤ 16 + (n : ℝ) then B v else 0
      have hgmeas : Measurable g := by
        unfold g
        exact Measurable.ite (measurableSet_le hEmeas measurable_const)
          hBmeas measurable_const
      have hgpos : ∀ v, 0 ≤ g v := by
        intro v
        unfold g
        split
        · exact hBpos v
        · exact le_rfl
      have hgl : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, g p.2 ≤ F t p.1 p.2 := by
        intro t ht
        filter_upwards [ih t ht, hmild.1 t ht] with p hp hn
        unfold g
        split
        next hv => exact hp hv
        next => exact hn
      intro t ht
      have htransfer := hstep hL hT hε hε1 hmeas hper hmild hbd1
        g B hgmeas hBmeas hgpos hBpos hgl hB0 t ht
      filter_upwards [ih t ht, htransfer] with p hp htrans
      intro he
      by_cases hsmall : E p.2 ≤ 16 + (n : ℝ)
      · exact hp hsmall
      have hbig : 16 ≤ E p.2 := by
        have hn : 0 ≤ (n : ℝ) := by positivity
        linarith
      apply htrans hbig
      intro y z hy hy' hz hz' hsum
      change E y ≤ E p.2 - 1 at hy'
      change E z ≤ E p.2 - 1 at hz'
      have he' : E p.2 ≤ 16 + ((n : ℝ) + 1) := by
        simpa only [Nat.cast_succ] using he
      have hy₁ : E y ≤ 16 + (n : ℝ) := by linarith
      have hz₁ : E z ≤ 16 + (n : ℝ) := by linarith
      have hv : 1 ≤ E p.2 := by linarith
      change 1 ≤ E y at hy
      change 1 ≤ E z at hz
      simp only [g, B, if_pos hy₁, if_pos hz₁, if_pos hy, if_pos hz, if_pos hv]
      exact shell_product ha hb hKa hsum
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      E p.2 ≤ 16 + (n : ℝ) → B p.2 ≤ F t p.1 p.2 :=
    ae_all_iff.mpr fun n => hlevels n t ht
  filter_upwards [hall, hbd t ht] with p hp hpp
  obtain ⟨n, hn⟩ := exists_nat_gt (E p.2)
  have hl := hp n (by linarith)
  change a * Real.exp (-(b * E p.2)) ≤ _
  by_cases hv : 1 ≤ E p.2
  · have he : -(b * E p.2) ≤ -(b * (E p.2 - 1)) := by linarith
    have hw : w p.2 ≤ F t p.1 p.2 := by
      simpa only [B, if_pos hv] using hl
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) ha.le).trans hw
  · have he : E p.2 ≤ 16 := by linarith
    have hE : 0 ≤ E p.2 := sq_nonneg _
    have hx : Real.exp (-(b * E p.2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hb.le hE))
    exact (mul_le_of_le_one_right ha.le hx).trans (ham.trans (hcore hpp he))

/-- **Lemma 4.3 (Unshifted two-sided spreading Gaussian bound with $q' = \frac{3}{4}q$).**
Unconditional (uses no external preprint structure). Only the unshifted two-sided bound
is stated here (not the shifted form). -/
theorem lem_gauss_lower {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let μ := localMaxwellian Ubar
    let q' := (3 / 4 : ℝ) * q
    ∃ Mmax > 0, ∀ {c0 C0 : ℝ}, 0 < c0 → 0 < C0 →
      ∃ c1 > 0, ∃ C1 > 0, ∃ C2' > 0,
        ∀ {L T ε : ℝ}, 0 < L → 0 < T → 0 < ε → ε ≤ 1 →
        ∀ {F : ℝ → ℝ → Vel → ℝ},
          Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
          IsSpatiallyPeriodic L F →
          IsMildSolOn ε 0 T F →
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ Mmax) →
          (∀ᵐ p : ℝ × Vel, c0 * Real.exp (-(C0 * ‖p.2 - Ubar.bulkVel • e1‖ ^ 2)) ≤ F 0 p.1 p.2) →
          ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            c1 * Real.exp (-(C1 * ‖p.2‖ ^ 2)) ≤ F t p.1 p.2 ∧
            F t p.1 p.2 ≤ C2' * Real.exp (-(q' * ‖p.2‖ ^ 2)) := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨m₀, hm₀, hcore₀⟩ := gaussian_core hU hq
  let m := min m₀ 1
  have hm : 0 < m := lt_min hm₀ zero_lt_one
  have hm₀' : m ≤ m₀ := min_le_left _ _
  have hm1 : m ≤ 1 := min_le_right _ _
  have hcore : ∀ {v : Vel} {f : ℝ},
      weightQ q Ubar.bulkVel v * |f - localMaxwellian Ubar v| ≤ m →
      relativeEnergy Ubar v ≤ 16 → m ≤ f := by
    intro v f hf hv
    exact hm₀'.trans (hcore₀ (hf.trans hm₀') hv)
  refine ⟨m, hm, ?_⟩
  intro c0 C0 hc0 hC0
  obtain ⟨a, ha, b, hb, hbar⟩ :=
    gaussian_barrier hU hq1 hq2 hm hm1 hcore hc0 hC0
  have hP := maxwellCoeff_pos hU
  refine ⟨a * Real.exp (-(2 * b * ‖Ubar.bulkVel • e1‖ ^ 2)), by positivity,
    2 * b, by positivity,
    (maxwellCoeff Ubar + m) * Real.exp (3 * q * ‖Ubar.bulkVel • e1‖ ^ 2),
    by positivity, ?_⟩
  intro L T ε hL hT hε hε1 F hmeas hper hmild hbd hinit t ht
  filter_upwards [hbar hL hT hε hε1 hmeas hper hmild hbd hinit t ht,
    hbd t ht] with p hp hpp
  constructor
  · apply le_trans _ hp
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (relativeEnergy_upper Ubar p.2) hb.le]
  · exact gaussian_upper_pointwise hU hq hq2 hm.le hpp

private def Conserves (L T : ℝ) (F : ℝ → ℝ → Vel → ℝ)
    (f : ℝ → Vel → ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 T,
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, f x v) ∧
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * F t x v) =
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * f x v) ∧
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F t x v) =
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * f x v)

private def UniqueBall (U : EulerState) (q L ε T r : ℝ)
    (f : ℝ → Vel → ℝ) (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∀ F' : ℝ → ℝ → Vel → ℝ,
    JointMeas F' →
    IsSpatiallyPeriodic L F' →
    IsSignedIntegralSolOn ε 0 T F' →
    (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = f p.1 p.2) →
    GaussianBound U q T r F' →
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2

private lemma gaussianBound_mono {U : EulerState} {q T a b : ℝ}
    {F : ℝ → ℝ → Vel → ℝ} (h : GaussianBound U q T a F) (hab : a ≤ b) :
    GaussianBound U q T b F := by
  intro t ht
  filter_upwards [h t ht] with p hp
  exact hp.trans hab

private lemma velocity_integral_congr {f g : ℝ → Vel → ℝ}
    (h : ∀ᵐ p : ℝ × Vel, f p.1 p.2 = g p.1 p.2)
    (S : Set ℝ) (w : Vel → ℝ) :
    (∫ x in S, ∫ v : Vel, w v * f x v) =
      (∫ x in S, ∫ v : Vel, w v * g x v) := by
  have hh : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, f x v = g x v :=
    Measure.ae_ae_of_ae_prod h
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hh] with x hx
  apply integral_congr_ae
  filter_upwards [hx] with v hv
  rw [hv]

private lemma remove_energy_half (S : Set ℝ) (f : ℝ → Vel → ℝ) :
    (∫ x in S, ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * f x v) =
      (1 / 2 : ℝ) * (∫ x in S, ∫ v : Vel, ‖v‖ ^ 2 * f x v) := by
  simp only [mul_assoc, integral_const_mul]

private lemma conservation_trace {L T : ℝ} {F : ℝ → ℝ → Vel → ℝ}
    {f : ℝ → Vel → ℝ}
    (h0 : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2)
    (hc : ∀ t ∈ Set.Icc 0 T,
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F 0 x v) ∧
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * F 0 x v) ∧
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F 0 x v)) :
    Conserves L T F f := by
  intro t ht
  obtain ⟨hm, hp, he⟩ := hc t ht
  let S := Set.Icc (-(L / 2)) (L / 2)
  refine ⟨hm.trans ?_, hp.trans ?_, ?_⟩
  · simpa only [one_mul] using velocity_integral_congr h0 S (fun _ => 1)
  · exact velocity_integral_congr h0 S (fun v => v 0)
  · rw [remove_energy_half, remove_energy_half] at he
    have he' := mul_left_cancel₀ (by norm_num : (1 / 2 : ℝ) ≠ 0) he
    exact he'.trans (velocity_integral_congr h0 S (fun v => ‖v‖ ^ 2))

private def InteriorEstimate (U : EulerState) (q Λ B : ℝ) : Prop :=
  let κ := nuLowerConst U / 2
  ∀ {T M ε : ℝ}, 0 < T → 0 < M → 0 < ε → ε ≤ 1 →
    ∀ {F G : ℝ → ℝ → Vel → ℝ},
    JointMeas F → JointMeas G →
    IsMildSolOn ε 0 T F → IsMildSolOn ε 0 T G →
    (∀ᵐ p : ℝ × Vel, |p.1| ≤ M → F 0 p.1 p.2 = G 0 p.1 p.2) →
    GaussianBound U q T B F → GaussianBound U q T B G →
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      Real.exp (intConeWeight κ M Λ t p.1 / ε) *
        weightQ q U.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ 4 * B

private lemma interior_parameters {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ l₀ > 0, ∃ B₀ > 0, ∀ {Λ B : ℝ}, l₀ ≤ Λ → 0 ≤ B → B ≤ B₀ →
      InteriorEstimate U q Λ B := by
  obtain ⟨l, hl, b, hb, h⟩ := cor_int_cone hU hq1 hq2
  refine ⟨l + |U.bulkVel|, by positivity, b, hb, ?_⟩
  intro Λ B hΛ hB hBb
  intro T M ε hT hM hε hε1 F G hF hG hmF hmG h0 hbF hbG t ht
  filter_upwards [h hΛ hT hM hε hε1 hB hBb hF hG hmF hmG h0 hbF hbG t ht]
    with p hp
  exact hp.1.trans hp.2

private lemma interior_unique {U : EulerState} (hU : U.IsPhysical)
    {q Λ r T ε : ℝ} (hcone : InteriorEstimate U q Λ r)
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    {F G : ℝ → ℝ → Vel → ℝ}
    (hF : JointMeas F) (hG : JointMeas G)
    (hmF : IsMildSolOn ε 0 T F) (hmG : IsMildSolOn ε 0 T G)
    (h0 : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = G 0 p.1 p.2)
    (hbF : GaussianBound U q T r F) (hbG : GaussianBound U q T r G) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F t p.1 p.2 = G t p.1 p.2 := by
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  intro t ht
  have hall : ∀ n : ℕ, ∀ᵐ p : ℝ × Vel,
      Real.exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε) *
        weightQ q U.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ 4 * r := by
    intro n
    apply hcone hT (by positivity) hε hε1 hF hG hmF hmG _ hbF hbG t ht
    filter_upwards [h0] with p hp
    exact fun _ => hp
  filter_upwards [ae_all_iff.mpr hall] with p hp
  by_contra hne
  let W := weightQ q U.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2|
  have hW : 0 < W := mul_pos (Real.exp_pos _) (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨n, hn⟩ := exists_nat_gt (Λ * t + |p.1| + ((4 * r / W) * ε) / κ)
  have hlarge : ((4 * r / W) * ε) / κ <
      max (((n : ℝ) + 1) - Λ * t - |p.1|) 0 := by
    exact lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hlarge' : (4 * r / W) * ε <
      intConeWeight κ ((n : ℝ) + 1) Λ t p.1 := by
    unfold intConeWeight
    rw [mul_comm κ]
    exact (div_lt_iff₀ hκ).mp hlarge
  have hlarge'' : 4 * r / W <
      intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε :=
    (lt_div_iff₀ hε).mpr hlarge'
  have hexp : 4 * r / W <
      Real.exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε) := by
    exact lt_of_lt_of_le (by linarith)
      (Real.add_one_le_exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε))
  have hh := (div_lt_iff₀ hW).mp hexp
  have hpn := hp n
  rw [mul_assoc] at hpn
  exact (not_lt_of_ge hpn) hh

private def GluingData (U : EulerState) (q ε T B : ℝ) (M : ℕ)
    (f : ℝ → Vel → ℝ) (FM : ℝ → ℝ → Vel → ℝ) : Prop :=
  JointMeas FM ∧
  IsMildSolOn ε 0 T FM ∧
  GaussianBound U q T B FM ∧
  (∀ᵐ p : ℝ × Vel, |p.1| ≤ (M : ℝ) - 1 → FM 0 p.1 p.2 = f p.1 p.2) ∧
  ∃ F : ℝ → ℝ → Vel → ℝ,
    JointMeas F ∧
    IsSpatiallyPeriodic 1 F ∧
    IsMildSolOn ε 0 T F ∧
    (∀ t x, IsTransverselyEven (F t x)) ∧
    (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2) ∧
    GaussianBound U q T B F ∧
    Conserves 1 T F f

private def Glued (U : EulerState) (q ε T γ r A : ℝ)
    (f : ℝ → Vel → ℝ) (FM : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∃ F : ℝ → ℝ → Vel → ℝ,
    JointMeas F ∧
    IsSpatiallyPeriodic 1 F ∧
    IsMildSolOn ε 0 T F ∧
    (∀ t x, IsTransverselyEven (F t x)) ∧
    (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2) ∧
    GaussianBound U q T A F ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-1) 2 →
      weightQ q U.bulkVel p.2 * |F t p.1 p.2 - FM t p.1 p.2| ≤
        A * Real.exp (-((γ * T + 1) / ε))) ∧
    Conserves 1 T F f ∧
    UniqueBall U q 1 ε T r f F

private lemma cone_margin {κ Λ γ T t x : ℝ} (hκ : 0 < κ)
    (hΛ : 0 < Λ) (hγ : 0 < γ) (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc (-1) 2) :
    let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
    γ * T + 1 ≤ intConeWeight κ ((M : ℝ) - 1) Λ t x := by
  let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
  have hM : (Λ + 2 * γ / κ) * T + 2 / κ + 4 ≤ (M : ℝ) :=
    Nat.le_ceil _
  have hx' : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hl : Λ * t ≤ Λ * T := mul_le_mul_of_nonneg_left ht.2 hΛ.le
  have hdiv : (2 * γ / κ) * T + 2 / κ ≤
      (M : ℝ) - 1 - Λ * t - |x| := by
    rw [add_mul] at hM
    linarith
  have he : κ * ((2 * γ / κ) * T + 2 / κ) = 2 * γ * T + 2 := by
    field_simp
    <;> ring
  change γ * T + 1 ≤ κ * max ((M : ℝ) - 1 - Λ * t - |x|) 0
  calc
    _ ≤ 2 * γ * T + 2 := by nlinarith
    _ = _ := he.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdiv.trans (le_max_left _ _)) hκ.le

private lemma gluing_parameters {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let κ := nuLowerConst U / 2
    ∃ Λ₀ > 0, ∃ r₀ > 0, ∀ {Λ γ r : ℝ}, Λ₀ ≤ Λ → 0 < γ → 0 < r → r ≤ r₀ →
      ∀ {T ε : ℝ}, 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {f : ℝ → Vel → ℝ} {FM : ℝ → ℝ → Vel → ℝ},
        let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
        GluingData U q ε T (r / 4) M f FM →
        Glued U q ε T γ r r f FM := by
  obtain ⟨l, hl, b, hb, hcone⟩ := interior_parameters hU hq1 hq2
  obtain ⟨ρ, hρ, hnonneg⟩ := prop_nonneg hU hq1 hq2
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  refine ⟨l, hl, min b ρ, lt_min hb hρ, ?_⟩
  intro Λ γ r hΛ hγ hr hr₀ T ε hT hε hε1 f FM
  let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
  change GluingData U q ε T (r / 4) M f FM → Glued U q ε T γ r r f FM
  intro hdata
  obtain ⟨hFM, hmFM, hbFM, hmatch, F, hF, hper, hmF, heven, h0, hbF, hc⟩ := hdata
  have hΛ' := hl.trans_le hΛ
  have hrb := hr₀.trans (min_le_left _ _)
  have hrρ := hr₀.trans (min_le_right _ _)
  have hr4 : r / 4 ≤ r := by linarith
  have hM : 0 < (M : ℝ) - 1 := by
    have hceil : (Λ + 2 * γ / κ) * T + 2 / κ + 4 ≤ (M : ℝ) :=
      Nat.le_ceil _
    have hpos : 0 < (Λ + 2 * γ / κ) * T + 2 / κ := by positivity
    linarith
  have h0' : ∀ᵐ p : ℝ × Vel, |p.1| ≤ (M : ℝ) - 1 →
      F 0 p.1 p.2 = FM 0 p.1 p.2 := by
    filter_upwards [h0, hmatch] with p hp hmp
    intro hx
    exact hp.trans (hmp hx).symm
  have hcmp := hcone hΛ (show 0 ≤ r / 4 by positivity) (hr4.trans hrb)
    hT hM hε hε1 hF hFM hmF hmFM h0' hbF hbFM
  have hbFr := gaussianBound_mono hbF hr4
  refine ⟨F, hF, hper, hmF, heven, h0, hbFr, ?_, hc, ?_⟩
  · intro t ht
    filter_upwards [hcmp t ht] with p hp
    intro hx
    have hmargin := cone_margin hκ hΛ' hγ hT ht hx
    have hexp := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right hmargin hε.le)
    rw [Real.exp_neg, ← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.exp_pos _)).mpr
    rw [mul_comm]
    rw [mul_assoc] at hp
    calc
      _ ≤ Real.exp (intConeWeight κ ((M : ℝ) - 1) Λ t p.1 / ε) *
          (weightQ q U.bulkVel p.2 * |F t p.1 p.2 - FM t p.1 p.2|) :=
        mul_le_mul_of_nonneg_right hexp (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))
      _ ≤ 4 * (r / 4) := hp
      _ = r := by ring
  · intro G hG hpG hsG hG0 hbG
    have heq : ∀ᵐ p : ℝ × Vel, G 0 p.1 p.2 = F 0 p.1 p.2 := by
      filter_upwards [hG0, h0] with p hgp hfp
      exact hgp.trans hfp.symm
    have hpos : ∀ᵐ p : ℝ × Vel, 0 ≤ G 0 p.1 p.2 := by
      filter_upwards [heq, hmF.1 0 ⟨le_rfl, hT.le⟩] with p hp hn
      exact hp.symm ▸ hn
    have hn := hnonneg (by norm_num : (0 : ℝ) < 1) hT hε hε1
      hG hpG hsG hpos (gaussianBound_mono hbG hrρ)
    exact interior_unique hU (hcone hΛ hr.le hrb) hT hε hε1
      hG hF ⟨hn, hsG⟩ hmF heq hbG hbFr

private def UnitSteps (d : ℝ → ℝ → ℝ) (s : Set ℝ) (D : ℝ) : Prop :=
  ∀ (n : ℕ) (p : Fin (n + 1) → ℝ), Monotone p → (∀ i, p i ∈ s) →
    (∑ i : Fin n, d (p i.succ) (p i.castSucc)) ≤ D

private lemma unit_steps_kinetic {μ : Vel → ℝ} {β D : ℝ}
    {F : ℝ → Vel → ℝ} {s : Set ℝ} (hD : 0 ≤ D) :
    kineticTV μ β F s ≤ ENNReal.ofReal D ↔
      UnitSteps (fun x y => normHbeta μ β (fun v => F x v - F y v)) s D := by
  constructor
  · intro h n p hp hmem
    have hnn (i : Fin n) (_ : i ∈ Finset.univ) :
        0 ≤ normHbeta μ β (fun v => F (p i.succ) v - F (p i.castSucc) v) :=
      Real.sqrt_nonneg _
    have ht : (∑ i : Fin n, ENNReal.ofReal
        (normHbeta μ β (fun v => F (p i.succ) v - F (p i.castSucc) v))) ≤
          kineticTV μ β F s := by
      unfold kineticTV
      exact le_iSup_of_le n (le_iSup_of_le p
        (le_iSup_of_le hp (le_iSup_of_le hmem le_rfl)))
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans h)
    rw [← ENNReal.ofReal_sum_of_nonneg hnn,
      ENNReal.toReal_ofReal (Finset.sum_nonneg hnn),
      ENNReal.toReal_ofReal hD] at he
    exact he
  · intro h
    unfold kineticTV
    refine iSup_le fun n => iSup_le fun p => iSup_le fun hp =>
      iSup_le fun hmem => ?_
    have hnn (i : Fin n) (_ : i ∈ Finset.univ) :
        0 ≤ normHbeta μ β (fun v => F (p i.succ) v - F (p i.castSucc) v) :=
      Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal (h n p hp hmem)

private lemma unit_steps_scalar {f : ℝ → ℝ} {s : Set ℝ} {D : ℝ}
    (hD : 0 ≤ D) :
    eVariationOn f s ≤ ENNReal.ofReal D ↔
      UnitSteps (fun x y => |f x - f y|) s D := by
  have he (n : ℕ) (u : ℕ → ℝ) :
      (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) =
        ENNReal.ofReal (∑ i : Fin n, |f (u (i.val + 1)) - f (u i.val)|) := by
    rw [← Fin.sum_univ_eq_sum_range,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
    simp only [edist_dist, Real.dist_eq]
  constructor
  · intro h n p hp hmem
    let q : ℕ → Fin (n + 1) := fun i => ⟨min i n, by omega⟩
    let u : ℕ → ℝ := fun i => p (q i)
    have hq : Monotone q := by
      intro i j hij
      exact min_le_min hij le_rfl
    have hu : Monotone u := hp.comp hq
    have ht : (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤
        eVariationOn f s :=
      eVariationOn.sum_le_of_monotoneOn_Iic (hu.monotoneOn _)
        (fun i _ => hmem (q i))
    rw [he] at ht
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ht.trans h)
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => abs_nonneg _)),
      ENNReal.toReal_ofReal hD] at hh
    have h₁ (i : Fin n) : q (i.val + 1) = i.succ := by
      apply Fin.ext
      simp only [q, Fin.val_succ]
      omega
    have h₂ (i : Fin n) : q i.val = i.castSucc := by
      apply Fin.ext
      simp only [q, Fin.val_castSucc]
      omega
    simpa only [u, h₁, h₂] using hh
  · intro h
    apply iSup_le
    rintro ⟨n, ⟨u, hu, hmem⟩⟩
    change (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤ _
    rw [he]
    apply ENNReal.ofReal_le_ofReal
    let p : Fin (n + 1) → ℝ := fun i => u i.val
    have hp : Monotone p := fun _ _ hij => hu hij
    exact h n p hp (fun i => hmem i.val)

private lemma unit_periodic_reduce {X : Type*} {F : ℝ → X}
    (hp : IsPeriodic1D 1 F) (x : ℝ) :
    ∃ y ∈ Set.Icc (0 : ℝ) 1, F y = F x := by
  have hper : Function.Periodic F 1 := hp
  refine ⟨x - (⌊x⌋ : ℝ), ⟨?_, ?_⟩, ?_⟩
  · linarith [Int.floor_le x]
  · linarith [Int.lt_floor_add_one x]
  · simpa only [zsmul_eq_mul, mul_one] using hper.sub_zsmul_eq (x := x) ⌊x⌋

private lemma unit_steps_pair {X : Type*} {F : ℝ → X}
    {d : X → X → ℝ} {D : ℝ}
    (hp : IsPeriodic1D 1 F) (hsym : ∀ a b, d a b = d b a)
    (hs : UnitSteps (fun x y => d (F x) (F y)) (Set.Icc 0 1) D)
    (x y : ℝ) : d (F x) (F y) ≤ D := by
  have ordered (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
      (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
      d (F b) (F a) ≤ D := by
    let p : Fin 2 → ℝ := ![a, b]
    have hmono : Monotone p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [p]
    have hmem : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      fin_cases i
      · exact ha
      · exact hb
    simpa [p, Fin.sum_univ_one] using hs 1 p hmono hmem
  obtain ⟨a, ha, hax⟩ := unit_periodic_reduce hp x
  obtain ⟨b, hb, hby⟩ := unit_periodic_reduce hp y
  rw [← hax, ← hby]
  rcases le_total b a with h | h
  · exact ordered b a hb ha h
  · rw [hsym]
    exact ordered a b ha hb h

private lemma unit_step_telescope {n : ℕ} (g : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, (g i.succ - g i.castSucc)) = g (Fin.last n) - g 0 := by
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

private lemma unit_inside_steps {X : Type*} {F : ℝ → X}
    {d : X → X → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hp : IsPeriodic1D 1 F)
    (hnn : ∀ a b, 0 ≤ d a b)
    (hsym : ∀ a b, d a b = d b a)
    (hs : UnitSteps (fun x y => d (F x) (F y)) (Set.Icc 0 1) D)
    (k : ℤ) (m n : ℕ) (p : Fin (n + 1) → ℝ) (hmono : Monotone p) :
    (∑ i : Fin n, if (k : ℝ) ≤ p i.castSucc ∧ p i.succ < (k : ℝ) + m
      then d (F (p i.succ)) (F (p i.castSucc)) else 0) ≤ 2 * m * D := by
  have pair := unit_steps_pair hp hsym hs
  have hper : Function.Periodic F 1 := hp
  induction m with
  | zero =>
    have hz (i : Fin n) :
        ¬ ((k : ℝ) ≤ p i.castSucc ∧ p i.succ < (k : ℝ) + (↑(0 : ℕ) : ℝ)) := by
      have hi := hmono (show i.castSucc ≤ i.succ by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega)
      push_cast
      rintro ⟨hl, hr⟩
      linarith
    simp only [Nat.cast_zero] at hz ⊢
    simp only [if_neg (hz _), Finset.sum_const_zero, mul_zero, zero_mul, le_refl]
  | succ m ih =>
    let c := (k : ℝ) + m
    let z := fun i => min 1 (max 0 (p i - c))
    have hzm : Monotone z := by
      intro i j hij
      apply min_le_min le_rfl
      apply max_le_max le_rfl
      have hh := hmono hij
      linarith
    have hzmem : ∀ i, z i ∈ Set.Icc (0 : ℝ) 1 := by
      intro i
      exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
    have hcell := hs n z hzm hzmem
    let g := fun i => if c ≤ p i then D else 0
    have hg (i : Fin (n + 1)) : 0 ≤ g i ∧ g i ≤ D := by
      unfold g
      split <;> exact ⟨by linarith, by linarith⟩
    have hcross : (∑ i : Fin n, (g i.succ - g i.castSucc)) ≤ D := by
      rw [unit_step_telescope]
      linarith [(hg (Fin.last n)).2, (hg 0).1]
    have htrans (i : Fin (n + 1)) (hl : c ≤ p i) (hr : p i < c + 1) :
        F (z i) = F (p i) := by
      have hz : z i = p i - c := by
        unfold z
        rw [max_eq_right (by linarith : 0 ≤ p i - c),
          min_eq_right (by linarith : p i - c ≤ 1)]
      rw [hz]
      have hc : c = ((k + (m : ℤ) : ℤ) : ℝ) := by
        unfold c
        push_cast
        rfl
      rw [hc]
      simpa only [zsmul_eq_mul, mul_one] using
        hper.sub_zsmul_eq (x := p i) (k + (m : ℤ))
    have hpoint (i : Fin n) :
        (if (k : ℝ) ≤ p i.castSucc ∧ p i.succ < (k : ℝ) + ↑(m + 1)
          then d (F (p i.succ)) (F (p i.castSucc)) else 0) ≤
        (if (k : ℝ) ≤ p i.castSucc ∧ p i.succ < (k : ℝ) + m
          then d (F (p i.succ)) (F (p i.castSucc)) else 0) +
          d (F (z i.succ)) (F (z i.castSucc)) +
          (g i.succ - g i.castSucc) := by
      have hi := hmono (show i.castSucc ≤ i.succ by
        simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
        omega)
      have hgmono : g i.castSucc ≤ g i.succ := by
        unfold g
        split_ifs <;> first | linarith | exact le_rfl
      have h₀ := hnn (F (z i.succ)) (F (z i.castSucc))
      have h₁ := hnn (F (p i.succ)) (F (p i.castSucc))
      split
      next hnew =>
        have hright : p i.succ < c + 1 := by
          unfold c
          push_cast at hnew
          linarith [hnew.2]
        by_cases hold : p i.succ < c
        · rw [if_pos (show (k : ℝ) ≤ p i.castSucc ∧
              p i.succ < (k : ℝ) + m from ⟨hnew.1, hold⟩)]
          linarith
        · have hcs := le_of_not_gt hold
          rw [if_neg (show ¬ ((k : ℝ) ≤ p i.castSucc ∧
              p i.succ < (k : ℝ) + m) from fun h => hold h.2)]
          by_cases hcl : c ≤ p i.castSucc
          · rw [htrans _ hcs hright, htrans _ hcl (by linarith)]
            linarith
          · simp only [g, if_pos hcs, if_neg hcl]
            linarith [pair (p i.succ) (p i.castSucc)]
      next =>
        split <;> linarith
    apply le_trans (Finset.sum_le_sum (fun i _ => hpoint i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    push_cast
    linarith only [ih, hcell, hcross]

private lemma unit_cut_steps {X : Type*} {F : ℝ → X} {a : X}
    {d : X → X → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hp : IsPeriodic1D 1 F) (hnn : ∀ u v, 0 ≤ d u v)
    (hsym : ∀ u v, d u v = d v u) (hzero : d a a = 0)
    (hs : UnitSteps (fun x y => d (F x) (F y)) (Set.Icc 0 1) D)
    (hb : ∀ x, d (F x) a ≤ 2 * D) (M : ℕ) (r : ℝ) :
    let G := fun x => if -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      then F x else a
    UnitSteps (fun x y => d (G (x + r)) (G (y + r))) Set.univ
      (8 * ((M : ℝ) + 1) * D) := by
  let l := -(M : ℝ) - 1 / 2
  let u := (M : ℝ) + 1 / 2
  let G := fun x => if l ≤ x ∧ x < u then F x else a
  change UnitSteps (fun x y => d (G (x + r)) (G (y + r))) Set.univ
    (8 * ((M : ℝ) + 1) * D)
  intro n p hmono _
  let z := fun i => p i + r
  have hzm : Monotone z := fun _ _ hij => add_le_add_left (hmono hij) r
  let k : ℤ := -(M : ℤ) - 1
  let m : ℕ := 2 * M + 2
  have hleft : (k : ℝ) ≤ l := by
    unfold k l
    push_cast
    linarith
  have hright : u ≤ (k : ℝ) + m := by
    unfold k m u
    push_cast
    linarith
  have hmain := unit_inside_steps hD hp hnn hsym hs k m n z hzm
  let g := fun i => (if l ≤ z i then 2 * D else 0) +
    (if u ≤ z i then 2 * D else 0)
  have hg (i : Fin (n + 1)) : 0 ≤ g i ∧ g i ≤ 4 * D := by
    unfold g
    split_ifs <;> constructor <;> linarith
  have hcross : (∑ i : Fin n, (g i.succ - g i.castSucc)) ≤ 4 * D := by
    rw [unit_step_telescope]
    linarith [(hg (Fin.last n)).2, (hg 0).1]
  have hpoint (i : Fin n) :
      d (G (z i.succ)) (G (z i.castSucc)) ≤
        (if (k : ℝ) ≤ z i.castSucc ∧ z i.succ < (k : ℝ) + m
          then d (F (z i.succ)) (F (z i.castSucc)) else 0) +
          (g i.succ - g i.castSucc) := by
    have hi := hzm (show i.castSucc ≤ i.succ by
      simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
      omega)
    have hnn' := hnn (F (z i.succ)) (F (z i.castSucc))
    have hba := hb (z i.succ)
    have hbb := hb (z i.castSucc)
    have hbb' : d a (F (z i.castSucc)) ≤ 2 * D := by
      rw [hsym]
      exact hbb
    have hlu : l ≤ u := by
      unfold l u
      have hM : 0 ≤ (M : ℝ) := by positivity
      linarith
    have hgmono : g i.castSucc ≤ g i.succ := by
      unfold g
      split_ifs <;> linarith
    by_cases hs₁ : l ≤ z i.succ ∧ z i.succ < u
    · rw [show G (z i.succ) = F (z i.succ) from if_pos hs₁]
      by_cases hs₂ : l ≤ z i.castSucc ∧ z i.castSucc < u
      · rw [show G (z i.castSucc) = F (z i.castSucc) from if_pos hs₂,
          if_pos (show (k : ℝ) ≤ z i.castSucc ∧ z i.succ < (k : ℝ) + m from
            ⟨hleft.trans hs₂.1, hs₁.2.trans_le hright⟩)]
        linarith
      · rw [show G (z i.castSucc) = a from if_neg hs₂]
        have hlt : ¬ l ≤ z i.castSucc := fun h => hs₂ ⟨h, hi.trans_lt hs₁.2⟩
        have hgu : ¬ u ≤ z i.succ := not_le.mpr hs₁.2
        have hgu' : ¬ u ≤ z i.castSucc := fun h => hgu (h.trans hi)
        simp only [g, if_pos hs₁.1, if_neg hlt, if_neg hgu, if_neg hgu']
        split <;> linarith
    · rw [show G (z i.succ) = a from if_neg hs₁]
      by_cases hs₂ : l ≤ z i.castSucc ∧ z i.castSucc < u
      · rw [show G (z i.castSucc) = F (z i.castSucc) from if_pos hs₂]
        have hls := hs₂.1.trans hi
        have hus : u ≤ z i.succ := le_of_not_gt fun h => hs₁ ⟨hls, h⟩
        simp only [g, if_pos hs₂.1, if_pos hls, if_pos hus,
          if_neg (not_le.mpr hs₂.2)]
        split <;> linarith
      · rw [show G (z i.castSucc) = a from if_neg hs₂, hzero]
        split <;> linarith
  apply le_trans (Finset.sum_le_sum (fun i _ => hpoint i))
  rw [Finset.sum_add_distrib]
  have hsum := add_le_add hmain hcross
  apply hsum.trans
  unfold m
  push_cast
  nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) hD]

private lemma unit_sup_ae {a : ℝ → ℝ} {D : ℝ}
    (hf : eLpNorm a ⊤ volume ≠ ⊤)
    (hd : (eLpNorm a ⊤ volume).toReal ≤ D) :
    ∀ᵐ x : ℝ, |a x| ≤ D := by
  have hm : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_of_eLpNorm_ne_top hf
  have he : ∀ᵐ x : ℝ, ‖a x‖ₑ ≤ eLpNorm a ⊤ volume := by
    rw [eLpNorm_exponent_top hm]
    exact ae_le_eLpNormEssSup
  filter_upwards [he] with x hx
  have hh := (ENNReal.toReal_mono hf hx).trans hd
  simpa [Real.norm_eq_abs] using hh

private lemma unit_cut_sup {a : ℝ → ℝ} {D : ℝ}
    (hD : 0 ≤ D) (hf : eLpNorm a ⊤ volume ≠ ⊤)
    (hd : (eLpNorm a ⊤ volume).toReal ≤ D)
    (M : ℕ) (r : ℝ) :
    eLpNorm (fun x : ℝ =>
      if -(M : ℝ) - 1 / 2 ≤ x + r ∧ x + r < (M : ℝ) + 1 / 2
      then a (x + r) else 0) ⊤ volume ≤ ENNReal.ofReal D := by
  let s := {x : ℝ | -(M : ℝ) - 1 / 2 ≤ x + r ∧ x + r < (M : ℝ) + 1 / 2}
  have hs : MeasurableSet s :=
    (measurableSet_le measurable_const (measurable_id.add measurable_const)).inter
      (measurableSet_lt (measurable_id.add measurable_const) measurable_const)
  have hm : AEStronglyMeasurable a volume :=
    aestronglyMeasurable_of_eLpNorm_ne_top hf
  have htr : MeasurePreserving (fun x : ℝ => x + r) volume volume :=
    measurePreserving_add_right _ _
  have hm' : AEStronglyMeasurable (fun x : ℝ => a (x + r)) volume :=
    (hm.aemeasurable.comp_quasiMeasurePreserving
      htr.quasiMeasurePreserving).aestronglyMeasurable
  have hbound : ∀ᵐ x : ℝ, |a (x + r)| ≤ D :=
    htr.quasiMeasurePreserving.ae (unit_sup_ae hf hd)
  have hEq : (fun x : ℝ =>
      if -(M : ℝ) - 1 / 2 ≤ x + r ∧ x + r < (M : ℝ) + 1 / 2
      then a (x + r) else 0) = s.indicator (fun x : ℝ => a (x + r)) := by
    funext x
    simp [Set.indicator, s]
  rw [hEq, eLpNorm_exponent_top (hm'.indicator hs)]
  apply eLpNormEssSup_le_of_ae_bound
  filter_upwards [hbound] with x hx
  by_cases hx' : x ∈ s
  · rw [Set.indicator_of_mem hx', Real.norm_eq_abs]
    exact hx
  · rw [Set.indicator_of_notMem hx', norm_zero]
    exact hD

private lemma unit_bv_size {a b c d : ℝ≥0∞} {A V D : ℝ}
    (hA : 0 ≤ A) (hV : 0 ≤ V)
    (ha : a ≤ ENNReal.ofReal A)
    (hb : b ≤ ENNReal.ofReal V)
    (hc : c ≤ ENNReal.ofReal V)
    (hd : d ≤ ENNReal.ofReal V)
    (hsize : A + (V + V + V) ≤ D) :
    a ≠ ⊤ ∧ b + c + d ≠ ⊤ ∧
      a.toReal + (b + c + d).toReal ≤ D := by
  have ht : b + c + d ≤ ENNReal.ofReal (V + V + V) := by
    rw [ENNReal.ofReal_add (add_nonneg hV hV) hV, ENNReal.ofReal_add hV hV]
    exact add_le_add (add_le_add hb hc) hd
  have ha' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
  have ht' := ENNReal.toReal_mono ENNReal.ofReal_ne_top ht
  rw [ENNReal.toReal_ofReal hA] at ha'
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ V + V + V)] at ht'
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ht,
    (add_le_add ha' ht').trans hsize⟩

private lemma unit_component_norm (a b : EulerState) :
    |a.ρ - b.ρ| ≤ (a - b).norm ∧
    |a.m - b.m| ≤ (a - b).norm ∧
    |a.E - b.E| ≤ (a - b).norm := by
  have he : (a - b).norm =
      |a.ρ - b.ρ| + |a.m - b.m| + |a.E - b.E| := rfl
  rw [he]
  have h₁ := abs_nonneg (a.ρ - b.ρ)
  have h₂ := abs_nonneg (a.m - b.m)
  have h₃ := abs_nonneg (a.E - b.E)
  exact ⟨by linarith, by linarith, by linarith⟩

lemma unit_euler_cut {U : EulerState} {U0 : ℝ → EulerState}
    {D : ℝ} (hD : 0 ≤ D) (hp : IsPeriodic1D 1 U0)
    (hs : HasSmallPeriodicBV U U0 1 D) (M : ℕ) (r : ℝ) :
    HasSmallBV U (fun x => truncEulerM M U U0 (x + r))
      (32 * ((M : ℝ) + 1) * D) := by
  let a := fun x => (U0 x - U).norm
  let V := 8 * ((M : ℝ) + 1) * D
  have hV : 0 ≤ V := by unfold V; positivity
  obtain ⟨hf, ht, hsize⟩ := hs
  have ha : (eLpNorm a ⊤ volume).toReal ≤ D :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsize
  have hv : (eulerTV U0 (Set.Icc 0 1)).toReal ≤ D :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsize
  have htv : eulerTV U0 (Set.Icc 0 1) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal hv
  obtain ⟨y, hy⟩ := (unit_sup_ae (a := a) hf ha).exists
  have hy' : (U0 y - U).norm ≤ D := (le_abs_self _).trans hy
  have hsup : eLpNorm (fun x : ℝ => (truncEulerM M U U0 (x + r) - U).norm)
      ⊤ volume ≤ ENNReal.ofReal D := by
    have he : (fun x : ℝ => (truncEulerM M U U0 (x + r) - U).norm) =
        (fun x : ℝ =>
          if -(M : ℝ) - 1 / 2 ≤ x + r ∧ x + r < (M : ℝ) + 1 / 2
          then a (x + r) else 0) := by
      funext x
      unfold truncEulerM
      split
      · rfl
      · change |U.ρ - U.ρ| + |U.m - U.m| + |U.E - U.E| = 0
        simp
    rw [he]
    exact unit_cut_sup hD hf ha M r
  have hcomp (w : EulerState → ℝ)
      (hw : ∀ b c, |w b - w c| ≤ (b - c).norm)
      (htw : eVariationOn (fun x => w (U0 x)) (Set.Icc 0 1) ≤
        eulerTV U0 (Set.Icc 0 1)) :
      eVariationOn (fun x => w (truncEulerM M U U0 (x + r))) Set.univ ≤
        ENNReal.ofReal V := by
    let f := fun x => w (U0 x)
    have hpf : IsPeriodic1D 1 f := by
      intro x
      simp only [f, hp x]
    have hsf : UnitSteps (fun x y => |f x - f y|) (Set.Icc 0 1) D :=
      (unit_steps_scalar hD).mp (htw.trans htv)
    have hpair := unit_steps_pair (d := fun a b : ℝ => |a - b|)
      hpf (fun a b => abs_sub_comm a b) hsf
    have hb (x : ℝ) : |f x - w U| ≤ 2 * D := by
      have hh : |f y - w U| ≤ D := (hw _ _).trans hy'
      have htri : |f x - w U| ≤ |f x - f y| + |f y - w U| := by
        simpa only [sub_add_sub_cancel] using
          abs_add_le (f x - f y) (f y - w U)
      linarith [hpair x y]
    have hcut := unit_cut_steps (F := f) (a := w U)
      (d := fun a b : ℝ => |a - b|) hD hpf (fun _ _ => abs_nonneg _)
      (fun a b => abs_sub_comm a b) (by simp) hsf hb M r
    have he : (fun x => w (truncEulerM M U U0 (x + r))) =
        (fun x : ℝ =>
          if -(M : ℝ) - 1 / 2 ≤ x + r ∧ x + r < (M : ℝ) + 1 / 2
          then f (x + r) else w U) := by
      funext x
      unfold truncEulerM
      split <;> rfl
    rw [he]
    exact (unit_steps_scalar hV).mpr hcut
  have hρ := hcomp EulerState.ρ (fun b c => (unit_component_norm b c).1)
    (by
      unfold eulerTV
      exact (le_add_of_nonneg_right (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  have hm := hcomp EulerState.m (fun b c => (unit_component_norm b c).2.1)
    (by
      unfold eulerTV
      exact (le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right (by positivity)))
  have hE := hcomp EulerState.E (fun b c => (unit_component_norm b c).2.2)
    (by
      unfold eulerTV
      exact le_add_of_nonneg_left (by positivity))
  have hbudget : D + (V + V + V) ≤ 32 * ((M : ℝ) + 1) * D := by
    unfold V
    nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) hD]
  exact unit_bv_size hD hV hsup hρ hm hE hbudget

lemma unit_kinetic_cut {U : EulerState} (hU : U.IsPhysical)
    {β D : ℝ} {F : ℝ → Vel → ℝ}
    (hD : 0 ≤ D) (hm : Measurable (Function.uncurry F))
    (hp : IsPeriodic1D 1 F)
    (hs : HasSmallPeriodicKineticData (localMaxwellian U) β F 1 D)
    (M : ℕ) :
    HasSmallKineticData (localMaxwellian U) β
      (truncKineticM M (localMaxwellian U) F)
      (32 * ((M : ℝ) + 1) * D) := by
  let μ := localMaxwellian U
  let d := fun (f g : Vel → ℝ) => normHbeta μ β (fun v => f v - g v)
  let H := fun (f g : Vel → ℝ) (v : Vel) =>
    Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / μ v
  let a := fun x => d (F x) μ
  let G := fun x : ℝ =>
    if -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 then F x else μ
  let V := 8 * ((M : ℝ) + 1) * D
  have hV : 0 ≤ V := by unfold V; positivity
  have hμ (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hnn (f g : Vel → ℝ) : 0 ≤ d f g := Real.sqrt_nonneg _
  have hHnn (f g : Vel → ℝ) (v : Vel) : 0 ≤ H f g v := by
    unfold H
    exact div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hμ v).le
  have hsq (f g : Vel → ℝ) : d f g ^ 2 = ∫ v : Vel, H f g v :=
    Real.sq_sqrt (integral_nonneg (hHnn f g))
  have hsymH (f g : Vel → ℝ) : H f g = H g f := by
    funext v
    simp only [H, sub_sq_comm (f v) (g v)]
  have hsym (f g : Vel → ℝ) : d f g = d g f := by
    change Real.sqrt (∫ v : Vel, H f g v) = Real.sqrt (∫ v : Vel, H g f v)
    rw [hsymH f g]
  have hzeroH : H μ μ = fun _ => 0 := by
    funext v
    simp [H]
  have hzero : d μ μ = 0 := by
    change Real.sqrt (∫ v : Vel, H μ μ v) = 0
    rw [hzeroH]
    simp
  obtain ⟨hi, hij, hf, ht, hsize⟩ := hs
  have hi' (x : ℝ) : Integrable (H (F x) μ) := hi x
  have hij' (x y : ℝ) : Integrable (H (F x) (F y)) := hij x y
  have ha : (eLpNorm a ⊤ volume).toReal ≤ D :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsize
  have hv : (kineticTV μ β F (Set.Icc 0 1)).toReal ≤ D :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsize
  have htv : kineticTV μ β F (Set.Icc 0 1) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal hv
  have hsteps : UnitSteps (fun x y => d (F x) (F y)) (Set.Icc 0 1) D :=
    (unit_steps_kinetic hD).mp htv
  have hpair := unit_steps_pair hp hsym hsteps
  obtain ⟨y, hy⟩ := (unit_sup_ae (a := a) hf ha).exists
  have hy' : d (F y) μ ≤ D := (le_abs_self _).trans hy
  have hb (x : ℝ) : d (F x) μ ≤ 2 * D := by
    have hpoint (v : Vel) :
        H (F x) μ v ≤ 2 * H (F x) (F y) v + 2 * H (F y) μ v := by
      have hraw : (F x v - μ v) ^ 2 ≤
          2 * (F x v - F y v) ^ 2 + 2 * (F y v - μ v) ^ 2 := by
        nlinarith [sq_nonneg (F x v - 2 * F y v + μ v)]
      have hmul := mul_le_mul_of_nonneg_left hraw
        (Real.exp_pos (2 * β * ‖v‖ ^ 2)).le
      unfold H
      calc
        _ ≤ Real.exp (2 * β * ‖v‖ ^ 2) *
            (2 * (F x v - F y v) ^ 2 + 2 * (F y v - μ v) ^ 2) / μ v :=
          div_le_div_of_nonneg_right hmul (hμ v).le
        _ = _ := by ring
    have hle : (∫ v : Vel, H (F x) μ v) ≤
        ∫ v : Vel, 2 * H (F x) (F y) v + 2 * H (F y) μ v :=
      integral_mono (hi' x)
        (((hij' x y).const_mul 2).add ((hi' y).const_mul 2)) hpoint
    rw [integral_add ((hij' x y).const_mul 2) ((hi' y).const_mul 2),
      integral_const_mul, integral_const_mul,
      ← hsq, ← hsq, ← hsq] at hle
    have h₁ := pow_le_pow_left₀ (hnn _ _) (hpair x y) 2
    have h₂ := pow_le_pow_left₀ (hnn _ _) hy' 2
    nlinarith [hnn (F x) μ]
  have hcut : UnitSteps (fun x y => d (G x) (G y)) Set.univ V := by
    simpa only [add_zero] using
      unit_cut_steps hD hp hnn hsym hzero hsteps hb M 0
  have hvar : kineticTV μ β G Set.univ ≤ ENNReal.ofReal V :=
    (unit_steps_kinetic hV).mpr hcut
  have hsup : eLpNorm (fun x => d (G x) μ) ⊤ volume ≤ ENNReal.ofReal D := by
    have he : (fun x => d (G x) μ) = (fun x : ℝ =>
        if -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
        then a x else 0) := by
      funext x
      unfold G
      split
      · rfl
      · exact hzero
    rw [he]
    simpa only [add_zero] using unit_cut_sup (a := a) hD hf ha M 0
  have hG : truncKineticM M μ F = G := by
    funext x v
    unfold truncKineticM G
    split <;> rfl
  change HasSmallKineticData μ β (truncKineticM M μ F) _
  rw [hG]
  have hzeroi : Integrable (H μ μ) := by
    rw [hzeroH]
    exact integrable_zero _ _ _
  have hGi (x : ℝ) : Integrable (H (G x) μ) := by
    unfold G
    split
    · exact hi' x
    · exact hzeroi
  have hGij (x y : ℝ) : Integrable (H (G x) (G y)) := by
    unfold G
    split_ifs
    · exact hij' x y
    · exact hi' x
    · rw [hsymH]
      exact hi' y
    · exact hzeroi
  refine ⟨hGi, hGij, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar, ?_⟩
  have hsup' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  have hvar' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar
  rw [ENNReal.toReal_ofReal hD] at hsup'
  rw [ENNReal.toReal_ofReal hV] at hvar'
  apply (add_le_add hsup' hvar').trans
  unfold V
  nlinarith [mul_nonneg (show 0 ≤ (M : ℝ) by positivity) hD]

private lemma unit_moment_integrable {U : EulerState} (hU : U.IsPhysical)
    {w : Vel → ℝ} (hw : Measurable w)
    (hb : ∀ v, |w v| ≤ 1 + ‖v‖ ^ 2) :
    Integrable (fun v => w v * localMaxwellian U v) ∧
    Integrable (fun v => (w v) ^ 2 * localMaxwellian U v) := by
  let μ := localMaxwellian U
  let a := 1 / (2 * U.temp)
  let b := a / 4
  let C := 1 + 1 / b
  let D := maxwellCoeff U * Real.exp (3 * a * ‖U.bulkVel • e1‖ ^ 2)
  have hθ := EulerState.temp_pos hU
  have ha : 0 < a := by unfold a; positivity
  have hb' : 0 < b := by unfold b; positivity
  have hC : 0 < C := by unfold C; positivity
  have hP := maxwellCoeff_pos hU
  have hD : 0 < D := by unfold D; positivity
  have hμ (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have hmax (v : Vel) : μ v ≤ D * Real.exp (-(3 * b) * ‖v‖ ^ 2) := by
    change maxwellCoeff U * Real.exp (-(relativeEnergy U v) / (2 * U.temp)) ≤ _
    unfold D
    rw [mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hP.le
    apply Real.exp_le_exp.mpr
    have he : -(relativeEnergy U v) / (2 * U.temp) =
        -a * relativeEnergy U v := by unfold a; ring
    rw [he]
    unfold b
    linarith only [mul_le_mul_of_nonneg_left (relativeEnergy_lower U v) ha.le]
  have hCb : 1 ≤ C * b := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hb'.ne']
    linarith
  have hC1 : 1 ≤ C := by
    unfold C
    exact le_add_of_nonneg_right (by positivity)
  have hpoly (v : Vel) :
      1 + ‖v‖ ^ 2 ≤ C * Real.exp (b * ‖v‖ ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (b * ‖v‖ ^ 2)) hC.le)
    linarith only [hC1, mul_le_mul_of_nonneg_right hCb (sq_nonneg ‖v‖)]
  let H := fun v : Vel => C ^ 2 * D * Real.exp (-b * ‖v‖ ^ 2)
  have hHi : Integrable H :=
    (band_gaussian_integrable hb').const_mul _
  have hbound (v : Vel) : (1 + ‖v‖ ^ 2) ^ 2 * μ v ≤ H v := by
    calc
      _ ≤ (C * Real.exp (b * ‖v‖ ^ 2)) ^ 2 *
          (D * Real.exp (-(3 * b) * ‖v‖ ^ 2)) :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) (hpoly v) 2)
          (hmax v) (hμ v).le (sq_nonneg _)
      _ = C ^ 2 * D * Real.exp
          (b * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 + -(3 * b) * ‖v‖ ^ 2) := by
        rw [Real.exp_add, Real.exp_add]
        ring
      _ = H v := by
        have he : b * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 + -(3 * b) * ‖v‖ ^ 2 =
            -b * ‖v‖ ^ 2 := by ring
        rw [he]
  constructor
  · apply hHi.mono' (hw.mul hμm).aestronglyMeasurable
    filter_upwards with v
    change ‖w v * μ v‖ ≤ H v
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hμ v)]
    apply le_trans _ (hbound v)
    apply mul_le_mul_of_nonneg_right _ (hμ v).le
    nlinarith [hb v, sq_nonneg ‖v‖, sq_nonneg (‖v‖ ^ 2)]
  · apply hHi.mono' ((hw.pow_const 2).mul hμm).aestronglyMeasurable
    filter_upwards with v
    change ‖(w v) ^ 2 * μ v‖ ≤ H v
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hμ v).le)]
    apply le_trans _ (hbound v)
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb v) 2
    rw [sq_abs] at hh
    exact mul_le_mul_of_nonneg_right hh (hμ v).le

private noncomputable def unitDiffDensity (U : EulerState) (β : ℝ)
    (f g : Vel → ℝ) (v : Vel) : ℝ :=
  Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 / localMaxwellian U v

private lemma unit_moment_component {U : EulerState} (hU : U.IsPhysical)
    {β : ℝ} (hβ : 0 < β) (w : Vel → ℝ) (hw : Measurable w)
    (hb : ∀ v, |w v| ≤ 1 + ‖v‖ ^ 2) :
    let μ := localMaxwellian U
    ∃ C ≥ 1, ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
      Integrable (unitDiffDensity U β f μ) →
      Integrable (unitDiffDensity U β g μ) →
      Integrable (unitDiffDensity U β f g) →
      |(∫ v : Vel, w v * f v) - (∫ v : Vel, w v * g v)| ≤
        C * normHbeta μ β (fun v => f v - g v) := by
  let μ := localMaxwellian U
  let P := fun v => (w v) ^ 2 * μ v
  let J := ∫ v : Vel, P v
  have hμ (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  obtain ⟨hwi, hPi⟩ := unit_moment_integrable hU hw hb
  have hP : Integrable P := hPi
  have hJ : 0 ≤ J := integral_nonneg fun v => mul_nonneg (sq_nonneg _) (hμ v).le
  have haux (f g : Vel → ℝ) (hf : Measurable f) (hg : Measurable g)
      (hi : Integrable (unitDiffDensity U β f g)) :
      Integrable (fun v => w v * (f v - g v)) ∧
      |∫ v : Vel, w v * (f v - g v)| ≤
        (J + 1) * normHbeta μ β (fun v => f v - g v) := by
    let H := unitDiffDensity U β f g
    let W := fun v => w v * (f v - g v)
    let A := normHbeta μ β (fun v => f v - g v)
    let I := ∫ v : Vel, W v
    have hH : Integrable H := hi
    have hH0 (v : Vel) : 0 ≤ H v :=
      div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (hμ v).le
    have hA : 0 ≤ A := Real.sqrt_nonneg _
    have hAsq : A ^ 2 = ∫ v : Vel, H v :=
      Real.sq_sqrt (integral_nonneg hH0)
    have hd (v : Vel) (t : ℝ) : 2 * t * W v ≤ t ^ 2 * P v + H v := by
      have he : H v * μ v =
          Real.exp (2 * β * ‖v‖ ^ 2) * (f v - g v) ^ 2 :=
        div_mul_cancel₀ _ (hμ v).ne'
      have hlarge : 1 ≤ Real.exp (2 * β * ‖v‖ ^ 2) :=
        Real.one_le_exp_iff.mpr (by positivity)
      apply le_of_mul_le_mul_right _ (hμ v)
      rw [add_mul, he]
      unfold P W
      linarith only [sq_nonneg (t * w v * μ v - (f v - g v)),
        mul_le_mul_of_nonneg_right hlarge (sq_nonneg (f v - g v))]
    have hW : Integrable W := by
      apply (hP.add hH).mono' (hw.mul (hf.sub hg)).aestronglyMeasurable
      filter_upwards with v
      change ‖W v‖ ≤ P v + H v
      rw [Real.norm_eq_abs]
      have hp : 0 ≤ P v := mul_nonneg (sq_nonneg _) (hμ v).le
      exact abs_le.mpr ⟨by linarith [hd v (-1), hH0 v],
        by linarith [hd v 1, hH0 v]⟩
    have ht (t : ℝ) : 2 * t * I ≤ t ^ 2 * J + A ^ 2 := by
      have hle : (∫ v : Vel, 2 * t * W v) ≤
          ∫ v : Vel, t ^ 2 * P v + H v :=
        integral_mono (hW.const_mul _) ((hP.const_mul _).add hH)
          (fun v => hd v t)
      rw [integral_const_mul, integral_add (hP.const_mul _) hH,
        integral_const_mul, ← hAsq] at hle
      exact hle
    refine ⟨hW, ?_⟩
    change |I| ≤ (J + 1) * A
    by_contra! hlt
    let r := |I| / (J + 1)
    have hden : 0 < J + 1 := by positivity
    have hr : A < r := (lt_div_iff₀ hden).mpr (by linarith)
    have he : r * (J + 1) = |I| := div_mul_cancel₀ _ hden.ne'
    have hh : 2 * r * |I| ≤ r ^ 2 * J + A ^ 2 := by
      rcases le_total 0 I with h | h
      · rw [abs_of_nonneg h]
        exact ht r
      · rw [abs_of_nonpos h]
        linarith only [ht (-r)]
    rw [← he] at hh
    nlinarith only [hh, mul_nonneg (sq_nonneg r) hJ,
      mul_pos (sub_pos.mpr hr) (add_pos_of_pos_of_nonneg (hA.trans_lt hr) hA)]
  have hsingle (f : Vel → ℝ) (hf : Measurable f)
      (hi : Integrable (unitDiffDensity U β f μ)) :
      Integrable (fun v => w v * f v) := by
    have hd := (haux f μ hf hμm hi).1
    have he : (fun v => w v * f v) =
        (fun v => w v * (f v - μ v)) + (fun v => w v * μ v) := by
      funext v
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact hd.add hwi
  refine ⟨J + 1, by linarith, ?_⟩
  intro f g hf hg hfi hgi hi
  have hh := (haux f g hf hg hi).2
  simp_rw [mul_sub] at hh
  rw [integral_sub (hsingle f hf hfi) (hsingle g hg hgi)] at hh
  exact hh

private lemma unit_moment_distance {U : EulerState} (hU : U.IsPhysical)
    {β : ℝ} (hβ : 0 < β) :
    let μ := localMaxwellian U
    ∃ C ≥ 1, ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
      Integrable (unitDiffDensity U β f μ) →
      Integrable (unitDiffDensity U β g μ) →
      Integrable (unitDiffDensity U β f g) →
      (moments f - moments g).norm ≤
        C * normHbeta μ β (fun v => f v - g v) := by
  have hcoord (v : Vel) : |v 0| ≤ 1 + ‖v‖ ^ 2 := by
    have he : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    rw [Real.norm_eq_abs (v 0)] at he
    nlinarith [sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, sq_nonneg (|v 0| - 1)]
  obtain ⟨C₁, hC₁, h₁⟩ := unit_moment_component hU hβ
    (fun _ => 1) measurable_const (fun v => by simp [sq_nonneg])
  obtain ⟨C₂, hC₂, h₂⟩ := unit_moment_component hU hβ
    (fun v => v 0) (by fun_prop) hcoord
  obtain ⟨C₃, hC₃, h₃⟩ := unit_moment_component hU hβ
    (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2) (by fun_prop)
    (fun v => by
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2)]
      nlinarith [sq_nonneg ‖v‖])
  refine ⟨C₁ + C₂ + C₃, by linarith, ?_⟩
  intro f g hf hg hfi hgi hi
  have hρ := h₁ hf hg hfi hgi hi
  simp only [one_mul] at hρ
  have hm := h₂ hf hg hfi hgi hi
  have hE := h₃ hf hg hfi hgi hi
  rw [add_mul, add_mul]
  exact add_le_add (add_le_add hρ hm) hE

lemma unit_moment_bound {U : EulerState} (hU : U.IsPhysical)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 1, ∀ {D : ℝ} {F : ℝ → Vel → ℝ}, 0 ≤ D →
      Measurable (Function.uncurry F) →
      HasSmallPeriodicKineticData (localMaxwellian U) β F 1 D →
      HasSmallPeriodicBV U (fun x => moments (F x)) 1 (C * D) := by
  obtain ⟨K, hK, hdist⟩ := unit_moment_distance hU hβ
  have hKp : 0 < K := zero_lt_one.trans_le hK
  refine ⟨4 * K, by linarith, ?_⟩
  intro D F hD hm hs
  let μ := localMaxwellian U
  let d := fun x y => normHbeta μ β (fun v => F x v - F y v)
  let a := fun x => normHbeta μ β (fun v => F x v - μ v)
  let G := fun x => moments (F x)
  let V := K * D
  have hV : 0 ≤ V := mul_nonneg hKp.le hD
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have hFm (x : ℝ) : Measurable (F x) :=
    hm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hi, hij, hf, ht, hsize⟩ := hs
  have hi' (x : ℝ) : Integrable (unitDiffDensity U β (F x) μ) := hi x
  have hμi : Integrable (unitDiffDensity U β μ μ) := by
    have he : unitDiffDensity U β μ μ = fun _ => 0 := by
      funext v
      simp [unitDiffDensity]
    rw [he]
    exact integrable_zero _ _ _
  have hbg : moments μ = U := moments_localMaxwellian hU
  have hsingle (x : ℝ) : (G x - U).norm ≤ K * a x := by
    have hh := hdist (hFm x) hμm (hi' x) hμi (hi' x)
    rw [hbg] at hh
    exact hh
  have hpair (x y : ℝ) : (G x - G y).norm ≤ K * d x y :=
    hdist (hFm x) (hFm y) (hi' x) (hi' y) (hij x y)
  have ha : (eLpNorm a ⊤ volume).toReal ≤ D :=
    (le_add_of_nonneg_right ENNReal.toReal_nonneg).trans hsize
  have hv : (kineticTV μ β F (Set.Icc 0 1)).toReal ≤ D :=
    (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsize
  have htv : kineticTV μ β F (Set.Icc 0 1) ≤ ENNReal.ofReal D := by
    rw [← ENNReal.ofReal_toReal ht]
    exact ENNReal.ofReal_le_ofReal hv
  have hsteps : UnitSteps d (Set.Icc 0 1) D :=
    (unit_steps_kinetic hD).mp htv
  have hmeas (w : Vel → ℝ) (hw : Measurable w) :
      Measurable (fun x => ∫ v : Vel, w v * F x v) := by
    have hh : Measurable (fun p : ℝ × Vel => w p.2 * F p.1 p.2) :=
      (hw.comp measurable_snd).mul hm
    exact hh.stronglyMeasurable.integral_prod_right.measurable
  have hρ : Measurable (fun x => (G x).ρ) := by
    have h1 : (fun x => (G x).ρ) = fun x => ∫ v : Vel, (1 : ℝ) * F x v := by
      funext x; simp [G, moments]
    rw [h1]
    exact hmeas (fun _ => 1) measurable_const
  have hm' : Measurable (fun x => (G x).m) :=
    hmeas (fun v => v 0) (by fun_prop)
  have hE : Measurable (fun x => (G x).E) :=
    hmeas (fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2) (by fun_prop)
  have hnorm : Measurable (fun x => (G x - U).norm) := by
    change Measurable (fun x =>
      |(G x).ρ - U.ρ| + |(G x).m - U.m| + |(G x).E - U.E|)
    exact ((continuous_abs.measurable.comp (hρ.sub measurable_const)).add
      (continuous_abs.measurable.comp (hm'.sub measurable_const))).add
      (continuous_abs.measurable.comp (hE.sub measurable_const))
  have hsup : eLpNorm (fun x => (G x - U).norm) ⊤ volume ≤ ENNReal.ofReal V := by
    rw [eLpNorm_exponent_top hnorm.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards [unit_sup_ae (a := a) hf ha] with x hx
    have hn : 0 ≤ (G x - U).norm := by
      unfold EulerState.norm
      positivity
    change ‖(G x - U).norm‖ ≤ V
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact (hsingle x).trans
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hx) hKp.le)
  have hcomp (w : EulerState → ℝ)
      (hw : ∀ b c, |w b - w c| ≤ (b - c).norm) :
      eVariationOn (fun x => w (G x)) (Set.Icc 0 1) ≤ ENNReal.ofReal V := by
    apply (unit_steps_scalar hV).mpr
    intro n p hp hmem
    calc
      _ ≤ ∑ i : Fin n, K * d (p i.succ) (p i.castSucc) :=
        Finset.sum_le_sum fun i _ => (hw _ _).trans (hpair _ _)
      _ = K * ∑ i : Fin n, d (p i.succ) (p i.castSucc) := by
        rw [Finset.mul_sum]
      _ ≤ V := mul_le_mul_of_nonneg_left (hsteps n p hp hmem) hKp.le
  have hbudget : V + (V + V + V) ≤ 4 * K * D := by
    unfold V
    linarith
  exact unit_bv_size hV hV hsup
    (hcomp EulerState.ρ (fun b c => (unit_component_norm b c).1))
    (hcomp EulerState.m (fun b c => (unit_component_norm b c).2.1))
    (hcomp EulerState.E (fun b c => (unit_component_norm b c).2.2))
    hbudget

private lemma unit_euler_shift {U : EulerState} {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ}
    (ck : CK2026WholeLine U φ ℓ0 ϱ)
    {U0 : ℝ → EulerState} {M : ℕ} {Λ T : ℝ}
    (hΛ : |U.bulkVel| + U.soundSpeed + ck.CCK * ck.δCK < Λ)
    (hΛp : 0 < Λ) (hM : Λ * T + 4 ≤ (M : ℝ))
    (hp : IsPeriodic1D 1 U0)
    (hs : ∀ r : ℝ, HasSmallBV U (fun x => truncEulerM M U U0 (x + r)) ck.δCK) :
    let V := truncEulerM M U U0
    HasSmallBV U V ck.δCK ∧
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 →
        ck.eulerSemigroup V t (x + 1) = ck.eulerSemigroup V t x := by
  let V := truncEulerM M U U0
  have hV : HasSmallBV U V ck.δCK := by
    simpa only [V, add_zero] using hs 0
  refine ⟨hV, ?_⟩
  intro t ht
  have heq : ∀ᵐ x : ℝ, x ∈ Set.Icc (-(M : ℝ)) ((M : ℝ) - 1) →
      V (x + 1) = V x := by
    filter_upwards with x
    intro hx
    have hx₀ : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx₁ : -(M : ℝ) - 1 / 2 ≤ x + 1 ∧ x + 1 < (M : ℝ) + 1 / 2 :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [V, truncEulerM, if_pos hx₀, if_pos hx₁, hp x]
  have hlocal := ck.thm2_2_local_unique (hs 1) hV ht.1 heq
  have hspeed : (|U.bulkVel| + U.soundSpeed + ck.CCK * ck.δCK) * t ≤ Λ * T :=
    (mul_le_mul_of_nonneg_right hΛ.le ht.1).trans
      (mul_le_mul_of_nonneg_left ht.2 hΛp.le)
  filter_upwards [ck.thm2_2_shift 1 hV t ht.1, hlocal] with x hshift hloc
  intro hx
  exact hshift.symm.trans (hloc ⟨by linarith [hx.1], by linarith [hx.2]⟩)

private lemma unit_cut_scale {a b C d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hC : 1 ≤ C) (hd : 0 < d) :
    ∃ d₀ > 0, ∀ {δ S T : ℝ}, 0 < δ → δ ≤ d₀ → 1 ≤ S → 0 < T →
      let M := Nat.ceil (a * T + b)
      let η := δ / (S * (1 + T))
      0 < η ∧ η ≤ d ∧ 32 * ((M : ℝ) + 1) * (C * η) ≤ d := by
  let K := 32 * (a + b + 2) * C
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hK : 0 < K := by unfold K; positivity
  refine ⟨min d (d / K), lt_min hd (div_pos hd hK), ?_⟩
  intro δ S T hδ hδ₀ hS hT
  let M := Nat.ceil (a * T + b)
  let η := δ / (S * (1 + T))
  have hSp : 0 < S := zero_lt_one.trans_le hS
  have hden : 0 < S * (1 + T) := by positivity
  have hη : 0 < η := div_pos hδ hden
  have hηS : η * (S * (1 + T)) = δ := div_mul_cancel₀ _ hden.ne'
  have hden' : 1 + T ≤ S * (1 + T) :=
    le_mul_of_one_le_left (by positivity) hS
  have hηT : η * (1 + T) ≤ δ :=
    (mul_le_mul_of_nonneg_left hden' hη.le).trans hηS.le
  have hηδ : η ≤ δ := by nlinarith [mul_pos hη hT]
  have hm : (M : ℝ) < a * T + b + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hm' : (M : ℝ) + 1 ≤ (a + b + 2) * (1 + T) := by
    nlinarith [mul_pos hb hT]
  have hKδ : K * δ ≤ d := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hδ₀.trans (min_le_right _ _))
  refine ⟨hη, hηδ.trans (hδ₀.trans (min_le_left _ _)), ?_⟩
  calc
    _ ≤ 32 * ((a + b + 2) * (1 + T)) * (C * η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by norm_num))
        (by positivity)
    _ = K * (η * (1 + T)) := by unfold K; ring
    _ ≤ K * δ := mul_le_mul_of_nonneg_left hηT hK.le
    _ ≤ d := hKδ

private lemma unit_euler_parameters {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ} (ck : CK2026WholeLine U φ ℓ0 ϱ)
    {Λ γ : ℝ}
    (hΛ : |U.bulkVel| + U.soundSpeed + ck.CCK * ck.δCK < Λ)
    (hγ : 0 < γ) :
    let κ := nuLowerConst U / 2
    ∃ d > 0, ∀ {δ S T : ℝ}, 0 < δ → δ ≤ d → 1 ≤ S → 0 < T →
      ∀ {U0 : ℝ → EulerState}, IsPeriodic1D 1 U0 →
      HasSmallPeriodicBV U U0 1 (δ / (S * (1 + T))) →
      let M := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
      let V := truncEulerM M U U0
      HasSmallBV U V ck.δCK ∧
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 →
          ck.eulerSemigroup V t (x + 1) = ck.eulerSemigroup V t x := by
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  have hc : 0 < ck.CCK := zero_lt_one.trans_le ck.hCCK
  have hs : 0 ≤ U.soundSpeed := Real.sqrt_nonneg _
  have hΛp : 0 < Λ := by
    linarith [abs_nonneg U.bulkVel, mul_pos hc ck.hδCK]
  obtain ⟨d, hd, hscale⟩ := unit_cut_scale
    (show 0 < Λ + 2 * γ / κ by positivity)
    (show 0 < 2 / κ + 4 by positivity) (le_refl (1 : ℝ)) ck.hδCK
  refine ⟨d, hd, ?_⟩
  intro δ S T hδ hδd hS hT U0 hp hsmall
  let M := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
  have hM : Λ * T + 4 ≤ (M : ℝ) := by
    have hceil : (Λ + 2 * γ / κ) * T + 2 / κ + 4 ≤ (M : ℝ) :=
      Nat.le_ceil _
    have h₁ : 0 < 2 * γ / κ * T := by positivity
    have h₂ : 0 < (2 : ℝ) / κ := by positivity
    linarith
  obtain ⟨hη, _, hsize⟩ := hscale hδ hδd hS hT
  have he : Nat.ceil ((Λ + 2 * γ / κ) * T + (2 / κ + 4)) = M := by
    unfold M
    rw [add_assoc]
  rw [he, one_mul] at hsize
  apply unit_euler_shift ck hΛ hΛp hM hp
  intro r
  have hcut := unit_euler_cut hη.le hp hsmall M r
  exact ⟨hcut.1, hcut.2.1, hcut.2.2.trans hsize⟩

private def LineReady (U : EulerState) (q ε R B : ℝ)
    (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  JointMeas F ∧
  (∀ T > 0, IsMildSolOn ε 0 T F) ∧
  (∀ t ≥ 0, ∀ x, IsTransverselyEven (F t x)) ∧
  (∀ᵐ p : ℝ × Vel, R < |p.1| → F 0 p.1 p.2 = localMaxwellian U p.2) ∧
  (∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
    weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ B)

private lemma prepared_weight {U : EulerState} (hU : U.IsPhysical)
    {β β' : ℝ} (hβ : 0 < β) (hβ' : β < β') :
    ∃ A > 0, ∀ v : Vel,
      weightQ (1 / (4 * U.temp) + β) U.bulkVel v ≤
        A * (Real.exp (β' * ‖v‖ ^ 2) / Real.sqrt (localMaxwellian U v)) := by
  let d := β' - β
  let u := ‖U.bulkVel • e1‖
  let K := β * u ^ 2 + (β * u) ^ 2 / d
  have hd : 0 < d := sub_pos.mpr hβ'
  have hP := maxwellCoeff_pos hU
  have hθ := EulerState.temp_pos hU
  refine ⟨Real.sqrt (maxwellCoeff U) * Real.exp K, by positivity, ?_⟩
  intro v
  have hs : relativeEnergy U v ≤ (‖v‖ + u) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
  have hK : d * K = d * β * u ^ 2 + (β * u) ^ 2 := by
    unfold K
    field_simp
    <;> ring
  have hβd : β' = β + d := by unfold d; ring
  have hshift : β * relativeEnergy U v ≤ β' * ‖v‖ ^ 2 + K := by
    apply le_of_mul_le_mul_left _ hd
    calc
      _ ≤ d * (β * (‖v‖ + u) ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hβ.le) hd.le
      _ ≤ _ := by
        rw [hβd]
        nlinarith [sq_nonneg (d * ‖v‖ - β * u)]
  have hμ := localMaxwellian_pos hU v
  have hroot : Real.sqrt (localMaxwellian U v) =
      Real.sqrt (maxwellCoeff U) *
        Real.exp (-(1 / (4 * U.temp) * relativeEnergy U v)) := by
    have he : localMaxwellian U v =
        (Real.sqrt (maxwellCoeff U) *
          Real.exp (-(1 / (4 * U.temp) * relativeEnergy U v))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hP.le, sq, ← Real.exp_add]
      change maxwellCoeff U * Real.exp (-(relativeEnergy U v) / (2 * U.temp)) = _
      congr 2
      <;> ring
    rw [he, Real.sqrt_sq (by positivity)]
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hμ)
  rw [mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hμ).ne', hroot]
  change Real.exp ((1 / (4 * U.temp) + β) * relativeEnergy U v) * _ ≤ _
  calc
    _ = Real.sqrt (maxwellCoeff U) *
        Real.exp ((1 / (4 * U.temp) + β) * relativeEnergy U v +
          -(1 / (4 * U.temp) * relativeEnergy U v)) := by
      rw [Real.exp_add]
      ring
    _ ≤ Real.sqrt (maxwellCoeff U) * Real.exp (K + β' * ‖v‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Real.exp_le_exp.mpr
      linarith
    _ = _ := by rw [Real.exp_add, mul_assoc]

private lemma convolution_locality {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ x : ℝ} (hℓ : 0 < ℓ) {f g : ℝ → ℝ}
    (heq : ∀ y, |x - y| ≤ ℓ → f y = g y) :
    conv1D φ ℓ f x = conv1D φ ℓ g x := by
  unfold conv1D
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    by_cases hy : |x - y| ≤ ℓ
    · simp only [heq y hy]
    · have hh : 1 < |(x - y) / ℓ| := by
        rw [abs_div, abs_of_pos hℓ]
        exact (one_lt_div hℓ).mpr (lt_of_not_ge hy)
      simp only [scaledMollifier, hφ.supp _ hh, mul_zero, zero_mul]

private lemma exterior_convolution_eq {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {R ℓ x c : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ}
    (hs : ∀ y, R < |y| → f y = c) (hx : R + ℓ < |x|)
    (hmass : (∫ y : ℝ, scaledMollifier φ ℓ (x - y)) = 1) :
    conv1D φ ℓ f x = c := by
  have heq : ∀ y, |x - y| ≤ ℓ → f y = c := by
    intro y hy
    apply hs
    have htri : |x| ≤ |x - y| + |y| := by
      simpa only [sub_add_cancel] using abs_add_le (x - y) y
    linarith
  rw [convolution_locality hφ hℓ (g := fun _ => c) heq]
  unfold conv1D
  rw [integral_mul_const, hmass, one_mul]

private lemma truncation_window {M : ℕ} {x y ℓ : ℝ}
    (hx : |x| ≤ (M : ℝ) - 1) (hy : |x - y| ≤ ℓ) (hℓ : ℓ ≤ 1) :
    -(M : ℝ) - 1 / 2 ≤ y ∧ y < (M : ℝ) + 1 / 2 := by
  obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
  obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
  constructor <;> linarith

private lemma truncation_prepared_trace {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {M : ℕ} {U : EulerState} {U0 : ℝ → EulerState} {ℓ x : ℝ}
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hx : |x| ≤ (M : ℝ) - 1) :
    eulerConv1D φ ℓ (truncEulerM M U U0) x = eulerConv1D φ ℓ U0 x := by
  have heq (w : EulerState → ℝ) :
      conv1D φ ℓ (fun y => w (truncEulerM M U U0 y)) x =
        conv1D φ ℓ (fun y => w (U0 y)) x := by
    apply convolution_locality hφ hℓ
    intro y hy
    simp only [truncEulerM, if_pos (truncation_window hx hy hℓ1)]
  exact EulerState.ext (heq EulerState.ρ) (heq EulerState.m) (heq EulerState.E)

private lemma truncation_kinetic_trace {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {M : ℕ} {μ : Vel → ℝ} {F0 : ℝ → Vel → ℝ} {ℓ x : ℝ}
    (hℓ : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1) (hx : |x| ≤ (M : ℝ) - 1) (v : Vel) :
    (if ℓ = 0 then truncKineticM M μ F0
      else kineticConv1D φ ℓ (truncKineticM M μ F0)) x v =
      (if ℓ = 0 then F0 else kineticConv1D φ ℓ F0) x v := by
  by_cases hz : ℓ = 0
  · have hw := truncation_window (y := x) hx
      (show |x - x| ≤ ℓ by simpa using hℓ) hℓ1
    simp only [if_pos hz, truncKineticM, if_pos hw]
  · simp only [if_neg hz]
    unfold kineticConv1D
    apply convolution_locality hφ (lt_of_le_of_ne hℓ (Ne.symm hz))
    intro y hy
    simp only [truncKineticM, if_pos (truncation_window hx hy hℓ1)]

private lemma mollifier_mass {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    (∫ y : ℝ, scaledMollifier φ ℓ (x - y)) = 1 := by
  have hreflect : (∫ y : ℝ, scaledMollifier φ ℓ (x - y)) =
      ∫ y : ℝ, scaledMollifier φ ℓ y := by
    calc
      _ = ∫ y : ℝ, scaledMollifier φ ℓ (x + -y) := by
        simp only [sub_eq_add_neg]
      _ = ∫ y : ℝ, scaledMollifier φ ℓ (x + y) := by
        have h := Measure.integral_comp_mul_left
          (fun y : ℝ => scaledMollifier φ ℓ (x + y)) (-1 : ℝ)
        simpa using h
      _ = _ := integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (scaledMollifier φ ℓ) x
  rw [hreflect]
  unfold scaledMollifier
  rw [integral_const_mul]
  have hscale : (∫ y : ℝ, φ (y / ℓ)) = ℓ := by
    simp_rw [div_eq_mul_inv, mul_comm _ ℓ⁻¹]
    rw [Measure.integral_comp_mul_left, hφ.integral_one]
    simp [abs_of_pos hℓ]
  rw [hscale, inv_mul_cancel₀ hℓ.ne']

private lemma mollifier_measurable {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    (ℓ : ℝ) : Measurable (scaledMollifier φ ℓ) := by
  have hm := hφ.smooth.continuous.measurable
  unfold scaledMollifier
  exact measurable_const.mul (hm.comp (measurable_id.div_const ℓ))

private lemma mollifier_nonneg {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    0 ≤ scaledMollifier φ ℓ x :=
  mul_nonneg (inv_nonneg.mpr hℓ.le) (hφ.nonneg _)

private lemma kinetic_convolution_measurable {φ : ℝ → ℝ}
    (hφ : ValidMollifier φ) {ℓ : ℝ} {F : ℝ → Vel → ℝ}
    (hm : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (kineticConv1D φ ℓ F)) := by
  let H := fun p : (ℝ × Vel) × ℝ =>
    scaledMollifier φ ℓ (p.1.1 - p.2) * F p.2 p.1.2
  have hH : Measurable H := by
    exact ((mollifier_measurable hφ ℓ).comp
      (measurable_fst.fst.sub measurable_snd)).mul
      (hm.comp (measurable_snd.prodMk measurable_fst.snd))
  change Measurable (fun p : ℝ × Vel => ∫ y : ℝ, H (p, y))
  exact hH.stronglyMeasurable.integral_prod_right.measurable

private lemma kinetic_convolution_even {φ : ℝ → ℝ} {ℓ : ℝ}
    {F : ℝ → Vel → ℝ} (he : ∀ x, IsTransverselyEven (F x)) :
    ∀ x, IsTransverselyEven (kineticConv1D φ ℓ F x) := by
  intro x
  constructor
  · intro v
    unfold kineticConv1D conv1D
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp only [(he y).1 v]
  · intro v
    unfold kineticConv1D conv1D
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by simp only [(he y).2 v]

private lemma kinetic_convolution_nonneg {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {F : ℝ → Vel → ℝ} (hn : ∀ x v, 0 ≤ F x v) :
    ∀ x v, 0 ≤ kineticConv1D φ ℓ F x v := by
  intro x v
  exact integral_nonneg fun y => mul_nonneg (mollifier_nonneg hφ hℓ _) (hn y v)

private lemma scalar_convolution_bound {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hm : Measurable f)
    {a d : ℝ} (hd : 0 ≤ d) (hf : ∀ᵐ y : ℝ, |f y - a| ≤ d) (x : ℝ) :
    |conv1D φ ℓ f x - a| ≤ d := by
  let k := fun y : ℝ => scaledMollifier φ ℓ (x - y)
  have hmass : (∫ y : ℝ, k y) = 1 := mollifier_mass hφ hℓ x
  have hk : Integrable k := by
    by_contra h
    rw [integral_undef h] at hmass
    exact zero_ne_one hmass
  have hk0 : ∀ y, 0 ≤ k y := fun _ => mollifier_nonneg hφ hℓ _
  have hkm : Measurable k :=
    (mollifier_measurable hφ ℓ).comp (measurable_const.sub measurable_id)
  have hdiff : Integrable (fun y => k y * (f y - a)) := by
    apply (hk.mul_const d).mono'
      (hkm.mul (hm.sub measurable_const)).aestronglyMeasurable
    filter_upwards [hf] with y hy
    change ‖k y * (f y - a)‖ ≤ k y * d
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 y)]
    exact mul_le_mul_of_nonneg_left hy (hk0 y)
  have hfi : Integrable (fun y => k y * f y) := by
    have heq : (fun y => k y * f y) =
        (fun y => k y * (f y - a)) + (fun y => k y * a) := by
      funext y
      simp only [Pi.add_apply]
      ring
    rw [heq]
    exact hdiff.add (hk.mul_const a)
  have hid : conv1D φ ℓ f x - a = ∫ y : ℝ, k y * (f y - a) := by
    simp_rw [mul_sub]
    rw [integral_sub hfi (hk.mul_const a), integral_mul_const, hmass, one_mul]
    rfl
  rw [hid, ← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_integral_norm _)
  calc
    _ ≤ ∫ y : ℝ, k y * d := by
      apply integral_mono_ae hdiff.norm (hk.mul_const d)
      filter_upwards [hf] with y hy
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk0 y)]
      exact mul_le_mul_of_nonneg_left hy (hk0 y)
    _ = d := by rw [integral_mul_const, hmass, one_mul]

private lemma kinetic_convolution_weight {U : EulerState}
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ q δ : ℝ}
    (hℓ : 0 < ℓ) (hδ : 0 < δ) {F : ℝ → Vel → ℝ}
    (hm : Measurable (Function.uncurry F))
    (hw : ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F p.1 p.2 - localMaxwellian U p.2| ≤ δ) :
    ∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 *
      |kineticConv1D φ ℓ F p.1 p.2 - localMaxwellian U p.2| ≤ δ := by
  have hswap : ∀ᵐ p : Vel × ℝ,
      weightQ q U.bulkVel p.1 * |F p.2 p.1 - localMaxwellian U p.1| ≤ δ :=
    (show MeasurePreserving Prod.swap
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) from
        Measure.measurePreserving_swap).quasiMeasurePreserving.ae hw
  have hv : ∀ᵐ v : Vel, ∀ᵐ y : ℝ,
      weightQ q U.bulkVel v * |F y v - localMaxwellian U v| ≤ δ :=
    Measure.ae_ae_of_ae_prod hswap
  have hall : ∀ᵐ v : Vel, ∀ x : ℝ,
      weightQ q U.bulkVel v * |kineticConv1D φ ℓ F x v - localMaxwellian U v| ≤ δ := by
    filter_upwards [hv] with v h
    intro x
    have hpos : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    have hmf : Measurable (fun y => F y v) :=
      hm.comp (measurable_id.prodMk measurable_const)
    have hf : ∀ᵐ y : ℝ, |F y v - localMaxwellian U v| ≤
        δ / weightQ q U.bulkVel v := by
      filter_upwards [h] with y hy
      exact (le_div_iff₀ hpos).mpr (by rw [mul_comm]; exact hy)
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp
      (scalar_convolution_bound hφ hℓ hmf (div_nonneg hδ.le hpos.le) hf x)
  have hp : ∀ᵐ p : ℝ × Vel, ∀ x : ℝ, weightQ q U.bulkVel p.2 *
      |kineticConv1D φ ℓ F x p.2 - localMaxwellian U p.2| ≤ δ :=
    Measure.quasiMeasurePreserving_snd.ae hall
  filter_upwards [hp] with p hh
  exact hh p.1

private lemma weighted_square_dual {w f P H : ℝ}
    (hw : 0 < w) (hP : 0 ≤ P) (hH : 0 ≤ H)
    (he : w * f ^ 2 = P * H) (t : ℝ) :
    2 * w * t * f ≤ w * t ^ 2 * P + H := by
  rcases hP.eq_or_lt with hz | hp
  · rw [← hz, zero_mul] at he
    have hf := (mul_eq_zero.mp he).resolve_left hw.ne'
    have hf' : f = 0 := by nlinarith
    simp only [hf', ← hz, mul_zero, zero_add]
    exact hH
  · apply le_of_mul_le_mul_left _ hp
    linarith only [mul_nonneg hw.le (sq_nonneg (t * P - f)), he]

private lemma weighted_square_integral {w : ℝ} (hw : 0 < w)
    {f P H : ℝ → ℝ} (hf : Measurable f)
    (hP : Integrable P) (hH : Integrable H)
    (hP0 : ∀ z, 0 ≤ P z) (hH0 : ∀ z, 0 ≤ H z)
    (he : ∀ z, w * (f z) ^ 2 = P z * H z)
    (hb : 0 < ∫ z : ℝ, P z) :
    Integrable f ∧
      w * (∫ z : ℝ, f z) ^ 2 ≤
        (∫ z : ℝ, P z) * (∫ z : ℝ, H z) := by
  have hd (z t : ℝ) := weighted_square_dual hw (hP0 z) (hH0 z) (he z) t
  have hfi : Integrable f := by
    apply (((hP.const_mul w).add hH).mul_const (2 * w)⁻¹).mono'
      hf.aestronglyMeasurable
    filter_upwards with z
    change ‖f z‖ ≤ (w * P z + H z) * (2 * w)⁻¹
    rw [Real.norm_eq_abs, ← div_eq_mul_inv]
    apply (le_div_iff₀ (by positivity : 0 < 2 * w)).mpr
    rcases le_total 0 (f z) with h | h
    · rw [abs_of_nonneg h]
      linarith only [hd z 1]
    · rw [abs_of_nonpos h]
      linarith only [hd z (-1)]
  refine ⟨hfi, ?_⟩
  let b := ∫ z : ℝ, P z
  let y := ∫ z : ℝ, f z
  let t := y / b
  have ht : t * b = y := div_mul_cancel₀ _ hb.ne'
  have hi : (∫ z : ℝ, 2 * w * t * f z) ≤
      ∫ z : ℝ, w * t ^ 2 * P z + H z :=
    integral_mono (hfi.const_mul _) ((hP.const_mul _).add hH)
      (fun z => hd z t)
  rw [integral_const_mul, integral_add (hP.const_mul _) hH,
    integral_const_mul] at hi
  change 2 * w * t * y ≤ w * t ^ 2 * b + ∫ z : ℝ, H z at hi
  change w * y ^ 2 ≤ b * ∫ z : ℝ, H z
  calc
    _ = b * (2 * w * t * y - w * t ^ 2 * b) := by
      rw [← ht]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hi]) hb.le

private noncomputable def kineticDensity (U : EulerState) (β : ℝ)
    (f : Vel → ℝ) (v : Vel) : ℝ :=
  Real.exp (2 * β * ‖v‖ ^ 2) * (f v) ^ 2 / localMaxwellian U v

private lemma kineticDensity_nonneg {U : EulerState} (hU : U.IsPhysical)
    (β : ℝ) (f : Vel → ℝ) (v : Vel) :
    0 ≤ kineticDensity U β f v := by
  have hμ := localMaxwellian_pos hU v
  unfold kineticDensity
  positivity

private lemma kineticDensity_measurable {U : EulerState} {β : ℝ}
    {g : ℝ → Vel → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun p : ℝ × Vel => kineticDensity U β (g p.1) p.2) := by
  have hμ : Measurable (localMaxwellian U) := by
    unfold localMaxwellian
    fun_prop
  change Measurable (fun p : ℝ × Vel =>
    Real.exp (2 * β * ‖p.2‖ ^ 2) * (Function.uncurry g p) ^ 2 /
      localMaxwellian U p.2)
  fun_prop

private lemma normHbeta_measurable {U : EulerState} {β : ℝ}
    {g : ℝ → Vel → ℝ} (hg : Measurable (Function.uncurry g)) :
    Measurable (fun z => normHbeta (localMaxwellian U) β (g z)) := by
  have hm := kineticDensity_measurable (U := U) (β := β) hg
  exact Real.continuous_sqrt.measurable.comp
    hm.stronglyMeasurable.integral_prod_right.measurable

private lemma kinetic_average {U : EulerState} (hU : U.IsPhysical)
    {β D : ℝ} {k : ℝ → ℝ} {g : ℝ → Vel → ℝ}
    (hk : Measurable k) (hk0 : ∀ z, 0 ≤ k z)
    (hki : Integrable k) (hkm : (∫ z : ℝ, k z) = 1)
    (hg : Measurable (Function.uncurry g))
    (hgi : ∀ z, Integrable (kineticDensity U β (g z)))
    (hgd : ∀ᵐ z : ℝ, normHbeta (localMaxwellian U) β (g z) ≤ D) :
    let a := fun z => normHbeta (localMaxwellian U) β (g z)
    let G := fun v => ∫ z : ℝ, k z * g z v
    Integrable (fun z => k z * a z) ∧
    (∀ᵐ v : Vel, Integrable (fun z => k z * g z v)) ∧
    Integrable (kineticDensity U β G) ∧
    normHbeta (localMaxwellian U) β G ≤ ∫ z : ℝ, k z * a z := by
  let a := fun z => normHbeta (localMaxwellian U) β (g z)
  let G := fun v => ∫ z : ℝ, k z * g z v
  let A := ∫ z : ℝ, k z * a z
  have ha : Measurable a := normHbeta_measurable hg
  have ha0 (z : ℝ) : 0 ≤ a z := Real.sqrt_nonneg _
  have hA : 0 ≤ A := integral_nonneg fun z => mul_nonneg (hk0 z) (ha0 z)
  have hai : Integrable (fun z => k z * a z) := by
    apply (hki.mul_const D).mono' (hk.mul ha).aestronglyMeasurable
    filter_upwards [hgd] with z hz
    change ‖k z * a z‖ ≤ k z * D
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hk0 z) (ha0 z))]
    exact mul_le_mul_of_nonneg_left hz (hk0 z)
  have hasq (z : ℝ) : a z ^ 2 = ∫ v : Vel, kineticDensity U β (g z) v :=
    Real.sq_sqrt (integral_nonneg (kineticDensity_nonneg hU β (g z)))
  have hG : Measurable G := by
    have h : Measurable (fun p : Vel × ℝ => k p.2 * g p.2 p.1) :=
      (hk.comp measurable_snd).mul (hg.comp measurable_swap)
    exact h.stronglyMeasurable.integral_prod_right.measurable
  have hDG : Measurable (kineticDensity U β G) := by
    have hμ : Measurable (localMaxwellian U) := by
      unfold localMaxwellian
      fun_prop
    unfold kineticDensity
    fun_prop
  have haux (r : ℝ) (hr : 0 < r) :
      (∀ᵐ v : Vel, Integrable (fun z => k z * g z v)) ∧
      Integrable (kineticDensity U β G) ∧
      normHbeta (localMaxwellian U) β G ^ 2 ≤ (A + r) * A := by
    let P := fun z => k z * (a z + r)
    let H := fun z v => k z / (a z + r) * kineticDensity U β (g z) v
    have har (z : ℝ) : 0 < a z + r := add_pos_of_nonneg_of_pos (ha0 z) hr
    have hP0 (z : ℝ) : 0 ≤ P z := mul_nonneg (hk0 z) (har z).le
    have hPi : Integrable P := by
      unfold P
      simp_rw [mul_add]
      exact hai.add (hki.mul_const r)
    have hPm : (∫ z : ℝ, P z) = A + r := by
      unfold P
      simp_rw [mul_add]
      rw [integral_add hai (hki.mul_const r), integral_mul_const, hkm, one_mul]
    have hPp : 0 < ∫ z : ℝ, P z := by
      rw [hPm]
      positivity
    have hH0 (z : ℝ) (v : Vel) : 0 ≤ H z v :=
      mul_nonneg (div_nonneg (hk0 z) (har z).le)
        (kineticDensity_nonneg hU β (g z) v)
    have hHm : Measurable (Function.uncurry H) := by
      exact ((hk.comp measurable_fst).div
        ((ha.comp measurable_fst).add measurable_const)).mul
          (kineticDensity_measurable hg)
    have hHi (z : ℝ) : Integrable (H z) :=
      (hgi z).const_mul (k z / (a z + r))
    have hHz (z : ℝ) : (∫ v : Vel, H z v) ≤ k z * a z := by
      unfold H
      rw [integral_const_mul, ← hasq]
      calc
        _ ≤ k z / (a z + r) * ((a z + r) * a z) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (hk0 z) (har z).le)
          nlinarith [mul_nonneg hr.le (ha0 z)]
        _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ (har z).ne']
    have hHint : Integrable (Function.uncurry H)
        ((volume : Measure ℝ).prod (volume : Measure Vel)) := by
      apply (integrable_prod_iff hHm.aestronglyMeasurable).mpr
      constructor
      · exact Filter.Eventually.of_forall hHi
      · change Integrable (fun z => ∫ v : Vel, ‖H z v‖)
        simp_rw [Real.norm_eq_abs, fun z v => abs_of_nonneg (hH0 z v)]
        apply hai.mono'
          hHm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        filter_upwards with z
        change ‖∫ v : Vel, H z v‖ ≤ k z * a z
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hH0 z))]
        exact hHz z
    obtain ⟨hHv, hV⟩ :=
      (integrable_prod_iff' hHm.aestronglyMeasurable).mp hHint
    change Integrable (fun v => ∫ z : ℝ, ‖H z v‖) at hV
    simp_rw [Real.norm_eq_abs, fun z v => abs_of_nonneg (hH0 z v)] at hV
    have hpoint : ∀ᵐ v : Vel,
        Integrable (fun z => k z * g z v) ∧
        kineticDensity U β G v ≤ (A + r) * ∫ z : ℝ, H z v := by
      filter_upwards [hHv] with v hv
      let w := Real.exp (2 * β * ‖v‖ ^ 2) / localMaxwellian U v
      have hw : 0 < w := div_pos (Real.exp_pos _) (localMaxwellian_pos hU v)
      have hf : Measurable (fun z => k z * g z v) :=
        hk.mul (hg.comp (measurable_id.prodMk measurable_const))
      have he (z : ℝ) : w * (k z * g z v) ^ 2 = P z * H z v := by
        have hc : (a z + r) * (k z / (a z + r)) = k z :=
          mul_div_cancel₀ _ (har z).ne'
        calc
          _ = k z * k z * kineticDensity U β (g z) v := by
            unfold w kineticDensity
            ring
          _ = _ := by
            unfold P H
            rw [← mul_assoc, mul_assoc (k z) (a z + r), hc]
      obtain ⟨hfi, hsq⟩ := weighted_square_integral hw hf hPi hv hP0
        (fun z => hH0 z v) he hPp
      refine ⟨hfi, ?_⟩
      rw [hPm] at hsq
      calc
        _ = w * (∫ z : ℝ, k z * g z v) ^ 2 := by
          unfold kineticDensity w G
          ring
        _ ≤ _ := hsq
    have hDi : Integrable (kineticDensity U β G) := by
      apply (hV.const_mul (A + r)).mono' hDG.aestronglyMeasurable
      filter_upwards [hpoint] with v hv
      change ‖kineticDensity U β G v‖ ≤ _
      rw [Real.norm_eq_abs, abs_of_nonneg (kineticDensity_nonneg hU β G v)]
      exact hv.2
    refine ⟨hpoint.mono (fun _ h => h.1), hDi, ?_⟩
    change (Real.sqrt (∫ v : Vel, kineticDensity U β G v)) ^ 2 ≤ _
    rw [Real.sq_sqrt (integral_nonneg (kineticDensity_nonneg hU β G))]
    calc
      _ ≤ ∫ v : Vel, (A + r) * ∫ z : ℝ, H z v :=
        integral_mono_ae hDi (hV.const_mul _)
          (hpoint.mono (fun _ h => h.2))
      _ = (A + r) * ∫ z : ℝ, ∫ v : Vel, H z v := by
        rw [integral_const_mul, integral_integral_swap hHint]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact integral_mono hHint.integral_prod_left hai hHz
  obtain ⟨hfi, hDi, _⟩ := haux 1 zero_lt_one
  refine ⟨hai, hfi, hDi, ?_⟩
  change normHbeta (localMaxwellian U) β G ≤ A
  by_contra! hlt
  have hr := sub_pos.mpr hlt
  have hs := (haux _ hr).2.2
  nlinarith only [hs, mul_pos (lt_of_le_of_lt hA hlt) hr]

private lemma kinetic_partition_bound {μ : Vel → ℝ} {β : ℝ}
    {F : ℝ → Vel → ℝ} (hfin : kineticTV μ β F Set.univ ≠ ⊤)
    (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
    (∑ i : Fin n, normHbeta μ β
      (fun v => F (p i.succ) v - F (p i.castSucc) v)) ≤
        (kineticTV μ β F Set.univ).toReal := by
  apply (ENNReal.ofReal_le_iff_le_toReal hfin).mp
  have hnn (i : Fin n) (_ : i ∈ Finset.univ) :
      0 ≤ normHbeta μ β (fun v => F (p i.succ) v - F (p i.castSucc) v) :=
    Real.sqrt_nonneg _
  rw [ENNReal.ofReal_sum_of_nonneg hnn]
  unfold kineticTV
  exact le_iSup_of_le n (le_iSup_of_le p
    (le_iSup_of_le hp (le_iSup_of_le (fun _ => Set.mem_univ _) le_rfl)))

private lemma kinetic_pair_bound {μ : Vel → ℝ} {β : ℝ}
    {F : ℝ → Vel → ℝ} (hfin : kineticTV μ β F Set.univ ≠ ⊤)
    (x y : ℝ) :
    normHbeta μ β (fun v => F x v - F y v) ≤
      (kineticTV μ β F Set.univ).toReal := by
  have ordered (a b : ℝ) (hab : a ≤ b) :
      normHbeta μ β (fun v => F b v - F a v) ≤
        (kineticTV μ β F Set.univ).toReal := by
    let p : Fin 2 → ℝ := ![a, b]
    have hp : Monotone p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [p]
    simpa [p, Fin.sum_univ_one] using kinetic_partition_bound hfin 1 p hp
  rcases le_total y x with h | h
  · exact ordered y x h
  · have he : normHbeta μ β (fun v => F x v - F y v) =
        normHbeta μ β (fun v => F y v - F x v) := by
      unfold normHbeta
      congr 1
      apply integral_congr_ae
      filter_upwards with v
      simp only [sub_sq_comm (F x v) (F y v)]
    rw [he]
    exact ordered x y h

private lemma kinetic_convolution_variation {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ ϱ δ : ℝ}
    (hℓ : 0 < ℓ) (hϱ : 0 < ϱ) (hδ : 0 < δ)
    {F : ℝ → Vel → ℝ} (hm : Measurable (Function.uncurry F))
    (hs : HasSmallKineticData (localMaxwellian U) (3 * ϱ / 2) F δ) :
    HasSmallKineticData (localMaxwellian U) (3 * ϱ / 2)
      (kineticConv1D φ ℓ F) δ := by
  let μ := localMaxwellian U
  let β := 3 * ϱ / 2
  let G := kineticConv1D φ ℓ F
  let k := fun z : ℝ => scaledMollifier φ ℓ (0 - z)
  let a := fun x => normHbeta μ β (fun v => F x v - μ v)
  let A := (eLpNorm a ⊤ volume).toReal
  let V := (kineticTV μ β F Set.univ).toReal
  obtain ⟨hF, hdiff, hfin, htv, hsize⟩ := hs
  have hk : Measurable k :=
    (mollifier_measurable hφ ℓ).comp (measurable_const.sub measurable_id)
  have hk0 (z : ℝ) : 0 ≤ k z := mollifier_nonneg hφ hℓ _
  have hkm : (∫ z : ℝ, k z) = 1 := mollifier_mass hφ hℓ 0
  have hki : Integrable k := by
    by_contra hn
    rw [integral_undef hn] at hkm
    exact zero_ne_one hkm
  have hμ : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have htrans (x : ℝ) :
      Measurable (fun p : ℝ × Vel => F (x + p.1) p.2) :=
    hm.comp ((measurable_const.add measurable_fst).prodMk measurable_snd)
  have hrepr (x : ℝ) (v : Vel) :
      G x v = ∫ z : ℝ, k z * F (x + z) v := by
    let f := fun y : ℝ => scaledMollifier φ ℓ (x - y) * F y v
    have he := integral_add_left_eq_self (μ := (volume : Measure ℝ)) f x
    have hid (z : ℝ) : x - (x + z) = 0 - z := by ring
    change (∫ y : ℝ, f y) = _
    rw [← he]
    simp only [f, k, hid]
  have ha0 (x : ℝ) : 0 ≤ a x := Real.sqrt_nonneg _
  have ham : Measurable a :=
    normHbeta_measurable (U := U) (β := β)
      (g := fun x v => F x v - μ v) (hm.sub (hμ.comp measurable_snd))
  have ha : ∀ᵐ x : ℝ, a x ≤ A := by
    have he : ∀ᵐ x : ℝ, ‖a x‖ₑ ≤ eLpNorm a ⊤ volume := by
      rw [eLpNorm_exponent_top ham.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    filter_upwards [he] with x hx
    have ht := ENNReal.toReal_mono
      (show eLpNorm a ⊤ volume ≠ ⊤ from hfin) hx
    simpa [A, Real.norm_eq_abs, abs_of_nonneg (ha0 x)] using ht
  have hsingle (x : ℝ) :
      (∀ᵐ v : Vel, Integrable (fun z => k z * F (x + z) v)) ∧
      Integrable (kineticDensity U β (fun v => G x v - μ v)) ∧
      normHbeta μ β (fun v => G x v - μ v) ≤ A := by
    let g := fun (z : ℝ) (v : Vel) => F (x + z) v - μ v
    let H := fun v => ∫ z : ℝ, k z * g z v
    have hg : Measurable (Function.uncurry g) :=
      (htrans x).sub (hμ.comp measurable_snd)
    have hgd : ∀ᵐ z : ℝ, normHbeta μ β (g z) ≤ A :=
      (measurePreserving_add_left (volume : Measure ℝ) x).quasiMeasurePreserving.ae ha
    obtain ⟨hai, hgi, hHi, hHb⟩ :=
      kinetic_average hU hk hk0 hki hkm hg
        (β := β) (fun z => hF (x + z)) hgd
    have hEq : ∀ᵐ v : Vel,
        Integrable (fun z => k z * F (x + z) v) ∧ H v = G x v - μ v := by
      filter_upwards [hgi] with v hv
      have hid : (fun z => k z * F (x + z) v) =
          (fun z => k z * g z v) + (fun z => k z * μ v) := by
        funext z
        simp only [Pi.add_apply, g]
        ring
      have hfi : Integrable (fun z => k z * F (x + z) v) := by
        rw [hid]
        exact hv.add (hki.mul_const _)
      refine ⟨hfi, ?_⟩
      rw [hrepr]
      unfold H g
      simp_rw [mul_sub]
      rw [integral_sub hfi (hki.mul_const _), integral_mul_const, hkm, one_mul]
    have hcongr : kineticDensity U β H =ᵐ[volume]
        kineticDensity U β (fun v => G x v - μ v) := by
      filter_upwards [hEq] with v hv
      simp only [kineticDensity, hv.2]
    refine ⟨hEq.mono (fun _ h => h.1), hHi.congr hcongr, ?_⟩
    have hnorm : normHbeta μ β (fun v => G x v - μ v) =
        normHbeta μ β H :=
      congrArg Real.sqrt (integral_congr_ae hcongr.symm)
    rw [hnorm]
    apply hHb.trans
    calc
      _ ≤ ∫ z : ℝ, k z * A := by
        apply integral_mono_ae hai (hki.mul_const A)
        filter_upwards [hgd] with z hz
        exact mul_le_mul_of_nonneg_left hz (hk0 z)
      _ = _ := by rw [integral_mul_const, hkm, one_mul]
  let d := fun (x y z : ℝ) =>
    normHbeta μ β (fun v => F (x + z) v - F (y + z) v)
  have hpair (x y : ℝ) :
      Integrable (fun z => k z * d x y z) ∧
      Integrable (kineticDensity U β (fun v => G x v - G y v)) ∧
      normHbeta μ β (fun v => G x v - G y v) ≤
        ∫ z : ℝ, k z * d x y z := by
    let g := fun (z : ℝ) (v : Vel) => F (x + z) v - F (y + z) v
    let H := fun v => ∫ z : ℝ, k z * g z v
    have hg : Measurable (Function.uncurry g) :=
      (htrans x).sub (htrans y)
    have hgd : ∀ᵐ z : ℝ, normHbeta μ β (g z) ≤ V :=
      Filter.Eventually.of_forall fun z =>
        kinetic_pair_bound htv (x + z) (y + z)
    obtain ⟨hai, _, hHi, hHb⟩ :=
      kinetic_average hU hk hk0 hki hkm hg
        (β := β) (fun z => hdiff (x + z) (y + z)) hgd
    have hEq : ∀ᵐ v : Vel, H v = G x v - G y v := by
      filter_upwards [(hsingle x).1, (hsingle y).1] with v hx hy
      rw [hrepr, hrepr]
      unfold H g
      simp_rw [mul_sub]
      rw [integral_sub hx hy]
    have hcongr : kineticDensity U β H =ᵐ[volume]
        kineticDensity U β (fun v => G x v - G y v) := by
      filter_upwards [hEq] with v hv
      simp only [kineticDensity, hv]
    refine ⟨hai, hHi.congr hcongr, ?_⟩
    have hnorm : normHbeta μ β (fun v => G x v - G y v) =
        normHbeta μ β H :=
      congrArg Real.sqrt (integral_congr_ae hcongr.symm)
    rw [hnorm]
    exact hHb
  have hGm : Measurable (Function.uncurry G) :=
    kinetic_convolution_measurable hφ hm
  have hGnorm : Measurable (fun x => normHbeta μ β (fun v => G x v - μ v)) :=
    normHbeta_measurable (U := U) (β := β)
      (g := fun x v => G x v - μ v) (hGm.sub (hμ.comp measurable_snd))
  have hsup : eLpNorm (fun x => normHbeta μ β (fun v => G x v - μ v))
      ⊤ volume ≤ ENNReal.ofReal A := by
    rw [eLpNorm_exponent_top hGnorm.aestronglyMeasurable]
    apply eLpNormEssSup_le_of_ae_bound
    filter_upwards with x
    change ‖normHbeta μ β (fun v => G x v - μ v)‖ ≤ A
    have hn : 0 ≤ normHbeta μ β (fun v => G x v - μ v) := Real.sqrt_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact (hsingle x).2.2
  have hvar : kineticTV μ β G Set.univ ≤ ENNReal.ofReal V := by
    unfold kineticTV
    refine iSup_le fun n => iSup_le fun p => iSup_le fun hp =>
      iSup_le fun _ => ?_
    let b := fun (i : Fin n) (z : ℝ) =>
      k z * d (p i.succ) (p i.castSucc) z
    have hbi (i : Fin n) : Integrable (b i) :=
      (hpair (p i.succ) (p i.castSucc)).1
    have hsum (z : ℝ) : (∑ i : Fin n, b i z) ≤ k z * V := by
      let pz := fun i => p i + z
      have hpz : Monotone pz := fun _ _ hij => add_le_add_left (hp hij) z
      have ht := kinetic_partition_bound htv n pz hpz
      unfold b
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ht (hk0 z)
    have hnn (i : Fin n) (_ : i ∈ Finset.univ) :
        0 ≤ normHbeta μ β (fun v => G (p i.succ) v - G (p i.castSucc) v) :=
      Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ ∑ i : Fin n, ∫ z : ℝ, b i z :=
        Finset.sum_le_sum fun i _ => (hpair (p i.succ) (p i.castSucc)).2.2
      _ = ∫ z : ℝ, ∑ i : Fin n, b i z :=
        (integral_finsetSum Finset.univ (fun i _ => hbi i)).symm
      _ ≤ ∫ z : ℝ, k z * V :=
        integral_mono (integrable_finsetSum _ (fun i _ => hbi i))
          (hki.mul_const V) hsum
      _ = V := by rw [integral_mul_const, hkm, one_mul]
  refine ⟨fun x => (hsingle x).2.1, fun x y => (hpair x y).2.1,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsup,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvar, ?_⟩
  have hsup' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
  have hvar' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvar
  rw [ENNReal.toReal_ofReal (show 0 ≤ A from ENNReal.toReal_nonneg)] at hsup'
  rw [ENNReal.toReal_ofReal (show 0 ≤ V from ENNReal.toReal_nonneg)] at hvar'
  exact (add_le_add hsup' hvar').trans hsize

private lemma convolution_preparation {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {q ϱ : ℝ}
    (hϱ : 0 < ϱ) (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let μ := localMaxwellian U
    (∀ {U0 : ℝ → EulerState} {R ℓ : ℝ}, 0 < R → 0 < ℓ →
      (∀ x, R < |x| → U0 x = U) →
      ∀ x, R + ℓ < |x| → eulerConv1D φ ℓ U0 x = U) ∧
    (∀ {F0 : ℝ → Vel → ℝ} {R ℓ δ : ℝ}, 0 < R → 0 < ℓ → ℓ ≤ 1 → 0 < δ →
      Measurable (Function.uncurry F0) →
      (∀ x, IsTransverselyEven (F0 x)) →
      (∀ x v, 0 ≤ F0 x v) →
      (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
      HasSmallKineticData μ (3 * ϱ / 2) F0 δ →
      (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ δ) →
      let f := kineticConv1D φ ℓ F0
      Measurable (Function.uncurry f) ∧
      (∀ x, IsTransverselyEven (f x)) ∧
      (∀ x v, 0 ≤ f x v) ∧
      (∀ᵐ p : ℝ × Vel, R + ℓ < |p.1| → f p.1 p.2 = μ p.2) ∧
      HasSmallKineticData μ (3 * ϱ / 2) f δ ∧
      (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |f p.1 p.2 - μ p.2| ≤ δ)) := by
  constructor
  · intro U0 R ℓ hR hℓ hs x hx
    have heq (w : EulerState → ℝ) :
        conv1D φ ℓ (fun y => w (U0 y)) x = w U := by
      apply exterior_convolution_eq hφ hℓ _ hx (mollifier_mass hφ hℓ x)
      intro y hy
      rw [hs y hy]
    exact EulerState.ext (heq EulerState.ρ) (heq EulerState.m) (heq EulerState.E)
  · intro F0 R ℓ δ hR hℓ hℓ1 hδ hm he hn hs hsmall hw
    refine ⟨kinetic_convolution_measurable hφ hm,
      kinetic_convolution_even he, kinetic_convolution_nonneg hφ hℓ hn, ?_,
      kinetic_convolution_variation hU hφ hℓ hϱ hδ hm hsmall,
      kinetic_convolution_weight hφ hℓ hδ hm hw⟩
    exact Filter.Eventually.of_forall fun p hx =>
      exterior_convolution_eq hφ hℓ (fun y hy => hs y hy p.2) hx
        (mollifier_mass hφ hℓ p.1)

private lemma whole_line_parameters {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hϱ4 : 4 * ϱ < 1 / (4 * U.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * U.temp)))
    (ck : CK2026WholeLine U φ ℓ0 ϱ) :
    let μ := localMaxwellian U
    let q := 1 / (4 * U.temp) + β
    ∃ d > 0, ∃ A > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ d →
      (∀ {U0 : ℝ → EulerState} {R ε ℓ : ℝ},
        0 < R → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        (∀ x, R < |x| → U0 x = U) →
        HasSmallBV U U0 δ →
        LineReady U q ε (R + ℓ) (A * δ) (ck.boltzPrepared ε ℓ U0)) ∧
      (∀ {F0 : ℝ → Vel → ℝ} {R ε ℓ : ℝ},
        0 < R → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
        Measurable (Function.uncurry F0) →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
        HasSmallKineticData μ (3 * ϱ / 2) F0 δ →
        (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ δ) →
        LineReady U q ε (R + ℓ) (A * δ)
          (ck.boltzNonEq ε (if ℓ = 0 then F0 else kineticConv1D φ ℓ F0))) := by
  obtain ⟨hq1, hq2⟩ := bridge_q_range hU hβ1 hβ2
  let q := 1 / (4 * U.temp) + β
  let μ := localMaxwellian U
  have hβu := lt_of_lt_of_le hβ2 (min_le_right _ _)
  let β' := (β + 1 / (4 * U.temp)) / 2
  have hβ' : β < β' := by unfold β'; linarith
  have hβ'p := hβ1.trans hβ'
  have hβ'u : β' < 1 / (4 * U.temp) := by unfold β'; linarith
  obtain ⟨D, hD, hw⟩ := prepared_weight hU hβ1 hβ'
  obtain ⟨d₁, hd₁, A₁, hA₁, hnoneq⟩ :=
    prop_noneq_gauss hU hφ hℓ0 hℓ01 hϱ hϱ4 hq1 hq2 ck
  obtain ⟨hprep, hprepCK⟩ := ck.hδCK_prepared hβ'p hβ'u
  have hCp := ck.hCβ1_prepared hβ'p hβ'u
  obtain ⟨hsupp, hconv⟩ := convolution_preparation hU hφ hϱ hq1 hq2
  let d := min d₁ (ck.δCK_prepared β')
  let A := max (D * ck.Cβ1_prepared β') (2 * A₁)
  have hd : 0 < d := lt_min hd₁ hprep
  have hA : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨d, hd, A, hA, ?_⟩
  intro δ hδ hδd
  have hδ₁ : δ ≤ d₁ := hδd.trans (min_le_left _ _)
  have hδp : δ ≤ ck.δCK_prepared β' := hδd.trans (min_le_right _ _)
  have hδCK := hδp.trans hprepCK
  constructor
  · intro U0 R ε ℓ hR hε hε1 hℓ hℓ1 hs hsmall
    have hℓp : 0 < ℓ := lt_of_lt_of_le (mul_pos hℓ0 hε) hℓ
    have hsmall' : HasSmallBV U U0 (ck.δCK_prepared β') :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hδp⟩
    have hp := fun (T : ℝ) (hT : 0 < T) =>
      ck.thm10_3_prepared hβ'p hβ'u hε hε1 hℓ hℓ1 hsmall' hT
    obtain ⟨hmeas, _, h0, heven, hbound, _⟩ := hp 1 zero_lt_one
    refine ⟨hmeas, fun T hT => (hp T hT).2.1, heven, ?_, ?_⟩
    · exact Filter.Eventually.of_forall fun p hx => by
        rw [h0, hsupp hR hℓp hs p.1 hx]
    · intro t ht
      filter_upwards [hbound t ht] with p hpb
      calc
        _ ≤ (D * (Real.exp (β' * ‖p.2‖ ^ 2) / Real.sqrt (μ p.2))) *
            |ck.boltzPrepared ε ℓ U0 t p.1 p.2 - μ p.2| :=
          mul_le_mul_of_nonneg_right (hw p.2) (abs_nonneg _)
        _ ≤ D * (ck.Cβ1_prepared β' * smallBVNorm U U0) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hpb hD.le
        _ ≤ D * (ck.Cβ1_prepared β' * δ) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsmall.2.2 hCp.le) hD.le
        _ ≤ A * δ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le
  · intro F0 R ε ℓ hR hε hε1 hℓ hℓ1 hm hev hn hs hsmall hweight
    let f := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
    have hf : Measurable (Function.uncurry f) ∧
        (∀ x, IsTransverselyEven (f x)) ∧
        (∀ x v, 0 ≤ f x v) ∧
        (∀ᵐ p : ℝ × Vel, R + ℓ < |p.1| → f p.1 p.2 = μ p.2) ∧
        HasSmallKineticData μ (3 * ϱ / 2) f δ ∧
        (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |f p.1 p.2 - μ p.2| ≤ δ) := by
      by_cases hz : ℓ = 0
      · simp only [f, if_pos hz, hz, add_zero]
        exact ⟨hm, hev, hn, Filter.Eventually.of_forall fun p hp => hs _ hp _,
          hsmall, hweight⟩
      · simp only [f, if_neg hz]
        exact hconv hR (lt_of_le_of_ne hℓ (Ne.symm hz)) hℓ1 hδ
          hm hev hn hs hsmall hweight
    obtain ⟨hfm, hfe, hfn, hfs, hfsmall, hfw⟩ := hf
    obtain ⟨hmeas, hmild, h0, heven, _⟩ :=
      ck.thm2_1_mild hε hε1 hδ.le hδCK hfm hfe hfn hfsmall
    have hgauss := (hnoneq hε hε1 hδ.le hδ₁ hδ.le hδ₁
      hfm hfe hfn hfsmall hfw).1
    refine ⟨hmeas, hmild, heven, ?_, ?_⟩
    · filter_upwards [hfs] with p hp
      intro hx
      exact (h0 _ _).trans (hp hx)
    · intro t ht
      filter_upwards [hgauss t ht] with p hp
      apply hp.trans
      calc
        A₁ * (δ + δ) = 2 * A₁ * δ := by ring
        _ ≤ A * δ := mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le

private lemma mild_clamp {F : ℝ → ℝ → Vel → ℝ} {ε T : ℝ}
    (hm : IsMildSolOn ε 0 T F) :
    IsMildSolOn ε 0 T (fun t x v => F (max t 0) x v) := by
  constructor
  · intro t ht
    simpa only [max_eq_left ht.1] using hm.1 t ht
  · intro t ht
    filter_upwards [hm.2 t ht] with p hp
    have he :
        (∫ s in (0 : ℝ)..t,
          boltzmannQ (F (max s 0) (p.1 - (t - s) * p.2 0))
            (F (max s 0) (p.1 - (t - s) * p.2 0)) p.2) =
        (∫ s in (0 : ℝ)..t,
          boltzmannQ (F s (p.1 - (t - s) * p.2 0))
            (F s (p.1 - (t - s) * p.2 0)) p.2) := by
      apply intervalIntegral.integral_congr
      intro s hs
      have hs' : 0 ≤ s := (Set.uIcc_of_le ht.1 ▸ hs : s ∈ Set.Icc 0 t).1
      simp only [max_eq_left hs']
    simp only [max_eq_left ht.1, max_self, he]
    exact hp

private def UnitSegment (U : EulerState) (q ε T b : ℝ) (M : ℕ)
    (f : ℝ → Vel → ℝ) (G : ℝ → ℝ → Vel → ℝ) : Prop :=
  JointMeas G ∧ IsMildSolOn ε 0 T G ∧ GaussianBound U q T b G ∧
  (∀ t ≥ 0, ∀ x, IsTransverselyEven (G t x)) ∧
  (∀ x, |x| ≤ (M : ℝ) - 1 → ∀ v, G 0 x v = f x v)

private lemma unit_conv_periodic {φ : ℝ → ℝ} {ℓ : ℝ} {f : ℝ → ℝ}
    (hp : IsPeriodic1D 1 f) :
    IsPeriodic1D 1 (conv1D φ ℓ f) := by
  intro x
  let g := fun y : ℝ => scaledMollifier φ ℓ (x + 1 - y) * f y
  change (∫ y : ℝ, g y) = ∫ y : ℝ, scaledMollifier φ ℓ (x - y) * f y
  rw [← integral_add_left_eq_self (μ := (volume : Measure ℝ)) g 1]
  apply integral_congr_ae
  filter_upwards with y
  change scaledMollifier φ ℓ (x + 1 - (1 + y)) * f (1 + y) = _
  rw [add_comm (1 : ℝ) y, hp y, show x + 1 - (y + 1) = x - y by ring]

private lemma unit_prepared_periodic {φ : ℝ → ℝ} {ℓ : ℝ}
    {U0 : ℝ → EulerState} (hp : IsPeriodic1D 1 U0) :
    IsPeriodic1D 1 (fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v) := by
  intro x
  have hc (w : EulerState → ℝ) :
      conv1D φ ℓ (fun y => w (U0 y)) (x + 1) =
        conv1D φ ℓ (fun y => w (U0 y)) x := by
    apply unit_conv_periodic
    intro y
    exact congrArg w (hp y)
  have he : eulerConv1D φ ℓ U0 (x + 1) = eulerConv1D φ ℓ U0 x :=
    EulerState.ext (hc EulerState.ρ) (hc EulerState.m) (hc EulerState.E)
  exact congrArg localMaxwellian he

private lemma unit_kinetic_periodic {φ : ℝ → ℝ} {ℓ : ℝ}
    {F : ℝ → Vel → ℝ} (hp : IsPeriodic1D 1 F) :
    IsPeriodic1D 1 (if ℓ = 0 then F else kineticConv1D φ ℓ F) := by
  split
  · exact hp
  · intro x
    funext v
    unfold kineticConv1D
    apply unit_conv_periodic
    intro y
    exact congrFun (hp y) v

private lemma unit_ae_set {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) :
    ∃ s : Set (ℝ × Vel), MeasurableSet s ∧
      (∀ᵐ p : ℝ × Vel, p ∈ s) ∧ ∀ p ∈ s, P p := by
  let N := {p : ℝ × Vel | ¬ P p}
  have hN : volume N = 0 := h
  refine ⟨(toMeasurable volume N)ᶜ, (measurableSet_toMeasurable _ _).compl,
    ?_, ?_⟩
  · rw [ae_iff]
    simpa only [Set.mem_compl_iff, not_not, Set.setOf_mem_eq,
      measure_toMeasurable] using hN
  · intro p hp
    by_contra hn
    exact hp (subset_toMeasurable volume N (show p ∈ N from hn))

private lemma unit_translate_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (a : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 + a, p.2) := by
  obtain ⟨s, hs, ha, hsub⟩ := unit_ae_set h
  have hm : Measurable (fun p : ℝ × Vel => (p.1 + a, p.2)) := by
    fun_prop
  have hv : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, (x, v) ∈ s :=
    Measure.ae_ae_of_ae_prod ha
  have hh : ∀ᵐ p : ℝ × Vel, (p.1 + a, p.2) ∈ s := by
    apply (Measure.ae_prod_iff_ae_ae (hm hs)).mpr
    exact (measurePreserving_add_right (volume : Measure ℝ)
      a).quasiMeasurePreserving.ae hv
  filter_upwards [hh] with p hp
  exact hsub _ hp

private lemma unit_back_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (a : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - a * p.2 0, p.2) := by
  obtain ⟨s, hs, ha, hsub⟩ := unit_ae_set h
  have hh := band_shift_ae (P := fun p => p ∈ s) hs ha a
  filter_upwards [hh] with p hp
  exact hsub _ hp

private lemma unit_periodic_ae {P : ℝ → Vel → Prop}
    (hp : ∀ x v, P (x + 1) v ↔ P x v)
    (h : ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (0 : ℝ) 1 → P p.1 p.2) :
    ∀ᵐ p : ℝ × Vel, P p.1 p.2 := by
  have hall : ∀ k : ℤ, ∀ᵐ p : ℝ × Vel,
      p.1 - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 → P (p.1 - k) p.2 := by
    intro k
    simpa only [sub_eq_add_neg] using unit_translate_ae h (-(k : ℝ))
  filter_upwards [ae_all_iff.mpr hall] with p hpp
  have hper : Function.Periodic (fun x => P x p.2) 1 :=
    fun x => propext (hp x p.2)
  have he : P (p.1 - (⌊p.1⌋ : ℝ)) p.2 = P p.1 p.2 := by
    simpa only [zsmul_eq_mul, mul_one] using
      hper.sub_zsmul_eq (x := p.1) ⌊p.1⌋
  rw [← he]
  exact hpp ⌊p.1⌋ ⟨by linarith [Int.floor_le p.1],
    by linarith [Int.lt_floor_add_one p.1]⟩

private lemma unit_shift_mild {T ε : ℝ} {G : ℝ → ℝ → Vel → ℝ}
    (hs : IsMildSolOn ε 0 T G) :
    IsMildSolOn ε 0 T (fun t x => G t (x + 1)) := by
  constructor
  · intro t ht
    exact unit_translate_ae (hs.1 t ht) 1
  · intro t ht
    filter_upwards [unit_translate_ae (hs.2 t ht) 1] with p hp
    have he (a b : ℝ) : a + 1 - b = a - b + 1 := by ring
    simp only [he] at hp
    exact hp

private lemma unit_shift_comparison {U : EulerState} (hU : U.IsPhysical)
    {q l b g T ε : ℝ} {N : ℕ}
    (hl : 0 < l) (hg : 0 < g)
    (hcone : InteriorEstimate U q l b)
    (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hN : (l + 2 * g / (nuLowerConst U / 2)) * T +
      2 / (nuLowerConst U / 2) + 5 ≤ (N : ℝ))
    {f : ℝ → Vel → ℝ} {G : ℝ → ℝ → Vel → ℝ}
    (hp : IsPeriodic1D 1 f) (hs : UnitSegment U q ε T b N f G) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 2 →
      weightQ q U.bulkVel p.2 * |G t (p.1 + 1) p.2 - G t p.1 p.2| ≤
        4 * b * Real.exp (-((g * T + 1) / ε)) := by
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  change (l + 2 * g / κ) * T + 2 / κ + 5 ≤ (N : ℝ) at hN
  have hN' : 0 < (N : ℝ) - 2 := by
    have h₁ : 0 < (l + 2 * g / κ) * T := by positivity
    have h₂ : 0 < (2 : ℝ) / κ := by positivity
    linarith
  obtain ⟨hm, hsol, hb, _, h0⟩ := hs
  let H := fun t x => G t (x + 1)
  have hHm : JointMeas H := by
    have hh : Measurable (fun p : ℝ × ℝ × Vel =>
        (p.1, p.2.1 + 1, p.2.2)) := by fun_prop
    exact hm.comp hh
  have hHs : IsMildSolOn ε 0 T H := unit_shift_mild hsol
  have hHb : GaussianBound U q T b H := by
    intro t ht
    exact unit_translate_ae (hb t ht) 1
  have hmatch : ∀ᵐ p : ℝ × Vel, |p.1| ≤ (N : ℝ) - 2 →
      H 0 p.1 p.2 = G 0 p.1 p.2 := by
    filter_upwards with p
    intro hx
    have hx' : |p.1 + 1| ≤ (N : ℝ) - 1 := by
      have hh := abs_add_le p.1 1
      rw [abs_one] at hh
      linarith
    unfold H
    rw [h0 _ hx', h0 _ (by linarith : |p.1| ≤ (N : ℝ) - 1), hp p.1]
  have hcmp := hcone hT hN' hε hε1 hHm hm hHs hsol hmatch hHb hb
  intro t ht
  filter_upwards [hcmp t ht] with p hpp
  intro hx
  have hmargin : g * T + 1 ≤ intConeWeight κ ((N : ℝ) - 2) l t p.1 := by
    have hlt := mul_le_mul_of_nonneg_left ht.2 hl.le
    have hdiv : 2 * g / κ * T + 2 / κ ≤
        (N : ℝ) - 2 - l * t - |p.1| := by
      rw [add_mul] at hN
      linarith
    have he : κ * (2 * g / κ * T + 2 / κ) = 2 * g * T + 2 := by
      field_simp
      <;> ring
    unfold intConeWeight
    calc
      _ ≤ 2 * g * T + 2 := by nlinarith
      _ = _ := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (hdiv.trans (le_max_left _ _)) hκ.le
  have hexp := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right hmargin hε.le)
  rw [Real.exp_neg, ← div_eq_mul_inv]
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  rw [mul_comm]
  rw [mul_assoc] at hpp
  exact (mul_le_mul_of_nonneg_right hexp
    (mul_nonneg (Real.exp_pos _).le (abs_nonneg _))).trans hpp

private lemma unit_segment_parameters {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hϱ4 : 4 * ϱ < 1 / (4 * U.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * U.temp)))
    (ck : CK2026WholeLine U φ ℓ0 ϱ) {b : ℝ} (hb : 0 < b) :
    let μ := localMaxwellian U
    let q := 1 / (4 * U.temp) + β
    ∃ d > 0, ∀ {M : ℕ} {D T ε ℓ : ℝ},
      0 < D → D ≤ d → 32 * ((M : ℝ) + 1) * D ≤ d →
      0 < T → 0 < ε → ε ≤ 1 → ℓ ≤ 1 →
      (∀ {U0 : ℝ → EulerState}, ℓ0 * ε ≤ ℓ →
        IsPeriodic1D 1 U0 → HasSmallPeriodicBV U U0 1 D →
        UnitSegment U q ε T b M
          (fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v)
          (ck.boltzPrepared ε ℓ (truncEulerM M U U0))) ∧
      (∀ {F0 : ℝ → Vel → ℝ}, 0 ≤ ℓ →
        Measurable (Function.uncurry F0) → IsPeriodic1D 1 F0 →
        (∀ x, IsTransverselyEven (F0 x)) → (∀ x v, 0 ≤ F0 x v) →
        HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0 1 D →
        (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 *
          |F0 p.1 p.2 - μ p.2| ≤ D) →
        let H := truncKineticM M μ F0
        UnitSegment U q ε T b M
          (if ℓ = 0 then F0 else kineticConv1D φ ℓ F0)
          (ck.boltzNonEq ε (if ℓ = 0 then H else kineticConv1D φ ℓ H))) := by
  let μ := localMaxwellian U
  let q := 1 / (4 * U.temp) + β
  obtain ⟨d₀, hd₀, A, hA, hline⟩ :=
    whole_line_parameters hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck
  have hβu := lt_of_lt_of_le hβ2 (min_le_right _ _)
  obtain ⟨hdp, hdp'⟩ := ck.hδCK_prepared hβ1 hβu
  let d := min (min d₀ (b / A)) (ck.δCK_prepared β)
  have hd : 0 < d := lt_min (lt_min hd₀ (div_pos hb hA)) hdp
  have hd₁ : d ≤ d₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hd₂ : d ≤ b / A := (min_le_left _ _).trans (min_le_right _ _)
  have hd₃ : d ≤ ck.δCK_prepared β := min_le_right _ _
  have hdCK := hd₃.trans hdp'
  have hAb : A * d ≤ b := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hd₂
  obtain ⟨hla, hlb⟩ := hline hd hd₁
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  refine ⟨d, hd, ?_⟩
  intro M D T ε ℓ hD hDd hsize hT hε hε1 hℓ1
  let R := (M : ℝ) + 1
  have hR : 0 < R := by unfold R; positivity
  have hout (x : ℝ) (hx : R < |x|) :
      ¬ (-(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2) := by
    unfold R at hx
    intro h
    exact (not_le.mpr hx) (abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩)
  constructor
  · intro U0 hℓ hp hs
    let V := truncEulerM M U U0
    have hcut : HasSmallBV U V (32 * ((M : ℝ) + 1) * D) := by
      simpa only [V, add_zero] using unit_euler_cut hD.le hp hs M 0
    have hsmall : HasSmallBV U V d :=
      ⟨hcut.1, hcut.2.1, hcut.2.2.trans hsize⟩
    have hsmall' : HasSmallBV U V (ck.δCK_prepared β) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hd₃⟩
    have hsupp : ∀ x, R < |x| → V x = U := by
      intro x hx
      exact if_neg (hout x hx)
    obtain ⟨hm, hmild, heven, _, hbound⟩ :=
      hla hR hε hε1 hℓ hℓ1 hsupp hsmall
    have h0 := (ck.thm10_3_prepared hβ1 hβu hε hε1 hℓ hℓ1 hsmall' hT).2.2.1
    have hℓp := (mul_pos hℓ0 hε).trans_le hℓ
    refine ⟨hm, hmild T hT, ?_, heven, ?_⟩
    · intro t ht
      filter_upwards [hbound t ht.1] with p h
      exact h.trans hAb
    · intro x hx v
      rw [h0]
      exact congrArg (fun W => localMaxwellian W v)
        (truncation_prepared_trace hφ hℓp hℓ1 hx)
  · intro F0 hℓ hm hp hev hn hs hw
    let H := truncKineticM M μ F0
    have hcut := unit_kinetic_cut hU hD.le hm hp hs M
    have hsmall : HasSmallKineticData μ (3 * ϱ / 2) H d :=
      ⟨hcut.1, hcut.2.1, hcut.2.2.1, hcut.2.2.2.1,
        hcut.2.2.2.2.trans hsize⟩
    have hHm : Measurable (Function.uncurry H) := by
      have hset : MeasurableSet {p : ℝ × Vel |
          -(M : ℝ) - 1 / 2 ≤ p.1 ∧ p.1 < (M : ℝ) + 1 / 2} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      exact Measurable.ite hset hm (hμm.comp measurable_snd)
    have hHe (x : ℝ) : IsTransverselyEven (H x) := by
      by_cases hx : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      · have heq : H x = F0 x := by
          funext v
          exact if_pos hx
        rw [heq]
        exact hev x
      · have heq : H x = μ := by
          funext v
          exact if_neg hx
        rw [heq]
        exact localMaxwellian_isTransverselyEven U
    have hHn (x : ℝ) (v : Vel) : 0 ≤ H x v := by
      unfold H truncKineticM
      split
      · exact hn x v
      · exact (localMaxwellian_pos hU v).le
    have hHs (x : ℝ) (hx : R < |x|) (v : Vel) : H x v = μ v :=
      if_neg (hout x hx)
    have hHw : ∀ᵐ p : ℝ × Vel,
        weightQ q U.bulkVel p.2 * |H p.1 p.2 - μ p.2| ≤ d := by
      filter_upwards [hw] with p h
      unfold H truncKineticM
      split
      · exact h.trans hDd
      · simp only [sub_self, abs_zero, mul_zero]
        exact hd.le
    obtain ⟨hmeas, hmild, heven, _, hbound⟩ :=
      hlb hR hε hε1 hℓ hℓ1 hHm hHe hHn hHs hsmall hHw
    let K := if ℓ = 0 then H else kineticConv1D φ ℓ H
    have hK : Measurable (Function.uncurry K) ∧
        (∀ x, IsTransverselyEven (K x)) ∧
        (∀ x v, 0 ≤ K x v) ∧ HasSmallKineticData μ (3 * ϱ / 2) K d := by
      by_cases hz : ℓ = 0
      · simp only [K, if_pos hz]
        exact ⟨hHm, hHe, hHn, hsmall⟩
      · have hℓp := lt_of_le_of_ne hℓ (Ne.symm hz)
        simp only [K, if_neg hz]
        exact ⟨kinetic_convolution_measurable hφ hHm,
          kinetic_convolution_even hHe, kinetic_convolution_nonneg hφ hℓp hHn,
          kinetic_convolution_variation hU hφ hℓp hϱ hd hHm hsmall⟩
    have h0 := (ck.thm2_1_mild hε hε1 hd.le hdCK
      hK.1 hK.2.1 hK.2.2.1 hK.2.2.2).2.2.1
    refine ⟨hmeas, hmild T hT, ?_, heven, ?_⟩
    · intro t ht
      filter_upwards [hbound t ht.1] with p h
      exact h.trans hAb
    · intro x hx v
      exact (h0 x v).trans
        (truncation_kinetic_trace hφ hℓ hℓ1 hx v)

private abbrev UnitField := ℝ → ℝ → Vel → ℝ

private def UnitRegular (F : UnitField) : Prop :=
  JointMeas F ∧ IsSpatiallyPeriodic 1 F ∧
    ∀ t x, IsTransverselyEven (F t x)

private noncomputable def unitWeight (U : EulerState) (q g ε t : ℝ)
    (v : Vel) : ℝ :=
  Real.exp (-(g * t / ε)) * weightQ q U.bulkVel v

private lemma unitWeight_pos (U : EulerState) (q g ε t : ℝ) (v : Vel) :
    0 < unitWeight U q g ε t v :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

private def UnitClose (W : ℝ → Vel → ℝ) (T d : ℝ)
    (F G : UnitField) : Prop :=
  ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
    W t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ d

private lemma unit_triangle {w : ℝ} (hw : 0 ≤ w) (a b c : ℝ) :
    w * |a - c| ≤ w * |a - b| + w * |b - c| := by
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  simpa only [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)

private lemma unit_close_trans {W : ℝ → Vel → ℝ} {T d e : ℝ}
    {F G H : UnitField} (hw : ∀ t v, 0 < W t v)
    (h₁ : UnitClose W T d F G) (h₂ : UnitClose W T e G H) :
    UnitClose W T (d + e) F H := by
  intro t ht
  filter_upwards [h₁ t ht, h₂ t ht] with p hp hq
  exact (unit_triangle (hw t p.2).le _ (G t p.1 p.2) _).trans
    (add_le_add hp hq)

private lemma unit_close_symm {W : ℝ → Vel → ℝ} {T d : ℝ}
    {F G : UnitField} (h : UnitClose W T d F G) :
    UnitClose W T d G F := by
  intro t ht
  filter_upwards [h t ht] with p hp
  rw [abs_sub_comm]
  exact hp

private lemma unit_close_self {W : ℝ → Vel → ℝ} {T d : ℝ}
    (hd : 0 ≤ d) (F : UnitField) : UnitClose W T d F F := by
  intro t ht
  filter_upwards with p
  simpa only [sub_self, abs_zero, mul_zero] using hd

private lemma unit_close_gaussian {U : EulerState} {q g ε T d b : ℝ}
    (hg : 0 < g) (hε : 0 < ε) (hd : 0 ≤ d)
    {F G : UnitField}
    (hc : UnitClose (unitWeight U q g ε) T d F G)
    (hb : GaussianBound U q T b G) :
    GaussianBound U q T (d * Real.exp (g * T / ε) + b) F := by
  intro t ht
  filter_upwards [hc t ht, hb t ht] with p hp hq
  have hdiff : weightQ q U.bulkVel p.2 *
      |F t p.1 p.2 - G t p.1 p.2| ≤ d * Real.exp (g * T / ε) := by
    have hexp := Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht.2 hg.le) hε.le)
    apply le_trans _ (mul_le_mul_of_nonneg_left hexp hd)
    unfold unitWeight at hp
    rw [mul_assoc, Real.exp_neg] at hp
    rw [← div_le_iff₀ (Real.exp_pos _), div_eq_mul_inv, mul_comm]
    exact hp
  exact (unit_triangle (Real.exp_pos _).le _ (G t p.1 p.2) _).trans
    (add_le_add hdiff hq)

private noncomputable def unitWrap (G : UnitField) : UnitField :=
  fun t x v => G t (x - (⌊x⌋ : ℝ)) v

private lemma unit_wrap_periodic (G : UnitField) :
    IsSpatiallyPeriodic 1 (unitWrap G) := by
  intro t x v
  unfold unitWrap
  rw [Int.floor_add_one]
  push_cast
  rw [show x + 1 - ((⌊x⌋ : ℝ) + 1) = x - (⌊x⌋ : ℝ) by ring]

private lemma unit_wrap_cell (G : UnitField) (t x : ℝ)
    (hx : x ∈ Set.Ico (0 : ℝ) 1) (v : Vel) :
    unitWrap G t x v = G t x v := by
  have hf : ⌊x⌋ = (0 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    constructor
    · simpa using hx.1
    · simpa using hx.2
  simp only [unitWrap, hf, Int.cast_zero, sub_zero]

private lemma unit_wrap_regular {G : UnitField}
    (hm : JointMeas G) (he : ∀ t x, IsTransverselyEven (G t x)) :
    UnitRegular (unitWrap G) := by
  have hmono : Monotone (fun x : ℝ => (⌊x⌋ : ℝ)) := by
    intro x y hxy
    exact Int.cast_le.mpr (Int.floor_mono hxy)
  have hf : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    hmono.measurable
  have hh : Measurable (fun p : ℝ × ℝ × Vel =>
      (p.1, p.2.1 - (⌊p.2.1⌋ : ℝ), p.2.2)) :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub (hf.comp measurable_snd.fst)).prodMk
        measurable_snd.snd)
  exact ⟨hm.comp hh, unit_wrap_periodic G, fun t x => he t _⟩

private lemma unit_wrap_bound {U : EulerState} {q T b : ℝ}
    {G : UnitField} (hb : GaussianBound U q T b G) :
    GaussianBound U q T b (unitWrap G) := by
  intro t ht
  have hall : ∀ k : ℤ, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 *
        |G t (p.1 - k) p.2 - localMaxwellian U p.2| ≤ b := by
    intro k
    simpa only [sub_eq_add_neg] using unit_translate_ae (hb t ht) (-(k : ℝ))
  filter_upwards [ae_all_iff.mpr hall] with p hp
  exact hp ⌊p.1⌋

private lemma unit_wrap_trace {G : UnitField}
    (h0 : ∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ v, G 0 (x + 1) v = G 0 x v) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ v, unitWrap G 0 x v = G 0 x v := by
  intro x hx v
  rcases hx.2.eq_or_lt with h | h
  · subst x
    have hp := unit_wrap_periodic G 0 0 v
    have hc := unit_wrap_cell G 0 0 ⟨le_rfl, zero_lt_one⟩ v
    have hi := h0 0 ⟨by norm_num, le_rfl⟩ v
    rw [zero_add] at hp hi
    exact hp.trans (hc.trans hi.symm)
  · exact unit_wrap_cell G 0 x ⟨hx.1, h⟩ v

private lemma unit_wrap_near {W : ℝ → Vel → ℝ} {T e : ℝ}
    (he : 0 ≤ e) {G : UnitField}
    (hshift : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 2 →
      W t p.2 * |G t (p.1 + 1) p.2 - G t p.1 p.2| ≤ e) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Ico (-1 : ℝ) 2 →
      W t p.2 * |unitWrap G t p.1 p.2 - G t p.1 p.2| ≤ e := by
  intro t ht
  filter_upwards [hshift t ht, unit_translate_ae (hshift t ht) (-1)]
    with p hp hpm
  intro hx
  have hper := unit_wrap_periodic G
  by_cases hneg : p.1 < 0
  · have hc : p.1 + 1 ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by linarith [hx.1], by linarith⟩
    rw [← hper t p.1 p.2, unit_wrap_cell G t _ hc]
    exact hp (abs_le.mpr ⟨by linarith [hx.1], by linarith⟩)
  by_cases hlt : p.1 < 1
  · rw [unit_wrap_cell G t _ ⟨le_of_not_gt hneg, hlt⟩, sub_self,
      abs_zero, mul_zero]
    exact he
  · have hc : p.1 + -1 ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [hx.2]⟩
    have heq : p.1 + -1 + 1 = p.1 := by ring
    have hpp := hper t (p.1 + -1) p.2
    rw [heq] at hpp
    have hh := hpm (show |p.1 + -1| ≤ 2 from
      abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩)
    change W t p.2 * |G t (p.1 + -1 + 1) p.2 - G t (p.1 + -1) p.2| ≤ e at hh
    rw [heq] at hh
    rw [hpp, unit_wrap_cell G t _ hc, abs_sub_comm]
    exact hh

private lemma unit_tail_limit (u : ℕ → ℝ) (d : ℕ → ℝ)
    {w : ℝ} (hw : 0 < w)
    (h : ∀ n k : ℕ, w * |u (n + k) - u n| ≤ d n) (n : ℕ) :
    w * |(⨅ i : ℕ, ⨆ k : ℕ, u (i + k)) - u n| ≤ d n := by
  let S := fun i : ℕ => ⨆ k : ℕ, u (i + k)
  have hh (i k : ℕ) : |u (i + k) - u i| ≤ d i / w := by
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact h i k
  have hb (i : ℕ) : BddAbove (Set.range (fun k : ℕ => u (i + k))) := by
    refine ⟨u i + d i / w, ?_⟩
    rintro _ ⟨k, rfl⟩
    linarith [(abs_le.mp (hh i k)).2]
  have hl (j i : ℕ) : u j - d j / w ≤ S i := by
    have hs : u (i + j) ≤ S i := le_ciSup (hb i) j
    rw [Nat.add_comm i j] at hs
    linarith [(abs_le.mp (hh j i)).1]
  have hbl : BddBelow (Set.range S) := by
    refine ⟨u 0 - d 0 / w, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact hl 0 i
  have hl' : u n - d n / w ≤ ⨅ i : ℕ, S i :=
    le_ciInf (hl n)
  have hu : S n ≤ u n + d n / w := by
    apply ciSup_le
    intro k
    linarith [(abs_le.mp (hh n k)).2]
  have hu' : (⨅ i : ℕ, S i) ≤ u n + d n / w :=
    (ciInf_le hbl n).trans hu
  rw [mul_comm]
  apply (le_div_iff₀ hw).mp
  change |(⨅ i : ℕ, S i) - u n| ≤ d n / w
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma unit_picard {W : ℝ → Vel → ℝ} {T d : ℝ}
    (hw : ∀ t v, 0 < W t v) (hd : 0 ≤ d)
    (A : UnitField → UnitField) (P : UnitField)
    (hP : UnitRegular P)
    (hreg : ∀ F, UnitRegular F → UnitRegular (A F))
    (hzero : ∀ F, A F 0 = F 0)
    (hstart : UnitClose W T d (A P) P)
    (hcontract : ∀ {F G : UnitField} {c : ℝ}, 0 ≤ c →
      UnitRegular F → UnitRegular G →
      F 0 = P 0 → G 0 = P 0 →
      UnitClose W T (2 * d) F P → UnitClose W T (2 * d) G P →
      UnitClose W T c F G → UnitClose W T (c / 2) (A F) (A G)) :
    ∃ F : UnitField, UnitRegular F ∧ F 0 = P 0 ∧
      UnitClose W T (2 * d) F P ∧
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        A F t p.1 p.2 = F t p.1 p.2 := by
  let X : ℕ → UnitField := fun n => A^[n] P
  have hX0 : X 0 = P := rfl
  have hXs (n : ℕ) : X (n + 1) = A (X n) :=
    Function.iterate_succ_apply' A n P
  have hX (n : ℕ) : UnitRegular (X n) ∧ X n 0 = P 0 := by
    induction n with
    | zero => exact ⟨hP, rfl⟩
    | succ n ih =>
      rw [hXs]
      exact ⟨hreg _ ih.1, (hzero _).trans ih.2⟩
  have hd₂ : 0 ≤ 2 * d := by positivity
  have hPP := unit_close_self (W := W) (T := T) hd₂ P
  have hball (n : ℕ) : UnitClose W T (2 * d) (X n) P := by
    induction n with
    | zero => exact hPP
    | succ n ih =>
      have h := hcontract hd₂ (hX n).1 hP (hX n).2 rfl ih hPP ih
      have hh := unit_close_trans hw h hstart
      rw [hXs]
      rwa [show 2 * d / 2 + d = 2 * d by ring] at hh
  let D := fun n : ℕ => (1 / 2 : ℝ) ^ n * (2 * d)
  have hD (n : ℕ) : 0 ≤ D n := by unfold D; positivity
  have hDs (n : ℕ) : D (n + 1) = D n / 2 := by
    unfold D
    rw [pow_succ]
    ring
  have hD0 : D 0 = 2 * d := by simp [D]
  have htail (n k : ℕ) : UnitClose W T (D n) (X (n + k)) (X n) := by
    induction n with
    | zero =>
      rw [Nat.zero_add, hD0, hX0]
      exact hball k
    | succ n ih =>
      rw [Nat.succ_add, hXs (n + k), hXs n, hDs]
      exact hcontract (hD n) (hX _).1 (hX _).1 (hX _).2 (hX _).2
        (hball _) (hball _) ih
  let F : UnitField := fun t x v => ⨅ n : ℕ, ⨆ k : ℕ, X (n + k) t x v
  have hFm : JointMeas F := by
    unfold JointMeas F
    exact Measurable.iInf fun n => Measurable.iSup fun k =>
      (hX (n + k)).1.1
  have hFp : IsSpatiallyPeriodic 1 F := by
    intro t x v
    unfold F
    have hp (n : ℕ) := (hX n).1.2.1 t x v
    simp only [hp]
  have hFe : ∀ t x, IsTransverselyEven (F t x) := by
    intro t x
    constructor
    · intro v
      have he (n : ℕ) := ((hX n).1.2.2 t x).1 v
      simp only [F, he]
    · intro v
      have he (n : ℕ) := ((hX n).1.2.2 t x).2 v
      simp only [F, he]
  have hFr : UnitRegular F := ⟨hFm, hFp, hFe⟩
  have hF0 : F 0 = P 0 := by
    funext x v
    have hz (n : ℕ) : X n 0 x v = P 0 x v := by rw [(hX n).2]
    simp [F, hz]
  have hlim (n : ℕ) : UnitClose W T (D n) F (X n) := by
    intro t ht
    have hall : ∀ᵐ p : ℝ × Vel, ∀ i k : ℕ,
        W t p.2 * |X (i + k) t p.1 p.2 - X i t p.1 p.2| ≤ D i :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun k => htail i k t ht
    filter_upwards [hall] with p hp
    exact unit_tail_limit (fun i => X i t p.1 p.2) D (hw t p.2) hp n
  have hFb : UnitClose W T (2 * d) F P := by
    have h := hlim 0
    rwa [hD0, hX0] at h
  refine ⟨F, hFr, hF0, hFb, ?_⟩
  have happrox (n : ℕ) : UnitClose W T (D n) (A F) F := by
    have h := hcontract (hD n) hFr (hX n).1 hF0 (hX n).2
      hFb (hball n) (hlim n)
    have h' := unit_close_symm (hlim (n + 1))
    rw [hXs, hDs] at h'
    have hh := unit_close_trans hw h h'
    rwa [show D n / 2 + D n / 2 = D n by ring] at hh
  have hDlim : Filter.Tendsto D Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (2 * d)
    simpa only [D, zero_mul] using h
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      W t p.2 * |A F t p.1 p.2 - F t p.1 p.2| ≤ D n :=
    ae_all_iff.mpr fun n => happrox n t ht
  filter_upwards [hall] with p hp
  have hz : W t p.2 * |A F t p.1 p.2 - F t p.1 p.2| ≤ 0 :=
    ge_of_tendsto hDlim (Filter.Eventually.of_forall hp)
  by_contra hne
  exact (not_lt_of_ge hz)
    (mul_pos (hw _ _) (abs_pos.mpr (sub_ne_zero.mpr hne)))

private def UnitStable (U : EulerState) (q g ε T r a : ℝ)
    (A : UnitField → UnitField) : Prop :=
  let W := unitWeight U q g ε
  ∀ {F G : UnitField}, JointMeas F → JointMeas G →
    GaussianBound U q T r F → GaussianBound U q T r G →
    ∀ {I : Set ℝ} {d : ℝ}, MeasurableSet I → 0 ≤ d →
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ I →
      W t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ d) →
    ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ T →
    ∀ᵐ p : ℝ × Vel,
      (∀ u ∈ Set.Icc s t, p.1 - (t - u) * p.2 0 ∈ I) →
      W t p.2 * |A F t p.1 p.2 - A G t p.1 p.2| ≤
        (if ε ≤ (1 + |p.2 0|) * (t - s) then a else 1) *
          (W s p.2 *
            |A F s (p.1 - (t - s) * p.2 0) p.2 -
             A G s (p.1 - (t - s) * p.2 0) p.2|) + d / 2

private lemma unit_global_step {U : EulerState} {q g ε T r a : ℝ}
    {A : UnitField → UnitField}
    (ha : UnitStable U q g ε T r a A)
    (hzero : ∀ F, A F 0 = F 0)
    {F G : UnitField} {d : ℝ}
    (hF : JointMeas F) (hG : JointMeas G)
    (hbF : GaussianBound U q T r F) (hbG : GaussianBound U q T r G)
    (h0 : F 0 = G 0) (hd : 0 ≤ d)
    (hc : UnitClose (unitWeight U q g ε) T d F G) :
    UnitClose (unitWeight U q g ε) T (d / 2) (A F) (A G) := by
  have hloc : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.univ →
      unitWeight U q g ε t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ d := by
    intro t ht
    filter_upwards [hc t ht] with p hp
    exact fun _ => hp
  intro t ht
  filter_upwards [ha hF hG hbF hbG MeasurableSet.univ hd hloc
    le_rfl ht.1 ht.2] with p hp
  have h := hp (fun _ _ => Set.mem_univ _)
  simpa only [hzero, h0, sub_self, abs_zero, mul_zero, zero_add] using h

private lemma unit_first_step {U : EulerState} {q g ε T r a e D : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha : 0 ≤ a) (ha1 : a < 1)
    (he : 0 ≤ e) (hD : 0 ≤ D) (hbudget : a * D + 3 * e ≤ D)
    {A : UnitField → UnitField}
    (hstable : UnitStable U q g ε T r a A)
    (hzero : ∀ F, A F 0 = F 0)
    {P G : UnitField}
    (hP : UnitRegular P) (hAP : UnitRegular (A P))
    (hG : JointMeas G)
    (hbP : GaussianBound U q T r P)
    (hbG : GaussianBound U q T r G)
    (hfixed : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      A G t p.1 p.2 = G t p.1 p.2)
    (hnear : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Ico (-1 : ℝ) 2 →
      unitWeight U q g ε t p.2 * |P t p.1 p.2 - G t p.1 p.2| ≤ e) :
    UnitClose (unitWeight U q g ε) T D (A P) P := by
  let W := unitWeight U q g ε
  have hw (t : ℝ) (v : Vel) : 0 < W t v := unitWeight_pos _ _ _ _ _ _
  let τ := fun k : ℕ => ε / ((k : ℝ) + 1)
  have hτ (k : ℕ) : 0 < τ k := by unfold τ; positivity
  have hτeq (k : ℕ) : τ k * ((k : ℝ) + 1) = ε :=
    div_mul_cancel₀ _ (by positivity)
  have hband (k n : ℕ) : ∀ t ∈ Set.Icc 0 T, t ≤ (n : ℝ) * τ k →
      ∀ᵐ p : ℝ × Vel, (k : ℝ) ≤ |p.2 0| → |p.2 0| < (k : ℝ) + 1 →
        W t p.2 * |A P t p.1 p.2 - P t p.1 p.2| ≤ D := by
    induction n with
    | zero =>
      intro t ht htn
      have ht0 : t = 0 := by
        simp only [Nat.cast_zero, zero_mul] at htn
        exact le_antisymm htn ht.1
      subst t
      filter_upwards with p
      intro _ _
      simpa only [hzero, sub_self, abs_zero, mul_zero] using hD
    | succ n ih =>
      intro t ht htn
      let s := max 0 (t - τ k)
      have hs0 : 0 ≤ s := le_max_left _ _
      have hst : s ≤ t := max_le ht.1 (by linarith [hτ k])
      have hsn : s ≤ (n : ℝ) * τ k := by
        apply max_le (mul_nonneg (by positivity) (hτ k).le)
        rw [Nat.cast_succ] at htn
        linarith
      have hsT : s ∈ Set.Icc 0 T := ⟨hs0, hst.trans ht.2⟩
      have hprev := unit_back_ae (ih s hsT hsn) (t - s)
      have hbefore := unit_back_ae (hnear s hsT) (t - s)
      have hbeforeG := unit_back_ae (hfixed s hsT) (t - s)
      apply unit_periodic_ae (P := fun x v =>
        (k : ℝ) ≤ |v 0| → |v 0| < (k : ℝ) + 1 →
          W t v * |A P t x v - P t x v| ≤ D)
      · intro x v
        simp only [hAP.2.1 t x v, hP.2.1 t x v]
      filter_upwards [hprev, hbefore, hbeforeG, hnear t ht, hfixed t ht,
        hstable hP.1 hG hbP hbG measurableSet_Ico he hnear hs0 hst ht.2]
        with p hp hps hgs hpt hgt hloc
      intro hx hv₁ hv₂
      have hpath (u : ℝ) (hu : u ∈ Set.Icc s t) :
          p.1 - (t - u) * p.2 0 ∈ Set.Ico (-1 : ℝ) 2 := by
        have hshort : t - u ≤ τ k := by
          have hs : t - τ k ≤ s := le_max_right _ _
          linarith [hu.1]
        have hdisp : |(t - u) * p.2 0| < 1 := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)]
          calc
            _ ≤ τ k * |p.2 0| :=
              mul_le_mul_of_nonneg_right hshort (abs_nonneg _)
            _ < τ k * ((k : ℝ) + 1) :=
              mul_lt_mul_of_pos_left hv₂ (hτ k)
            _ = ε := hτeq k
            _ ≤ 1 := hε1
        obtain ⟨hl, hr⟩ := abs_lt.mp hdisp
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      let y := p.1 - (t - s) * p.2 0
      let z := if ε ≤ (1 + |p.2 0|) * (t - s) then a else 1
      have hz : 0 ≤ z ∧ z ≤ 1 := by
        unfold z
        split
        · exact ⟨ha, ha1.le⟩
        · exact ⟨zero_le_one, le_rfl⟩
      have hprev' : W s p.2 * |A P s y p.2 - P s y p.2| ≤ D :=
        hp hv₁ hv₂
      have hscaled : z * (W s p.2 * |A P s y p.2 - P s y p.2|) ≤ a * D := by
        by_cases hs : s = 0
        · rw [hs, hzero, sub_self, abs_zero, mul_zero, mul_zero]
          exact mul_nonneg ha hD
        · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
          have hseq : s = t - τ k := by
            have hh : 0 ≤ t - τ k := by
              by_contra! h
              have hz' : s = 0 := max_eq_left h.le
              exact hs hz'
            exact max_eq_right hh
          have hlong : ε ≤ (1 + |p.2 0|) * (t - s) := by
            rw [hseq, sub_sub_cancel]
            calc
              ε = τ k * ((k : ℝ) + 1) := (hτeq k).symm
              _ ≤ τ k * (1 + |p.2 0|) :=
                mul_le_mul_of_nonneg_left (by linarith) (hτ k).le
              _ = _ := mul_comm _ _
          rw [show z = a from if_pos hlong]
          exact mul_le_mul_of_nonneg_left hprev' ha
      have hps' : W s p.2 * |P s y p.2 - G s y p.2| ≤ e :=
        hps (hpath s ⟨le_rfl, hst⟩)
      have hgs' : A G s y p.2 = G s y p.2 := hgs
      have hpt' : W t p.2 * |P t p.1 p.2 - G t p.1 p.2| ≤ e :=
        hpt ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hloc' := hloc hpath
      change W t p.2 * |A P t p.1 p.2 - A G t p.1 p.2| ≤
        z * (W s p.2 * |A P s y p.2 - A G s y p.2|) + e / 2 at hloc'
      rw [hgt, hgs'] at hloc'
      have htri := mul_le_mul_of_nonneg_left
        (unit_triangle (hw s p.2).le (A P s y p.2) (P s y p.2) (G s y p.2))
        hz.1
      rw [mul_add] at htri
      have hsmall := (mul_le_mul_of_nonneg_left hps' hz.1).trans
        (mul_le_of_le_one_left he hz.2)
      have hfinal := unit_triangle (hw t p.2).le
        (A P t p.1 p.2) (G t p.1 p.2) (P t p.1 p.2)
      rw [abs_sub_comm (G t p.1 p.2) (P t p.1 p.2)] at hfinal
      linarith only [hscaled, hsmall, htri, hloc', hpt', hfinal, he, hbudget]
  intro t ht
  have hall (k : ℕ) : ∀ᵐ p : ℝ × Vel,
      (k : ℝ) ≤ |p.2 0| → |p.2 0| < (k : ℝ) + 1 →
        W t p.2 * |A P t p.1 p.2 - P t p.1 p.2| ≤ D := by
    obtain ⟨n, hn⟩ := exists_nat_gt (t / τ k)
    exact hband k n t ht ((div_lt_iff₀ (hτ k)).mp hn).le
  filter_upwards [ae_all_iff.mpr hall] with p hp
  exact hp ⌊|p.2 0|⌋₊ (Nat.floor_le (abs_nonneg _)) (Nat.lt_floor_add_one _)

private def UnitCollisionInvariant (w : Vel → ℝ) : Prop :=
  ∀ v z ω : Vel, ‖ω‖ = 1 →
    w (elasticPostVel v z ω) + w (elasticPostVelStar v z ω) =
      w v + w z

private lemma unit_norm_integral_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hg : Integrable g μ)
    (h : ∀ᵐ x ∂μ, ‖f x‖ ≤ g x) :
    ‖∫ x, f x ∂μ‖ ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact (norm_integral_le_integral_norm _).trans
      (integral_mono_ae hf.norm hg h)
  · rw [integral_undef hf, norm_zero]
    apply integral_nonneg_of_ae
    filter_upwards [h] with x hx
    exact (norm_nonneg _).trans hx

private lemma unit_gaussian_polynomial {D a : ℝ}
    (hD : 0 < D) (ha : 0 < a) :
    ∃ J : Vel → ℝ, Measurable J ∧ Integrable J ∧
      ∀ v : Vel, (1 + ‖v‖ ^ 2) * (1 + ‖v‖) *
        (D * Real.exp (-a * ‖v‖ ^ 2)) ≤ J v := by
  let b := a / 4
  let C := 1 + 1 / b
  have hb : 0 < b := by unfold b; positivity
  have hC : 0 < C := by unfold C; positivity
  have hC1 : 1 ≤ C := by
    unfold C
    exact le_add_of_nonneg_right (by positivity)
  have hCb : 1 ≤ C * b := by
    unfold C
    rw [add_mul, div_mul_cancel₀ _ hb.ne']
    linarith
  let J := fun v : Vel => 2 * C ^ 2 * D * Real.exp (-(a / 2) * ‖v‖ ^ 2)
  refine ⟨J, by unfold J; fun_prop,
    (band_gaussian_integrable (half_pos ha)).const_mul _, ?_⟩
  intro v
  have hpoly : 1 + ‖v‖ ^ 2 ≤ C * Real.exp (b * ‖v‖ ^ 2) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (b * ‖v‖ ^ 2)) hC.le)
    linarith only [hC1, mul_le_mul_of_nonneg_right hCb (sq_nonneg ‖v‖)]
  have hlin : 1 + ‖v‖ ≤ 2 * (1 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖v‖ - 1)]
  calc
    _ ≤ (C * Real.exp (b * ‖v‖ ^ 2)) *
        (2 * (C * Real.exp (b * ‖v‖ ^ 2))) *
        (D * Real.exp (-a * ‖v‖ ^ 2)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hpoly
        (hlin.trans (mul_le_mul_of_nonneg_left hpoly (by norm_num)))
        (by positivity) (by positivity)
    _ = 2 * C ^ 2 * D *
        Real.exp (b * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 + -a * ‖v‖ ^ 2) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ = J v := by
      have he : b * ‖v‖ ^ 2 + b * ‖v‖ ^ 2 + -a * ‖v‖ ^ 2 =
          -(a / 2) * ‖v‖ ^ 2 := by
        unfold b
        ring
      rw [he]

private lemma unit_collision_angular_cancel
    {w f : Vel → ℝ} (hw : UnitCollisionInvariant w)
    {ω : Vel} (hω : ‖ω‖ = 1)
    (hi : Integrable (fun p : Vel × Vel =>
      w p.1 * bandIntegrand f p.1 p.2 ω)
      ((volume : Measure Vel).prod volume)) :
    (∫ p : Vel × Vel, w p.1 * bandIntegrand f p.1 p.2 ω
      ∂((volume : Measure Vel).prod volume)) = 0 := by
  let ν := (volume : Measure Vel).prod (volume : Measure Vel)
  let K := fun p : Vel × Vel => w p.1 * bandIntegrand f p.1 p.2 ω
  let A := fun p : Vel × Vel => K p + K p.swap
  have hK : Integrable K ν := hi
  have hKs : Integrable (fun p : Vel × Vel => K p.swap) ν :=
    hK.swap
  have hswap : (∫ p, K p.swap ∂ν) = ∫ p, K p ∂ν := by
    calc
      _ = ∫ v : Vel, ∫ z : Vel, K (z, v) := by
        apply integral_prod
        exact hKs
      _ = _ := by
        symm
        apply integral_prod_symm
        exact hK
  have hsym (v z : Vel) :
      bandIntegrand f z v ω = bandIntegrand f v z ω := by
    unfold bandIntegrand
    rw [elasticPostVel_swap v z ω, elasticPostVelStar_swap v z ω,
      show z - v = -(v - z) by abel, inner_neg_left, abs_neg]
    ring
  have hA (v z : Vel) :
      A (v, z) = (w v + w z) * bandIntegrand f v z ω := by
    change w v * bandIntegrand f v z ω + w z * bandIntegrand f z v ω = _
    rw [hsym z v, add_mul]
  have hneg (v z : Vel) :
      A (elasticPostVel v z ω, elasticPostVelStar v z ω) = -A (v, z) := by
    rw [hA, hA, hw v z ω hω]
    unfold bandIntegrand
    rw [inner_elasticPostVel_sub_eq_neg v z hω, abs_neg,
      elasticPostVel_involutive v z hω, elasticPostVelStar_involutive v z hω]
    ring
  have hanti : -(∫ p, A p ∂ν) = ∫ p, A p ∂ν := by
    calc
      _ = ∫ p, -A p ∂ν := (integral_neg _).symm
      _ = ∫ p : Vel × Vel,
          A (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω) ∂ν := by
        apply integral_congr_ae
        filter_upwards with p
        exact (hneg p.1 p.2).symm
      _ = _ := integral_elasticPostVel_eq hω (fun v z => A (v, z))
  have hsum : (∫ p, A p ∂ν) = (∫ p, K p ∂ν) + (∫ p, K p ∂ν) := by
    unfold A
    rw [integral_add hK hKs, hswap]
  change (∫ p, K p ∂ν) = 0
  linarith only [hanti, hsum]

private lemma unit_collision_fubini {w f J H : Vel → ℝ}
    (hw : UnitCollisionInvariant w)
    (hJ : Integrable J) (hH : Integrable H)
    (hm : Measurable (fun z : (Vel × Vel) × Vel =>
      w z.1.1 * bandIntegrand f z.1.1 z.1.2 z.2))
    (hd : ∀ᵐ z ∂((volume : Measure Vel).prod volume).prod
        (sphereSurfaceMeasure 3),
      ‖w z.1.1 * bandIntegrand f z.1.1 z.1.2 z.2‖ ≤
        4 * J z.1.1 * H z.1.2) :
    (∀ᵐ v : Vel, ‖w v * boltzmannQ f f v‖ ≤
      (1 / 4 : ℝ) * ((sphereSurfaceMeasure 3).real Set.univ *
        (4 * J v * (∫ z : Vel, H z)))) ∧
    (∫ v : Vel, w v * boltzmannQ f f v) = 0 := by
  let σ := sphereSurfaceMeasure 3
  let ν := (volume : Measure Vel).prod (volume : Measure Vel)
  let K := fun (p : Vel × Vel) (ω : Vel) =>
    w p.1 * bandIntegrand f p.1 p.2 ω
  let R := fun p : Vel × Vel => ∫ ω, K p ω ∂σ
  have hdom : Integrable (fun z : (Vel × Vel) × Vel =>
      4 * J z.1.1 * H z.1.2) (ν.prod σ) := by
    simpa only [mul_one] using
      (((hJ.const_mul 4).mul_prod hH).mul_prod
        (integrable_const (μ := σ) (1 : ℝ)))
  have hKi : Integrable (Function.uncurry K) (ν.prod σ) :=
    hdom.mono' hm.aestronglyMeasurable hd
  have hRi : Integrable R ν := hKi.integral_prod_left
  have hrepr (v : Vel) :
      w v * boltzmannQ f f v = (1 / 4 : ℝ) * ∫ z : Vel, R (v, z) := by
    unfold R K
    simp only [integral_const_mul]
    change w v * ((1 / 4 : ℝ) * ∫ z : Vel,
      ∫ ω, bandIntegrand f v z ω ∂σ) = _
    ring
  have hsec : ∀ᵐ p ∂ν, ∀ᵐ ω ∂σ,
      ‖K p ω‖ ≤ 4 * J p.1 * H p.2 :=
    Measure.ae_ae_of_ae_prod hd
  have hR : ∀ᵐ p ∂ν, ‖R p‖ ≤ σ.real Set.univ * (4 * J p.1 * H p.2) := by
    filter_upwards [hsec] with p hp
    have hh := unit_norm_integral_bound
      (integrable_const (μ := σ) (4 * J p.1 * H p.2)) hp
    rw [integral_const, smul_eq_mul] at hh
    exact hh
  constructor
  · have hpair : ∀ᵐ v : Vel, ∀ᵐ z : Vel,
        ‖R (v, z)‖ ≤ σ.real Set.univ * (4 * J v * H z) :=
      Measure.ae_ae_of_ae_prod hR
    filter_upwards [hpair] with v hv
    have hh := unit_norm_integral_bound
      ((hH.const_mul (4 * J v)).const_mul (σ.real Set.univ)) hv
    rw [integral_const_mul, integral_const_mul] at hh
    rw [hrepr, norm_mul, Real.norm_eq_abs (1 / 4 : ℝ),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  · have hωi : ∀ᵐ ω ∂σ, Integrable (fun p => K p ω) ν :=
      ((integrable_prod_iff' hm.aestronglyMeasurable).mp hKi).1
    have hz : (∫ p, R p ∂ν) = 0 := by
      calc
        _ = ∫ z, Function.uncurry K z ∂ν.prod σ := by
          symm
          apply integral_prod
          exact hKi
        _ = ∫ ω, (∫ p, K p ω ∂ν) ∂σ := by
          apply integral_prod_symm
          exact hKi
        _ = ∫ _ : Vel, (0 : ℝ) ∂σ := by
          apply integral_congr_ae
          filter_upwards [hωi, ae_norm_eq_one_sphereSurfaceMeasure (d := 3)]
            with ω hi hω
          exact unit_collision_angular_cancel (f := f) hw hω hi
        _ = 0 := by simp
    have hz' : (∫ v : Vel, ∫ z : Vel, R (v, z)) = 0 := by
      calc
        _ = ∫ p, R p ∂ν := by
          symm
          apply integral_prod
          exact hRi
        _ = 0 := hz
    simp_rw [hrepr]
    rw [integral_const_mul, hz', mul_zero]

private lemma unit_collision_weights {U : EulerState} (hU : U.IsPhysical)
    {q B : ℝ} (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp))
    (hB : 0 < B) {w : Vel → ℝ} (hw : Measurable w)
    (hwb : ∀ v, |w v| ≤ 1 + ‖v‖ ^ 2)
    (hinv : UnitCollisionInvariant w) :
    ∃ J R : Vel → ℝ, Measurable J ∧ Measurable R ∧
      Integrable J ∧ Integrable R ∧
      ∀ f : Vel → ℝ, Measurable f →
        (∀ᵐ v : Vel, weightQ q U.bulkVel v *
          |f v - localMaxwellian U v| ≤ B) →
        (∀ᵐ v : Vel, ‖w v * f v‖ ≤ J v ∧
          ‖w v * boltzmannQ f f v‖ ≤ R v) ∧
        (∫ v : Vel, w v * boltzmannQ f f v) = 0 := by
  let a := (3 / 4 : ℝ) * q
  let D := (maxwellCoeff U + B) * Real.exp (3 * q * ‖U.bulkVel • e1‖ ^ 2)
  let E := fun v : Vel => D * Real.exp (-a * ‖v‖ ^ 2)
  let σ := sphereSurfaceMeasure 3
  let ν := (volume : Measure Vel).prod (volume : Measure Vel)
  have ha : 0 < a := by unfold a; positivity
  have hP := maxwellCoeff_pos hU
  have hD : 0 < D := by unfold D; positivity
  have hE (v : Vel) : 0 ≤ E v := by unfold E; positivity
  have hEm : Measurable E := by unfold E; fun_prop
  obtain ⟨J, hJm, hJi, hJ⟩ := unit_gaussian_polynomial hD ha
  obtain ⟨H, hHi, hH, hdom⟩ := band_loss_majorant (0 : Vel) hD ha
  let R := fun v : Vel => (1 / 4 : ℝ) *
    (σ.real Set.univ * (4 * J v * (∫ z : Vel, H z)))
  have hRm : Measurable R :=
    measurable_const.mul (measurable_const.mul
      ((measurable_const.mul hJm).mul measurable_const))
  have hRi : Integrable R :=
    (((hJi.const_mul 4).mul_const (∫ z : Vel, H z)).const_mul
      (σ.real Set.univ)).const_mul (1 / 4 : ℝ)
  refine ⟨J, R, hJm, hRm, hJi, hRi, ?_⟩
  intro f hf hb
  have hfE : ∀ᵐ v : Vel, |f v| ≤ E v := by
    filter_upwards [hb] with v hv
    have hμ := localMaxwellian_pos hU v
    have hab : |(|f v| - localMaxwellian U v)| ≤
        |f v - localMaxwellian U v| := by
      simpa only [Real.norm_eq_abs, abs_of_pos hμ] using
        abs_norm_sub_norm_le (f v) (localMaxwellian U v)
    have hh := gaussian_upper_pointwise hU hq hq2 hB.le
      ((mul_le_mul_of_nonneg_left hab
        (show 0 ≤ weightQ q U.bulkVel v from (Real.exp_pos _).le)).trans hv)
    unfold E
    rw [neg_mul]
    exact hh
  have hJw (v : Vel) : |w v| * (1 + ‖v‖) * E v ≤ J v :=
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hwb v) (by positivity)) (hE v)).trans
        (hJ v)
  have hp : ∀ᵐ p ∂ν, |f p.1| ≤ E p.1 ∧ |f p.2| ≤ E p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hfE).and
      (Measure.quasiMeasurePreserving_snd.ae hfE)
  let K := fun z : (Vel × Vel) × Vel =>
    w z.1.1 * bandIntegrand f z.1.1 z.1.2 z.2
  have hKm : Measurable K := by
    unfold K bandIntegrand elasticPostVel elasticPostVelStar
    fun_prop
  let L := fun p : Vel × Vel =>
    |w p.1| * (‖p.1 - p.2‖ * (4 * (E p.1 * E p.2)))
  have hLm : Measurable L := by
    unfold L
    fun_prop
  have hraw : ∀ᵐ z ∂σ.prod ν, ‖K (z.2, z.1)‖ ≤ L z.2 := by
    have hm₁ : Measurable (fun z : Vel × (Vel × Vel) => ‖K (z.2, z.1)‖) :=
      (hKm.comp measurable_swap).norm
    have hm₂ : Measurable (fun z : Vel × (Vel × Vel) => L z.2) :=
      hLm.comp measurable_snd
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hm₁ hm₂)).mpr
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
    have hpost : ∀ᵐ p ∂ν,
        |f (elasticPostVel p.1 p.2 ω)| ≤ E (elasticPostVel p.1 p.2 ω) ∧
        |f (elasticPostVelStar p.1 p.2 ω)| ≤ E (elasticPostVelStar p.1 p.2 ω) :=
      (measurePreserving_elasticCollisionEquiv ω hω).quasiMeasurePreserving.ae hp
    filter_upwards [hp, hpost] with p hpre hpo
    let v := p.1
    let z := p.2
    let y := elasticPostVel v z ω
    let u := elasticPostVelStar v z ω
    have hprod (x y : Vel) :
        E x * E y = D ^ 2 * Real.exp (-a * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
      unfold E
      rw [mul_add, Real.exp_add]
      ring
    have he : E y * E u = E v * E z := by
      rw [hprod, hprod, show ‖y‖ ^ 2 + ‖u‖ ^ 2 =
        ‖v‖ ^ 2 + ‖z‖ ^ 2 from norm_sq_elasticPostVel_add_norm_sq v z hω]
    have h₁ : |f y * f u| ≤ E v * E z := by
      rw [abs_mul, ← he]
      exact mul_le_mul hpo.1 hpo.2 (abs_nonneg _) (hE _)
    have h₂ : |f v * f z| ≤ E v * E z := by
      rw [abs_mul]
      exact mul_le_mul hpre.1 hpre.2 (abs_nonneg _) (hE _)
    have h₃ : |inner ℝ (v - z) ω| ≤ ‖v - z‖ := by
      simpa only [hω, mul_one] using abs_real_inner_le_norm (v - z) ω
    have h₄ : |f y * f u + f y * f u - f v * f z - f v * f z| ≤
        4 * (E v * E z) := by
      obtain ⟨ha₁, ha₂⟩ := abs_le.mp h₁
      obtain ⟨hb₁, hb₂⟩ := abs_le.mp h₂
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    change ‖w v * (|inner ℝ (v - z) ω| *
      (f y * f u + f y * f u - f v * f z - f v * f z))‖ ≤
        |w v| * (‖v - z‖ * (4 * (E v * E z)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul h₃ h₄ (abs_nonneg _) (norm_nonneg _)) (abs_nonneg _)
  have hswap : ∀ᵐ z ∂ν.prod σ, ‖K z‖ ≤ L z.1 :=
    Measure.measurePreserving_swap.quasiMeasurePreserving.ae hraw
  have hbound : ∀ᵐ z ∂ν.prod σ, ‖K z‖ ≤ 4 * J z.1.1 * H z.1.2 := by
    filter_upwards [hswap] with z hz
    apply hz.trans
    let v := z.1.1
    let u := z.1.2
    have hd : ‖v - u‖ * E u ≤ (1 + ‖v‖) * H u := by
      simpa only [sub_zero] using hdom v u
    change |w v| * (‖v - u‖ * (4 * (E v * E u))) ≤ 4 * J v * H u
    calc
      _ = 4 * |w v| * E v * (‖v - u‖ * E u) := by ring
      _ ≤ 4 * |w v| * E v * ((1 + ‖v‖) * H u) :=
        mul_le_mul_of_nonneg_left hd
          (mul_nonneg (by positivity) (hE v))
      _ = 4 * (|w v| * (1 + ‖v‖) * E v) * H u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hJw v) (by norm_num)) (hH u)
  obtain ⟨hQ, hzero⟩ :=
    unit_collision_fubini (f := f) hinv hJi hHi hKm hbound
  refine ⟨?_, hzero⟩
  filter_upwards [hfE, hQ] with v hv hqv
  refine ⟨?_, hqv⟩
  rw [Real.norm_eq_abs, abs_mul]
  calc
    _ ≤ |w v| * E v := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
    _ ≤ |w v| * (1 + ‖v‖) * E v :=
      mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (abs_nonneg _) (by simp)) (hE v)
    _ ≤ J v := hJw v

private noncomputable def unitReflection (i : Fin 3) : Vel ≃ₗᵢ[ℝ] Vel :=
  let L : Vel →ₗ[ℝ] Vel :=
    { toFun := fun v => WithLp.toLp 2
        (fun j : Fin 3 => if j = i then -v j else v j)
      map_add' := by
        intro x y
        ext j
        change (if j = i then -(x j + y j) else x j + y j) =
          (if j = i then -x j else x j) + (if j = i then -y j else y j)
        split <;> ring
      map_smul' := by
        intro c x
        ext j
        change (if j = i then -(c * x j) else c * x j) =
          c * (if j = i then -x j else x j)
        split <;> ring }
  have hL (x : Vel) (j : Fin 3) :
      L x j = if j = i then -x j else x j := rfl
  have hinv : Function.Involutive L := by
    intro x
    ext j
    rw [hL, hL]
    split <;> simp
  { LinearEquiv.ofInvolutive L hinv with
    norm_map' := by
      intro x
      change ‖L x‖ = ‖x‖
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hL]
      split <;> simp }

private lemma unit_reflection_apply (i j : Fin 3) (v : Vel) :
    unitReflection i v j = if j = i then -v j else v j := rfl

private lemma unit_sphere_preserving (e : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving e (sphereSurfaceMeasure 3) (sphereSurfaceMeasure 3) := by
  let R := fun x : Vel => ‖x‖⁻¹ • x
  let B := puncturedUnitBall 3
  have hR : Measurable R :=
    continuous_norm.measurable.inv.smul measurable_id
  have he : Measurable e := e.continuous.measurable
  have hp : MeasurePreserving e (volume : Measure Vel) volume :=
    e.measurePreserving
  refine ⟨he, ?_⟩
  ext s hs
  rw [Measure.map_apply he hs]
  have hpre : R ⁻¹' (e ⁻¹' s) ∩ B = e ⁻¹' (R ⁻¹' s ∩ B) := by
    ext x
    have hz : e x ≠ 0 ↔ x ≠ 0 := by
      constructor <;> intro h h0 <;> apply h
      · exact (congrArg e h0).trans e.map_zero
      · exact e.injective (h0.trans e.map_zero.symm)
    have hcomm : e (R x) = R (e x) := by
      unfold R
      rw [map_smul, e.norm_map]
    simp only [Set.mem_inter_iff, Set.mem_preimage, B,
      mem_puncturedUnitBall, hcomm, e.norm_map, hz]
  have hB : MeasurableSet B :=
    Metric.isOpen_ball.measurableSet.diff (measurableSet_singleton _)
  have hvol : volume (e ⁻¹' (R ⁻¹' s ∩ B)) = volume (R ⁻¹' s ∩ B) := by
    rw [← Measure.map_apply he ((hR hs).inter hB), hp.map_eq]
  change (ENNReal.ofReal ((3 : ℕ) : ℝ) •
      ((volume.restrict B).map R)) (e ⁻¹' s) =
    (ENNReal.ofReal ((3 : ℕ) : ℝ) •
      ((volume.restrict B).map R)) s
  rw [Measure.smul_apply, Measure.smul_apply,
    Measure.map_apply hR (he hs), Measure.map_apply hR hs,
    Measure.restrict_apply (hR (he hs)), Measure.restrict_apply (hR hs),
    hpre, hvol]

private lemma unit_collision_isometry (e : Vel ≃ₗᵢ[ℝ] Vel)
    {f : Vel → ℝ} (hf : ∀ v, f (e v) = f v) (v : Vel) :
    boltzmannQ f f (e v) = boltzmannQ f f v := by
  let σ := sphereSurfaceMeasure 3
  have hp : MeasurePreserving e (volume : Measure Vel) volume :=
    e.measurePreserving
  have hσ : MeasurePreserving e σ σ := unit_sphere_preserving e
  have he : MeasurableEmbedding e :=
    e.toHomeomorph.measurableEmbedding
  change (1 / 4 : ℝ) * (∫ z : Vel, ∫ ω, bandIntegrand f (e v) z ω ∂σ) =
    (1 / 4 : ℝ) * (∫ z : Vel, ∫ ω, bandIntegrand f v z ω ∂σ)
  congr 1
  rw [← hp.integral_comp he (fun z => ∫ ω, bandIntegrand f (e v) z ω ∂σ)]
  apply integral_congr_ae
  filter_upwards with z
  rw [← hσ.integral_comp he (bandIntegrand f (e v) (e z))]
  apply integral_congr_ae
  filter_upwards with ω
  have hi : inner ℝ (e v - e z) (e ω) = inner ℝ (v - z) ω := by
    rw [← map_sub]
    exact e.inner_map_map _ _
  have hy : elasticPostVel (e v) (e z) (e ω) =
      e (elasticPostVel v z ω) := by
    rw [elasticPostVel_apply, elasticPostVel_apply, hi, map_sub, map_smul]
  have hu : elasticPostVelStar (e v) (e z) (e ω) =
      e (elasticPostVelStar v z ω) := by
    rw [elasticPostVelStar_apply, elasticPostVelStar_apply, hi, map_add, map_smul]
  simp only [bandIntegrand, hi, hy, hu, hf]

private lemma unit_collision_even {f : Vel → ℝ}
    (hf : IsTransverselyEven f) :
    IsTransverselyEven (boltzmannQ f f) := by
  constructor
  · intro v
    exact unit_collision_isometry (unitReflection 1) hf.1 v
  · intro v
    exact unit_collision_isometry (unitReflection 2) hf.2 v

private lemma unit_exp_integral (c : ℝ) {s t : ℝ} (hst : s ≤ t) :
    (∫ u in Set.Ioc s t, Real.exp (c * u) * c) =
      Real.exp (c * t) - Real.exp (c * s) := by
  have hd (u : ℝ) : HasDerivAt (fun x => Real.exp (c * x))
      (Real.exp (c * u) * c) u := by
    simpa only [mul_one] using ((hasDerivAt_id' u).const_mul c).exp
  have hc : Continuous (fun u : ℝ => Real.exp (c * u) * c) := by
    fun_prop
  rw [← intervalIntegral.integral_of_le hst]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hd u) (hc.intervalIntegrable _ _)

private lemma unit_exp_integrable {t : ℝ} (c : ℝ) {h : ℝ → ℝ}
    (hi : Integrable h (volume.restrict (Set.Ioc 0 t))) :
    Integrable (fun s => Real.exp (c * s) * h s)
      (volume.restrict (Set.Ioc 0 t)) := by
  have hm : Measurable (fun s : ℝ => Real.exp (c * s)) := by
    fun_prop
  apply (hi.norm.const_mul (Real.exp (|c| * t))).mono'
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  change ‖Real.exp (c * s) * h s‖ ≤ Real.exp (|c| * t) * ‖h s‖
  rw [norm_mul, Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  exact (mul_le_mul_of_nonneg_right (le_abs_self c) hs.1.le).trans
    (mul_le_mul_of_nonneg_left hs.2 (abs_nonneg _))

private lemma unit_factor_forward {t c a : ℝ} {f h : ℝ → ℝ}
    (ht : 0 ≤ t)
    (hi : Integrable h (volume.restrict (Set.Ioc 0 t)))
    (he : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      f s = a + ∫ u in Set.Ioc 0 s, h u) :
    Real.exp (c * t) * (a + ∫ s in Set.Ioc 0 t, h s) =
      a + ∫ s in Set.Ioc 0 t, Real.exp (c * s) * (h s + c * f s) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  let k := fun s : ℝ => Real.exp (c * s) * c
  let E := fun s : ℝ => Real.exp (c * s)
  let D := {p : ℝ × ℝ | p.2 ≤ p.1}
  let K := D.indicator (fun p : ℝ × ℝ => k p.1 * h p.2)
  have hD : MeasurableSet D := measurableSet_le measurable_snd measurable_fst
  have hk : Integrable k μ := by
    have hc : Continuous k := by unfold k; fun_prop
    exact (hc.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hh : Integrable h μ := hi
  have hK : Integrable K (μ.prod μ) :=
    (hk.mul_prod hh).indicator hD
  have hKi : Integrable (fun s => ∫ u, K (s, u) ∂μ) μ :=
    hK.integral_prod_left
  have hE : Integrable (fun s => E s * h s) μ :=
    unit_exp_integrable c hi
  have hleft (s : ℝ) (hs : s ∈ Set.Ioc 0 t) :
      (∫ u, K (s, u) ∂μ) = k s * ∫ u in Set.Ioc 0 s, h u := by
    have hid : (fun u => K (s, u)) =
        (Set.Iic s).indicator (fun u => k s * h u) := by
      funext u
      simp [K, D, Set.indicator]
    have hset : Set.Iic s ∩ Set.Ioc 0 t = Set.Ioc 0 s := by
      ext u
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans hs.2⟩⟩
    unfold μ
    rw [hid, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hset, integral_const_mul]
  have hright (u : ℝ) (hu : u ∈ Set.Ioc 0 t) :
      (∫ s, K (s, u) ∂μ) = (E t - E u) * h u := by
    have hid : (fun s => K (s, u)) =
        (Set.Ici u).indicator (fun s => k s * h u) := by
      funext s
      simp [K, D, Set.indicator]
    have hset : Set.Ici u ∩ Set.Ioc 0 t = Set.Icc u t := by
      ext s
      simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioc, Set.mem_Icc]
      exact ⟨fun h => ⟨h.1, h.2.2⟩,
        fun h => ⟨h.1, hu.1.trans_le h.1, h.2⟩⟩
    unfold μ
    rw [hid, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, integral_mul_const]
    exact congrArg (fun x => x * h u) (unit_exp_integral c hu.2)
  have hmem : ∀ᵐ s ∂μ, s ∈ Set.Ioc 0 t :=
    ae_restrict_mem measurableSet_Ioc
  have hswap : (∫ s, (∫ u, K (s, u) ∂μ) ∂μ) =
      E t * (∫ u, h u ∂μ) - ∫ u, E u * h u ∂μ := by
    calc
      _ = ∫ p, K p ∂μ.prod μ := (integral_prod K hK).symm
      _ = ∫ u, (∫ s, K (s, u) ∂μ) ∂μ := integral_prod_symm K hK
      _ = ∫ u, E t * h u - E u * h u ∂μ := by
        apply integral_congr_ae
        filter_upwards [hmem] with u hu
        rw [hright u hu, sub_mul]
      _ = _ := by
        rw [integral_sub (hh.const_mul _) hE, integral_const_mul]
  have hkval : (∫ s, k s ∂μ) = E t - 1 := by
    simpa only [k, μ, E, mul_zero, Real.exp_zero] using unit_exp_integral c ht
  have hrepr :
      (∫ s, E s * (h s + c * f s) ∂μ) =
        ∫ s, (E s * h s + k s * a) + (∫ u, K (s, u) ∂μ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hmem, he] with s hs hfs
    rw [hfs, hleft s hs]
    unfold E k
    ring
  change E t * (a + ∫ s, h s ∂μ) =
    a + ∫ s, E s * (h s + c * f s) ∂μ
  have hka : Integrable (fun s => k s * a) μ := hk.mul_const a
  have hsum : Integrable (fun s => E s * h s + k s * a) μ := hE.add hka
  rw [hrepr, integral_add hsum hKi,
    integral_add hE hka, integral_mul_const,
    hkval, hswap]
  ring

private lemma unit_factor_identity {t c a : ℝ} {f h : ℝ → ℝ}
    (ht : 0 ≤ t)
    (hf : Integrable f (volume.restrict (Set.Ioc 0 t)))
    (hh : Integrable h (volume.restrict (Set.Ioc 0 t)))
    (he :
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        f s = a + ∫ u in Set.Ioc 0 s, h u) ∨
      (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        f s = Real.exp (-(c * s)) *
          (a + ∫ u in Set.Ioc 0 s, Real.exp (c * u) * (h u + c * f u)))) :
    Real.exp (-(c * t)) *
        (a + ∫ u in Set.Ioc 0 t, Real.exp (c * u) * (h u + c * f u)) =
      a + ∫ u in Set.Ioc 0 t, h u := by
  rcases he with he | he
  · rw [← unit_factor_forward (c := c) ht hh he, ← mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  · let H := fun u => Real.exp (c * u) * (h u + c * f u)
    let F := fun u => Real.exp (c * u) * f u
    have hH : Integrable H (volume.restrict (Set.Ioc 0 t)) :=
      unit_exp_integrable c (hh.add (hf.const_mul c))
    have hF : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        F s = a + ∫ u in Set.Ioc 0 s, H u := by
      filter_upwards [he] with s hs
      unfold F
      rw [hs, ← mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, one_mul]
    have hcancel :
        (fun u => Real.exp (-c * u) * (H u + -c * F u)) = h := by
      funext u
      have hpair : H u + -c * F u = Real.exp (c * u) * h u := by
        unfold H F
        ring
      rw [hpair, ← mul_assoc, ← Real.exp_add,
        show -c * u + c * u = 0 by ring, Real.exp_zero, one_mul]
    have hback := unit_factor_forward (c := -c) ht hH hF
    rw [hcancel, neg_mul] at hback
    exact hback

private noncomputable def unitRaw (ε : ℝ) (F : UnitField) : UnitField :=
  fun s x v => ε⁻¹ * boltzmannQ (F s x) (F s x) v

private noncomputable def unitSource (ν : Vel → ℝ) (ε : ℝ)
    (F : UnitField) : UnitField :=
  fun s x v => Real.exp (ν v / ε * s) *
    (unitRaw ε F s x v + ν v / ε * F s x v)

private noncomputable def unitDamp (ν : Vel → ℝ) (ε : ℝ)
    (F : UnitField) : UnitField :=
  fun t x v => Real.exp (-(ν v / ε * t)) *
    (F 0 (x - t * v 0) v +
      ∫ s in Set.Ioc 0 t, unitSource ν ε F s (x - (t - s) * v 0) v)

private lemma unit_source_measurable {ν : Vel → ℝ} {ε : ℝ}
    (hν : Measurable ν) {F : UnitField} (hm : JointMeas F) :
    JointMeas (unitSource ν ε F) := by
  have hv : Measurable (fun p : ℝ × ℝ × Vel => ν p.2.2 / ε) :=
    (hν.comp measurable_snd.snd).div_const ε
  have hr : JointMeas (unitRaw ε F) :=
    measurable_const.mul (band_collision_measurable hm)
  exact (hv.mul measurable_fst).exp.mul (hr.add (hv.mul hm))

private lemma unit_damp_measurable {ν : Vel → ℝ} {ε : ℝ}
    (hν : Measurable ν) {F : UnitField} (hm : JointMeas F) :
    JointMeas (unitDamp ν ε F) := by
  let S := unitSource ν ε F
  let D := {z : (ℝ × ℝ × Vel) × ℝ | z.2 ∈ Set.Ioc 0 z.1.1}
  let K := fun z : (ℝ × ℝ × Vel) × ℝ =>
    S z.2 (z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0) z.1.2.2
  have hD : MeasurableSet D :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hS : JointMeas S := unit_source_measurable hν hm
  have hK : Measurable K := by
    have hmap : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ =>
        (z.2, z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0, z.1.2.2)) := by
      fun_prop
    exact hS.comp hmap
  have hI : Measurable (fun p : ℝ × ℝ × Vel =>
      ∫ s : ℝ, D.indicator K (p, s)) :=
    (show StronglyMeasurable
      (Function.uncurry (fun (p : ℝ × ℝ × Vel) (s : ℝ) =>
        D.indicator K (p, s))) from
          (hK.indicator hD).stronglyMeasurable).integral_prod_right.measurable
  have hEq : (fun p : ℝ × ℝ × Vel =>
      ∫ s in Set.Ioc 0 p.1, K (p, s)) =
      (fun p : ℝ × ℝ × Vel => ∫ s : ℝ, D.indicator K (p, s)) := by
    funext p
    rw [← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Set.Ioc 0 p.1
    · have hh : (p, s) ∈ D := hs
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem hh]
    · have hh : (p, s) ∉ D := hs
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hh]
  have hI' : Measurable (fun p : ℝ × ℝ × Vel =>
      ∫ s in Set.Ioc 0 p.1, K (p, s)) := hEq.symm ▸ hI
  have h0 : Measurable (fun p : ℝ × ℝ × Vel =>
      F 0 (p.2.1 - p.1 * p.2.2 0) p.2.2) := by
    have hmap : Measurable (fun p : ℝ × ℝ × Vel =>
        ((0 : ℝ), p.2.1 - p.1 * p.2.2 0, p.2.2)) := by fun_prop
    exact hm.comp hmap
  have hv : Measurable (fun p : ℝ × ℝ × Vel => ν p.2.2 / ε) :=
    (hν.comp measurable_snd.snd).div_const ε
  exact (hv.mul measurable_fst).neg.exp.mul (h0.add hI')

private lemma unit_damp_zero (ν : Vel → ℝ) (ε : ℝ) (F : UnitField) :
    unitDamp ν ε F 0 = F 0 := by
  funext x v
  simp [unitDamp]

private lemma unit_damp_regular {ν : Vel → ℝ} {ε : ℝ}
    (hν : Measurable ν) (heν : IsTransverselyEven ν)
    (F : UnitField) (hF : UnitRegular F) :
    UnitRegular (unitDamp ν ε F) := by
  obtain ⟨hm, hp, he⟩ := hF
  refine ⟨unit_damp_measurable hν hm, ?_, ?_⟩
  · intro t x v
    have hper (s y : ℝ) : F s (y + 1) = F s y :=
      funext (hp s y)
    have hadd (a b : ℝ) : a + 1 - b = a - b + 1 := by ring
    simp only [unitDamp, unitSource, unitRaw, hadd, hper]
  · intro t x
    have haux (R : Vel → Vel)
        (hR : ∀ v, R v 0 = v 0)
        (hνR : ∀ v, ν (R v) = ν v)
        (hFR : ∀ s y v, F s y (R v) = F s y v)
        (hQR : ∀ s y v, boltzmannQ (F s y) (F s y) (R v) =
          boltzmannQ (F s y) (F s y) v) :
        ∀ v, unitDamp ν ε F t x (R v) = unitDamp ν ε F t x v := by
      intro v
      simp only [unitDamp, unitSource, unitRaw, hR, hνR, hFR, hQR]
    constructor
    · exact haux flipV2 (fun _ => rfl) heν.1
        (fun s y => (he s y).1)
        (fun s y => (unit_collision_even (he s y)).1)
    · exact haux flipV3 (fun _ => rfl) heν.2
        (fun s y => (he s y).2)
        (fun s y => (unit_collision_even (he s y)).2)

private lemma unit_path_integrable {U : EulerState} (hU : U.IsPhysical)
    {q T B ε : ℝ} (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp))
    (hB : 0 < B) {F : UnitField} (hm : JointMeas F)
    (hb : GaussianBound U q T B F) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ p : ℝ × Vel,
      Integrable (fun s => F s (p.1 - (t - s) * p.2 0) p.2)
        (volume.restrict (Set.Ioc 0 t)) ∧
      Integrable (fun s => unitRaw ε F s (p.1 - (t - s) * p.2 0) p.2)
        (volume.restrict (Set.Ioc 0 t)) := by
  have hinv : UnitCollisionInvariant (fun _ => 1) := by
    intro v z ω hω
    rfl
  obtain ⟨J, R, hJm, hRm, _, _, hstatic⟩ :=
    unit_collision_weights hU hq hq2 hB
      (w := fun _ => 1) measurable_const
      (fun v => by simp [sq_nonneg]) hinv
  let Q := fun s x v => boltzmannQ (F s x) (F s x) v
  have hQ : JointMeas Q := band_collision_measurable hm
  let P := fun (s : ℝ) (p : ℝ × Vel) =>
    ‖F s p.1 p.2‖ ≤ J p.2 ∧ ‖Q s p.1 p.2‖ ≤ R p.2
  have hPm : MeasurableSet {z : ℝ × ℝ × Vel | P z.1 z.2} :=
    (measurableSet_le hm.norm (hJm.comp measurable_snd.snd)).inter
      (measurableSet_le hQ.norm (hRm.comp measurable_snd.snd))
  have hP (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      ∀ᵐ p : ℝ × Vel, P s p := by
    have hmap : Measurable (fun p : ℝ × Vel => (s, p)) :=
      measurable_const.prodMk measurable_id
    apply (Measure.ae_prod_iff_ae_ae (hmap hPm)).mpr
    have hvel : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
        weightQ q U.bulkVel v * |F s x v - localMaxwellian U v| ≤ B :=
      Measure.ae_ae_of_ae_prod (hb s ⟨hs.1, hs.2.trans ht.2⟩)
    filter_upwards [hvel] with x hx
    have hfx : Measurable (F s x) :=
      hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    simpa only [P, Q, one_mul] using (hstatic (F s x) hfx hx).1
  filter_upwards [band_flow_ae (P := P) (t := t) hPm hP] with p hp
  have hpath : Measurable (fun s : ℝ =>
      (s, p.1 - (t - s) * p.2 0, p.2)) := by fun_prop
  have hp' : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      P s (p.1 - (t - s) * p.2 0, p.2) :=
    hp.filter_mono (ae_mono (Measure.restrict_mono
      Set.Ioc_subset_Icc_self le_rfl))
  have hfi : Integrable (fun s => F s (p.1 - (t - s) * p.2 0) p.2)
      (volume.restrict (Set.Ioc 0 t)) :=
    (integrable_const (μ := volume.restrict (Set.Ioc 0 t)) (J p.2)).mono'
      (hm.comp hpath).aestronglyMeasurable (hp'.mono fun _ h => h.1)
  have hqi : Integrable (fun s => Q s (p.1 - (t - s) * p.2 0) p.2)
      (volume.restrict (Set.Ioc 0 t)) :=
    (integrable_const (μ := volume.restrict (Set.Ioc 0 t)) (R p.2)).mono'
      (hQ.comp hpath).aestronglyMeasurable (hp'.mono fun _ h => h.2)
  exact ⟨hfi, hqi.const_mul ε⁻¹⟩

private lemma unit_damp_fixed {U : EulerState} (hU : U.IsPhysical)
    {q T B ε : ℝ} (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp))
    (hB : 0 < B) {ν : Vel → ℝ} (hν : Measurable ν)
    (F : UnitField) (hm : JointMeas F) (hb : GaussianBound U q T B F) :
    IsSignedIntegralSolOn ε 0 T F ↔
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        unitDamp ν ε F t p.1 p.2 = F t p.1 p.2 := by
  let A := unitDamp ν ε F
  let H : UnitField := fun s x v => bandDuhamel F ε s (x, v)
  have hA : JointMeas A := unit_damp_measurable hν hm
  have hH : JointMeas H := band_duhamel_measurable hm ε
  have hduh : IsSignedIntegralSolOn ε 0 T F ↔
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        F t p.1 p.2 = H t p.1 p.2 := by
    constructor
    · intro h t ht
      filter_upwards [h t ht] with p hp
      rw [sub_zero, intervalIntegral.integral_of_le ht.1] at hp
      exact hp
    · intro h t ht
      filter_upwards [h t ht] with p hp
      rw [sub_zero, intervalIntegral.integral_of_le ht.1]
      exact hp
  have hpath {G : UnitField} (hG : JointMeas G)
      (he : ∀ s ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        F s p.1 p.2 = G s p.1 p.2)
      (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        F s (p.1 - (t - s) * p.2 0) p.2 =
          G s (p.1 - (t - s) * p.2 0) p.2 := by
    have hset : MeasurableSet {z : ℝ × ℝ × Vel |
        F z.1 z.2.1 z.2.2 = G z.1 z.2.1 z.2.2} :=
      measurableSet_eq_fun hm hG
    have hh := band_flow_ae
      (P := fun s p => F s p.1 p.2 = G s p.1 p.2) (t := t) hset
      (fun s hs => he s ⟨hs.1, hs.2.trans ht.2⟩)
    filter_upwards [hh] with p hp
    exact hp.filter_mono (ae_mono (Measure.restrict_mono
      Set.Ioc_subset_Icc_self le_rfl))
  have hcompare (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∀ᵐ p : ℝ × Vel,
        ((∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
          F s (p.1 - (t - s) * p.2 0) p.2 =
            H s (p.1 - (t - s) * p.2 0) p.2) ∨
         (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
          F s (p.1 - (t - s) * p.2 0) p.2 =
            A s (p.1 - (t - s) * p.2 0) p.2)) →
          A t p.1 p.2 = H t p.1 p.2 := by
    filter_upwards [unit_path_integrable (ε := ε) hU hq hq2 hB hm hb ht]
      with p hi
    intro he
    let X := fun s => p.1 - (t - s) * p.2 0
    let f := fun s => F s (X s) p.2
    let h := fun s => unitRaw ε F s (X s) p.2
    let a := F 0 (p.1 - t * p.2 0) p.2
    let c := ν p.2 / ε
    have hx0 (s : ℝ) : X s - s * p.2 0 = p.1 - t * p.2 0 := by
      unfold X
      ring
    have hxu (s u : ℝ) : X s - (s - u) * p.2 0 = X u := by
      unfold X
      ring
    have hHrepr (s : ℝ) :
        H s (X s) p.2 = a + ∫ u in Set.Ioc 0 s, h u := by
      simp only [H, bandDuhamel, hx0, hxu, a, h, unitRaw, integral_const_mul]
    have hArepr (s : ℝ) :
        A s (X s) p.2 = Real.exp (-(c * s)) *
          (a + ∫ u in Set.Ioc 0 s, Real.exp (c * u) * (h u + c * f u)) := by
      simp only [A, unitDamp, unitSource, hx0, hxu, a, h, f, c]
    have htest :
        (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
          f s = a + ∫ u in Set.Ioc 0 s, h u) ∨
        (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
          f s = Real.exp (-(c * s)) *
            (a + ∫ u in Set.Ioc 0 s, Real.exp (c * u) * (h u + c * f u))) := by
      rcases he with he | he
      · left
        filter_upwards [he] with s hs
        exact hs.trans (hHrepr s)
      · right
        filter_upwards [he] with s hs
        exact hs.trans (hArepr s)
    have hh := unit_factor_identity (t := t) (a := a) (c := c)
      (f := f) (h := h) ht.1 hi.1 hi.2 htest
    have hfinal := (hArepr t).trans (hh.trans (hHrepr t).symm)
    have hxt : X t = p.1 := by simp [X]
    rwa [hxt] at hfinal
  rw [hduh]
  constructor
  · intro h t ht
    filter_upwards [h t ht, hpath hH h t ht, hcompare t ht]
      with p hp hflow hcmp
    exact (hcmp (Or.inl hflow)).trans hp.symm
  · intro h t ht
    have h' : ∀ s ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        F s p.1 p.2 = A s p.1 p.2 :=
      fun s hs => (h s hs).mono fun _ h => h.symm
    filter_upwards [h' t ht, hpath hA h' t ht, hcompare t ht]
      with p hp hflow hcmp
    exact hp.trans (hcmp (Or.inr hflow))

private noncomputable def unitBoostedQ (ν : Vel → ℝ)
    (f : Vel → ℝ) (v : Vel) : ℝ :=
  boltzmannQ f f v + ν v * f v

private def UnitCollisionLip (U : EulerState) (q g r : ℝ)
    (ν : Vel → ℝ) : Prop :=
  ∀ {f h : Vel → ℝ} {D : ℝ}, 0 ≤ D →
    Measurable f → Measurable h →
    (∀ᵐ v : Vel, weightQ q U.bulkVel v *
      |f v - localMaxwellian U v| ≤ r) →
    (∀ᵐ v : Vel, weightQ q U.bulkVel v *
      |h v - localMaxwellian U v| ≤ r) →
    (∀ᵐ v : Vel, weightQ q U.bulkVel v * |f v - h v| ≤ D) →
    ∀ᵐ v : Vel, weightQ q U.bulkVel v *
      |unitBoostedQ ν f v - unitBoostedQ ν h v| ≤
        (ν v + g) * (D / 2)

private lemma unit_collision_lipschitz {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ g > 0, ∃ r > 0, ∃ m > 0, ∃ ν : Vel → ℝ,
      Measurable ν ∧ IsTransverselyEven ν ∧
      (∀ v, m * (1 + |v 0|) ≤ ν v + g) ∧
      UnitCollisionLip U q g r ν := by
  let μ := localMaxwellian U
  let ν := collFreq μ
  obtain ⟨r, hr, C, hC, hlip⟩ := slab_velocity_lipschitz hU hq1 hq2
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have hνm : Measurable ν := slab_freq_meas hμm
  have hνe : IsTransverselyEven ν := by
    constructor
    · intro v
      have he1 : ∀ u : Vel, unitReflection 1 u = flipV2 u := by
        intro u
        ext j
        simp [unit_reflection_apply, flipV2]
      have hμ1 : ∀ u : Vel, μ (unitReflection 1 u) = μ u := fun u => by
        rw [he1 u]
        exact (localMaxwellian_isTransverselyEven U).1 u
      rw [← he1 v]
      exact slab_freq_isometry (unitReflection 1) hμ1 v
    · intro v
      have he2 : ∀ u : Vel, unitReflection 2 u = flipV3 u := by
        intro u
        ext j
        simp [unit_reflection_apply, flipV3]
      have hμ2 : ∀ u : Vel, μ (unitReflection 2 u) = μ u := fun u => by
        rw [he2 u]
        exact (localMaxwellian_isTransverselyEven U).2 u
      rw [← he2 v]
      exact slab_freq_isometry (unitReflection 2) hμ2 v
  let g := 2 * C
  have hg : 0 < g := by positivity
  let m := nuLowerConst U / (2 * (1 + |U.bulkVel|))
  have hpos : 0 < 1 + |U.bulkVel| := by positivity
  have hnu : 0 < nuLowerConst U := nuLowerConst_pos hU
  have hm : 0 < m := div_pos hnu (by positivity)
  have hlow (v : Vel) : nuLowerConst U ≤ ν v := by
    have h1 : (1 : ℝ) ≤ velBracket (v - U.bulkVel • e1) := by
      unfold velBracket
      exact Real.one_le_sqrt.mpr (by linarith [sq_nonneg ‖v - U.bulkVel • e1‖])
    exact (le_mul_of_one_le_right hnu.le h1).trans (lem_nu_bounds_boosted hU v).1
  refine ⟨g, hg, r, hr, m, hm, ν, hνm, hνe, ?_, ?_⟩
  · intro v
    have hb := (lem_nu_bounds_boosted hU v).2.2
    have hm1 : m ≤ ν v / 2 := by
      have hle : m ≤ nuLowerConst U / 2 := by
        dsimp only [m]
        exact div_le_div_of_nonneg_left hnu.le (by norm_num) (by linarith [abs_nonneg U.bulkVel])
      linarith [hlow v]
    have hm2 : m * |v 0| ≤ ν v / 2 := by
      have h3 := mul_le_mul_of_nonneg_left hb hm.le
      have hc : m * ((nuLowerConst U)⁻¹ * (1 + |U.bulkVel|) * ν v) = ν v / 2 := by
        dsimp only [m]
        field_simp [hnu.ne', hpos.ne']
      linarith [h3, hc]
    linarith [hg]
  · intro f h D hD hf hh hbf hbh hdiff
    filter_upwards [hlip f h D hD hf hh hbf hbh hdiff] with v hv
    have hνnn : 0 ≤ ν v := hnu.le.trans (hlow v)
    have heq : unitBoostedQ ν f v - unitBoostedQ ν h v =
        boltzmannQ f f v - boltzmannQ h h v + ν v * (f v - h v) := by
      unfold unitBoostedQ
      ring
    rw [heq]
    apply hv.trans
    dsimp only [g]
    nlinarith

private lemma unit_decay_integral {s t b w d z x y : ℝ}
    {f h : ℝ → ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (hw : 0 < w) (hd : 0 ≤ d)
    (hz : Real.exp (-(b * t)) ≤ z * Real.exp (-(b * s)))
    (hf : Integrable f (volume.restrict (Set.Ioc 0 t)))
    (hh : Integrable h (volume.restrict (Set.Ioc 0 t)))
    (hbound : ∀ᵐ u ∂volume.restrict (Set.Ioc s t),
      ‖w * (f u - h u)‖ ≤ Real.exp (b * u) * b * (d / 2)) :
    Real.exp (-(b * t)) *
        (w * |(x + ∫ u in Set.Ioc 0 t, f u) -
          (y + ∫ u in Set.Ioc 0 t, h u)|) ≤
      z * (Real.exp (-(b * s)) *
        (w * |(x + ∫ u in Set.Ioc 0 s, f u) -
          (y + ∫ u in Set.Ioc 0 s, h u)|)) + d / 2 := by
  let S := Set.Ioc (0 : ℝ) s
  let I := Set.Ioc s t
  let T := Set.Ioc (0 : ℝ) t
  have hS : S ⊆ T := fun _ h => ⟨h.1, h.2.trans hst⟩
  have hI : I ⊆ T := fun _ h => ⟨hs.trans_lt h.1, h.2⟩
  have hdis : Disjoint S I := by
    apply Set.disjoint_left.mpr
    intro u hu hv
    exact (not_lt_of_ge hu.2) hv.1
  have hunion : S ∪ I = T := by
    ext u
    constructor
    · rintro (hu | hu)
      · exact hS hu
      · exact hI hu
    · intro hu
      rcases le_or_gt u s with h | h
      · exact Or.inl ⟨hu.1, h⟩
      · exact Or.inr ⟨h, hu.2⟩
  have hsplit (k : ℝ → ℝ) (hk : IntegrableOn k T) :
      (∫ u in T, k u) = (∫ u in S, k u) + ∫ u in I, k u := by
    rw [← hunion]
    exact setIntegral_union hdis measurableSet_Ioc
      (hk.mono_set hS) (hk.mono_set hI)
  have hfI : IntegrableOn f I volume :=
    (show IntegrableOn f T volume from hf).mono_set hI
  have hhI : IntegrableOn h I volume :=
    (show IntegrableOn h T volume from hh).mono_set hI
  have hcont : Continuous (fun u : ℝ => Real.exp (b * u) * b * (d / 2)) :=
    by fun_prop
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (b * u) * b * (d / 2)) I :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hsmall := unit_norm_integral_bound
    (f := fun u => w * (f u - h u)) hdom hbound
  rw [integral_const_mul, integral_sub hfI hhI, integral_mul_const,
    unit_exp_integral b hst, Real.norm_eq_abs, abs_mul,
    abs_of_pos hw] at hsmall
  let X := (x + ∫ u in S, f u) - (y + ∫ u in S, h u)
  let Y := (∫ u in I, f u) - ∫ u in I, h u
  have htri : w * |X + Y| ≤ w * |X| + w * |Y| := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le
  have htail : Real.exp (-(b * t)) * (w * |Y|) ≤ d / 2 := by
    calc
      _ ≤ Real.exp (-(b * t)) *
          ((Real.exp (b * t) - Real.exp (b * s)) * (d / 2)) :=
        mul_le_mul_of_nonneg_left hsmall (Real.exp_pos _).le
      _ ≤ Real.exp (-(b * t)) * (Real.exp (b * t) * (d / 2)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (sub_le_self _ (Real.exp_pos _).le) (by positivity))
          (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hdiff : (x + ∫ u in T, f u) - (y + ∫ u in T, h u) = X + Y := by
    rw [hsplit f hf, hsplit h hh]
    unfold X Y
    ring
  rw [hdiff]
  apply (mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le).trans
  rw [mul_add]
  apply add_le_add _ htail
  rw [← mul_assoc z]
  exact mul_le_mul_of_nonneg_right hz (mul_nonneg hw.le (abs_nonneg _))

private lemma unit_attenuation {m ε s t v n g : ℝ}
    (hm : 0 < m) (hε : 0 < ε) (hst : s ≤ t)
    (hn : m * (1 + |v|) ≤ n + g) :
    Real.exp (-((n + g) / ε * t)) ≤
      (if ε ≤ (1 + |v|) * (t - s) then Real.exp (-m) else 1) *
        Real.exp (-((n + g) / ε * s)) := by
  have hng : 0 < n + g :=
    lt_of_lt_of_le (mul_pos hm (by positivity)) hn
  have hpos : 0 < (n + g) / ε := div_pos hng hε
  split
  next hlong =>
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hrate : m ≤ (n + g) / ε * (t - s) := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hε).mpr
      calc
        _ ≤ m * ((1 + |v|) * (t - s)) :=
          mul_le_mul_of_nonneg_left hlong hm.le
        _ = m * (1 + |v|) * (t - s) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hst)
    linarith
  next =>
    rw [one_mul]
    exact Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_left hst hpos.le))

private lemma unit_weight_damp (U : EulerState) (q g ε n t : ℝ)
    (v : Vel) (x y : ℝ) :
    unitWeight U q g ε t v *
        |Real.exp (-(n / ε * t)) * x - Real.exp (-(n / ε * t)) * y| =
      Real.exp (-((n + g) / ε * t)) *
        (weightQ q U.bulkVel v * |x - y|) := by
  rw [← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  unfold unitWeight
  have he : -((n + g) / ε * t) = -(g * t / ε) + -(n / ε * t) := by
    ring
  rw [he, Real.exp_add]
  ring

private lemma unit_source_difference {U : EulerState}
    {q g ε d u : ℝ} (hε : 0 < ε) {ν : Vel → ℝ}
    {F G : UnitField} {x : ℝ} {v : Vel}
    (h : unitWeight U q g ε u v *
      |unitBoostedQ ν (F u x) v - unitBoostedQ ν (G u x) v| ≤
        (ν v + g) * (d / 2)) :
    ‖weightQ q U.bulkVel v *
      (unitSource ν ε F u x v - unitSource ν ε G u x v)‖ ≤
      Real.exp ((ν v + g) / ε * u) * ((ν v + g) / ε) * (d / 2) := by
  let b := (ν v + g) / ε
  let w := weightQ q U.bulkVel v
  let a := unitBoostedQ ν (F u x) v - unitBoostedQ ν (G u x) v
  have hw : 0 < w := Real.exp_pos _
  have he : unitSource ν ε F u x v - unitSource ν ε G u x v =
      Real.exp (ν v / ε * u) * ε⁻¹ * a := by
    unfold unitSource unitRaw a unitBoostedQ
    ring
  have hexp : Real.exp (ν v / ε * u) =
      Real.exp (b * u) * Real.exp (-(g * u / ε)) := by
    rw [← Real.exp_add]
    congr 1
    unfold b
    ring
  rw [he, Real.norm_eq_abs, abs_mul, abs_of_pos hw,
    abs_mul, abs_of_pos (mul_pos (Real.exp_pos _) (inv_pos.mpr hε)), hexp]
  calc
    _ = (Real.exp (b * u) * ε⁻¹) *
        (unitWeight U q g ε u v * |a|) := by
      unfold unitWeight w
      ring
    _ ≤ (Real.exp (b * u) * ε⁻¹) * ((ν v + g) * (d / 2)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by unfold b; ring

private lemma unit_local_collision {U : EulerState}
    {q g ε T r d : ℝ} {ν : Vel → ℝ}
    (hν : Measurable ν) (hlip : UnitCollisionLip U q g r ν)
    {F G : UnitField} (hF : JointMeas F) (hG : JointMeas G)
    (hbF : GaussianBound U q T r F) (hbG : GaussianBound U q T r G)
    {I : Set ℝ} (hI : MeasurableSet I) (hd : 0 ≤ d)
    (hc : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ I →
      unitWeight U q g ε t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ d)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Set.Icc 0 t),
      p.1 - (t - s) * p.2 0 ∈ I →
      unitWeight U q g ε s p.2 *
        |unitBoostedQ ν (F s (p.1 - (t - s) * p.2 0)) p.2 -
          unitBoostedQ ν (G s (p.1 - (t - s) * p.2 0)) p.2| ≤
            (ν p.2 + g) * (d / 2) := by
  let P := fun (s : ℝ) (p : ℝ × Vel) =>
    p.1 ∈ I → unitWeight U q g ε s p.2 *
      |unitBoostedQ ν (F s p.1) p.2 - unitBoostedQ ν (G s p.1) p.2| ≤
        (ν p.2 + g) * (d / 2)
  have hboost {H : UnitField} (hH : JointMeas H) :
      Measurable (fun p : ℝ × ℝ × Vel =>
        unitBoostedQ ν (H p.1 p.2.1) p.2.2) :=
    (band_collision_measurable hH).add ((hν.comp measurable_snd.snd).mul hH)
  have hW : Measurable (fun p : ℝ × ℝ × Vel =>
      unitWeight U q g ε p.1 p.2.2) := by
    unfold unitWeight weightQ
    fun_prop
  have hPm : MeasurableSet {p : ℝ × ℝ × Vel | P p.1 p.2} := by
    have hleft := hW.mul (continuous_abs.measurable.comp
      ((hboost hF).sub (hboost hG)))
    have hright : Measurable (fun p : ℝ × ℝ × Vel =>
        (ν p.2.2 + g) * (d / 2)) :=
      ((hν.comp measurable_snd.snd).add measurable_const).mul measurable_const
    have hset : MeasurableSet {p : ℝ × ℝ × Vel | p.2.1 ∈ I} :=
      measurable_snd.fst hI
    simp only [P, imp_iff_not_or]
    exact hset.compl.union (measurableSet_le hleft hright)
  apply band_flow_ae (P := P) hPm
  intro s hs
  have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
  have hmap : Measurable (fun p : ℝ × Vel => (s, p)) :=
    measurable_const.prodMk measurable_id
  apply (Measure.ae_prod_iff_ae_ae (hmap hPm)).mpr
  have hbf : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      weightQ q U.bulkVel v * |F s x v - localMaxwellian U v| ≤ r :=
    Measure.ae_ae_of_ae_prod (hbF s hsT)
  have hbg : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      weightQ q U.bulkVel v * |G s x v - localMaxwellian U v| ≤ r :=
    Measure.ae_ae_of_ae_prod (hbG s hsT)
  have hclose : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, x ∈ I →
      unitWeight U q g ε s v * |F s x v - G s x v| ≤ d :=
    Measure.ae_ae_of_ae_prod (hc s hsT)
  filter_upwards [hbf, hbg, hclose] with x hx hy hz
  by_cases hxI : x ∈ I
  · let E := Real.exp (-(g * s / ε))
    have hE : 0 < E := Real.exp_pos _
    have hfm : Measurable (F s x) :=
      hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hgm : Measurable (G s x) :=
      hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hdiff : ∀ᵐ v : Vel,
        weightQ q U.bulkVel v * |F s x v - G s x v| ≤ d / E := by
      filter_upwards [hz] with v hv
      apply (le_div_iff₀ hE).mpr
      rw [mul_comm, ← mul_assoc]
      exact hv hxI
    have hq := hlip (div_nonneg hd hE.le) hfm hgm hx hy hdiff
    filter_upwards [hq] with v hv
    intro _
    change E * weightQ q U.bulkVel v *
        |unitBoostedQ ν (F s x) v - unitBoostedQ ν (G s x) v| ≤ _
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left hv hE.le).trans
    have hcancel : E * (d / E) = d := mul_div_cancel₀ _ hE.ne'
    apply le_of_eq
    calc
      E * ((ν v + g) * (d / E / 2)) = (ν v + g) * ((E * (d / E)) / 2) := by ring
      _ = (ν v + g) * (d / 2) := by rw [hcancel]
  · filter_upwards with v
    exact fun h => (hxI h).elim

private lemma unit_damp_stable {U : EulerState} (hU : U.IsPhysical)
    {q g ε T r m : ℝ} (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp))
    (hε : 0 < ε) (hr : 0 < r) (hm : 0 < m)
    {ν : Vel → ℝ} (hν : Measurable ν)
    (hνlow : ∀ v, m * (1 + |v 0|) ≤ ν v + g)
    (hlip : UnitCollisionLip U q g r ν) :
    UnitStable U q g ε T r (Real.exp (-m)) (unitDamp ν ε) := by
  intro F G hF hG hbF hbG I d hI hd hc s t hs hst ht
  have ht' : t ∈ Set.Icc 0 T := ⟨hs.trans hst, ht⟩
  have hflow := unit_local_collision hν hlip hF hG hbF hbG hI hd hc ht'
  have hiF := unit_path_integrable (ε := ε) hU hq hq2 hr hF hbF ht'
  have hiG := unit_path_integrable (ε := ε) hU hq hq2 hr hG hbG ht'
  filter_upwards [hflow, hiF, hiG] with p hloc hf hg
  intro hpath
  let v := p.2
  let X := fun u => p.1 - (t - u) * v 0
  let f := fun u => unitSource ν ε F u (X u) v
  let h := fun u => unitSource ν ε G u (X u) v
  let w := weightQ q U.bulkVel v
  let b := (ν v + g) / ε
  let z := if ε ≤ (1 + |v 0|) * (t - s) then Real.exp (-m) else 1
  let x := F 0 (p.1 - t * v 0) v
  let y := G 0 (p.1 - t * v 0) v
  have hw : 0 < w := Real.exp_pos _
  have hz : Real.exp (-(b * t)) ≤ z * Real.exp (-(b * s)) :=
    unit_attenuation hm hε hst (hνlow v)
  have hfi : Integrable f (volume.restrict (Set.Ioc 0 t)) :=
    unit_exp_integrable (ν v / ε) (hf.2.add (hf.1.const_mul (ν v / ε)))
  have hhi : Integrable h (volume.restrict (Set.Ioc 0 t)) :=
    unit_exp_integrable (ν v / ε) (hg.2.add (hg.1.const_mul (ν v / ε)))
  have hsub : Set.Ioc s t ⊆ Set.Icc 0 t :=
    fun _ h => ⟨hs.trans h.1.le, h.2⟩
  have hbound : ∀ᵐ u ∂volume.restrict (Set.Ioc s t),
      ‖w * (f u - h u)‖ ≤ Real.exp (b * u) * b * (d / 2) := by
    have hloc' := hloc.filter_mono
      (ae_mono (Measure.restrict_mono hsub le_rfl))
    filter_upwards [hloc', ae_restrict_mem measurableSet_Ioc] with u hu hmem
    exact unit_source_difference hε (hu (hpath u ⟨hmem.1.le, hmem.2⟩))
  have hdec := unit_decay_integral (x := x) (y := y)
    hs hst hw hd hz hfi hhi hbound
  have hx0 (u : ℝ) : X u - u * v 0 = p.1 - t * v 0 := by
    unfold X
    ring
  have hxu (u a : ℝ) : X u - (u - a) * v 0 = X a := by
    unfold X
    ring
  have hrepr (u : ℝ) :
      unitWeight U q g ε u v *
        |unitDamp ν ε F u (X u) v - unitDamp ν ε G u (X u) v| =
      Real.exp (-(b * u)) *
        (w * |(x + ∫ a in Set.Ioc 0 u, f a) -
          (y + ∫ a in Set.Ioc 0 u, h a)|) := by
    unfold unitDamp
    rw [unit_weight_damp]
    simp only [hx0, hxu, b, w, x, y, f, h]
  have hfinal :
      unitWeight U q g ε t v *
          |unitDamp ν ε F t (X t) v - unitDamp ν ε G t (X t) v| ≤
        z * (unitWeight U q g ε s v *
          |unitDamp ν ε F s (X s) v - unitDamp ν ε G s (X s) v|) + d / 2 := by
    rw [hrepr t, hrepr s]
    exact hdec
  rw [show X t = p.1 by simp [X]] at hfinal
  exact hfinal

private lemma unit_damped_parameters {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ g > 0, ∃ r > 0, ∃ a ∈ Set.Ico (0 : ℝ) 1,
      ∀ {T ε : ℝ}, 0 < T → 0 < ε → ε ≤ 1 →
      ∃ A : UnitField → UnitField,
        (∀ F, UnitRegular F → UnitRegular (A F)) ∧
        (∀ F, A F 0 = F 0) ∧
        (∀ F, JointMeas F → GaussianBound U q T r F →
          (IsSignedIntegralSolOn ε 0 T F ↔
            ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              A F t p.1 p.2 = F t p.1 p.2)) ∧
        UnitStable U q g ε T r a A := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨g, hg, r, hr, m, hm, ν, hν, heν, hlow, hlip⟩ :=
    unit_collision_lipschitz hU hq1 hq2
  have ha : Real.exp (-m) ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (neg_neg_of_pos hm)⟩
  refine ⟨g, hg, r, hr, Real.exp (-m), ha, ?_⟩
  intro T ε hT hε hε1
  refine ⟨unitDamp ν ε, unit_damp_regular hν heν,
    unit_damp_zero ν ε, ?_, ?_⟩
  · intro F hF hb
    exact unit_damp_fixed hU hq hq2 hr hν F hF hb
  · exact unit_damp_stable hU hq hq2 hε hr hm hν hlow hlip

private noncomputable abbrev unitSpaceMeasure : Measure (ℝ × Vel) :=
  ((volume : Measure ℝ).restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))).prod
    (volume : Measure Vel)

private lemma unit_space_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) :
    ∀ᵐ p ∂unitSpaceMeasure, P p := by
  obtain ⟨s, hs, ha, hsub⟩ := unit_ae_set h
  have hsec : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, (x, v) ∈ s :=
    Measure.ae_ae_of_ae_prod ha
  have hh : ∀ᵐ p ∂unitSpaceMeasure, p ∈ s := by
    apply (Measure.ae_prod_iff_ae_ae hs).mpr
    exact ae_restrict_of_ae hsec
  filter_upwards [hh] with p hp
  exact hsub p hp

private lemma unit_space_integrable {J : Vel → ℝ} (hJ : Integrable J) :
    Integrable (fun p : ℝ × Vel => J p.2) unitSpaceMeasure := by
  have h1 : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))) :=
    integrable_const _
  simpa only [one_mul] using h1.mul_prod hJ

private lemma unit_interval_translate {f : ℝ → ℝ}
    (hp : Function.Periodic f 1) (c : ℝ) :
    (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), f (x + c)) =
      ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), f x := by
  have hab : -(1 / 2 : ℝ) ≤ 1 / 2 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_add_right]
  have hh := hp.intervalIntegral_add_eq (-(1 / 2 : ℝ) + c) (-(1 / 2 : ℝ))
  rw [show -(1 / 2 : ℝ) + c + 1 = 1 / 2 + c by ring,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hh
  exact hh

private lemma unit_space_transport {f : ℝ → Vel → ℝ} {J : Vel → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hp : ∀ x v, f (x + 1) v = f x v)
    (hJ : Integrable J)
    (hb : ∀ᵐ p : ℝ × Vel, ‖f p.1 p.2‖ ≤ J p.2) (d : ℝ) :
    Integrable (fun p : ℝ × Vel => f (p.1 - d * p.2 0) p.2)
      unitSpaceMeasure ∧
    (∫ p, f (p.1 - d * p.2 0) p.2 ∂unitSpaceMeasure) =
      ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, f x v := by
  let S := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  let g := fun p : ℝ × Vel => f (p.1 - d * p.2 0) p.2
  have hg : Measurable g := by
    have hmap : Measurable (fun p : ℝ × Vel => (p.1 - d * p.2 0, p.2)) :=
      by fun_prop
    exact hm.comp hmap
  have hgi : Integrable g unitSpaceMeasure :=
    (unit_space_integrable hJ).mono' hg.aestronglyMeasurable
      (unit_space_ae (unit_back_ae hb d))
  have hfi : Integrable (Function.uncurry f) unitSpaceMeasure :=
    (unit_space_integrable hJ).mono' hm.aestronglyMeasurable
      (unit_space_ae hb)
  refine ⟨hgi, ?_⟩
  calc
    _ = ∫ v : Vel, ∫ x in S, f (x - d * v 0) v := by
      apply integral_prod_symm
      exact hgi
    _ = ∫ v : Vel, ∫ x in S, f x v := by
      apply integral_congr_ae
      filter_upwards with v
      have hper : Function.Periodic (fun x => f x v) 1 :=
        fun x => hp x v
      simpa only [S, sub_eq_add_neg] using
        unit_interval_translate hper (-(d * v 0))
    _ = ∫ p, Function.uncurry f p ∂unitSpaceMeasure := by
      symm
      apply integral_prod_symm
      exact hfi
    _ = _ := by
      apply integral_prod
      exact hfi

private lemma unit_transport_identity {A Q : UnitField}
    {J R : Vel → ℝ} {t c : ℝ}
    (ht : 0 ≤ t) (hA : JointMeas A) (hQ : JointMeas Q)
    (hpA : IsSpatiallyPeriodic 1 A) (hpQ : IsSpatiallyPeriodic 1 Q)
    (hJ : Integrable J) (hR : Integrable R)
    (hb : ∀ s ∈ Set.Icc 0 t, ∀ᵐ p : ℝ × Vel,
      ‖A s p.1 p.2‖ ≤ J p.2 ∧ ‖Q s p.1 p.2‖ ≤ R p.2)
    (hz : ∀ s ∈ Set.Icc 0 t, ∀ᵐ x : ℝ, (∫ v : Vel, Q s x v) = 0)
    (he : ∀ᵐ p : ℝ × Vel,
      A t p.1 p.2 = A 0 (p.1 - t * p.2 0) p.2 +
        c * ∫ s in Set.Ioc 0 t, Q s (p.1 - (t - s) * p.2 0) p.2) :
    (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, A t x v) =
      ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, A 0 x v := by
  let ν := (volume : Measure ℝ).restrict (Set.Ioc 0 t)
  let Y := fun (s : ℝ) (p : ℝ × Vel) =>
    Q s (p.1 - (t - s) * p.2 0) p.2
  let Z := fun p : ℝ × Vel => A 0 (p.1 - t * p.2 0) p.2
  have hYm : Measurable (Function.uncurry Y) := by
    have hmap : Measurable (fun z : ℝ × ℝ × Vel =>
        (z.1, z.2.1 - (t - z.1) * z.2.2 0, z.2.2)) := by fun_prop
    exact hQ.comp hmap
  have hAm (s : ℝ) : Measurable (Function.uncurry (A s)) :=
    hA.comp (measurable_const.prodMk measurable_id)
  have hQm (s : ℝ) : Measurable (Function.uncurry (Q s)) :=
    hQ.comp (measurable_const.prodMk measurable_id)
  have hAt : Integrable (Function.uncurry (A t)) unitSpaceMeasure :=
    (unit_space_integrable hJ).mono' (hAm t).aestronglyMeasurable
      (unit_space_ae ((hb t ⟨ht, le_rfl⟩).mono fun _ h => h.1))
  obtain ⟨hZi, hZeq⟩ := unit_space_transport (hAm 0) (hpA 0) hJ
    ((hb 0 ⟨le_rfl, ht⟩).mono fun _ h => h.1) t
  have hYsec (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      Integrable (Y s) unitSpaceMeasure ∧
        (∫ p, Y s p ∂unitSpaceMeasure) = 0 := by
    obtain ⟨hi, heq⟩ := unit_space_transport (hQm s) (hpQ s) hR
      ((hb s hs).mono fun _ h => h.2) (t - s)
    refine ⟨hi, heq.trans ?_⟩
    have heq' : (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
        ∫ v : Vel, Q s x v) =
        ∫ _ in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (0 : ℝ) :=
      integral_congr_ae (ae_restrict_of_ae (hz s hs))
    simpa using heq'
  have hYb (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
      ∀ᵐ p ∂unitSpaceMeasure, ‖Y s p‖ ≤ R p.2 :=
    unit_space_ae (unit_back_ae
      ((hb s hs).mono fun _ h => h.2) (t - s))
  have hmem : ∀ᵐ s ∂ν, s ∈ Set.Icc 0 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact ⟨hs.1.le, hs.2⟩
  have hYi : Integrable (Function.uncurry Y) (ν.prod unitSpaceMeasure) := by
    apply (integrable_prod_iff hYm.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [hmem] with s hs
      exact (hYsec s hs).1
    · have hm : Measurable (fun s => ∫ p, ‖Y s p‖ ∂unitSpaceMeasure) :=
        hYm.norm.stronglyMeasurable.integral_prod_right.measurable
      apply (integrable_const (μ := ν)
        (∫ p : ℝ × Vel, R p.2 ∂unitSpaceMeasure)).mono'
          hm.aestronglyMeasurable
      filter_upwards [hmem] with s hs
      change ‖∫ p, ‖Y s p‖ ∂unitSpaceMeasure‖ ≤
        ∫ p : ℝ × Vel, R p.2 ∂unitSpaceMeasure
      rw [Real.norm_eq_abs, abs_of_nonneg
        (integral_nonneg (fun p => norm_nonneg (Y s p)))]
      exact integral_mono_ae (hYsec s hs).1.norm
        (unit_space_integrable hR) (hYb s hs)
  have hYzero : (∫ p, (∫ s, Y s p ∂ν) ∂unitSpaceMeasure) = 0 := by
    calc
      _ = ∫ z, Function.uncurry Y z ∂ν.prod unitSpaceMeasure := by
        symm
        apply integral_prod_symm
        exact hYi
      _ = ∫ s, (∫ p, Y s p ∂unitSpaceMeasure) ∂ν := by
        apply integral_prod
        exact hYi
      _ = ∫ _ : ℝ, (0 : ℝ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hmem] with s hs
        exact (hYsec s hs).2
      _ = 0 := by simp
  have hI : Integrable (fun p => ∫ s, Y s p ∂ν) unitSpaceMeasure :=
    hYi.integral_prod_right
  have hZ : Integrable Z unitSpaceMeasure := hZi
  calc
    _ = ∫ p, Function.uncurry (A t) p ∂unitSpaceMeasure := by
      symm
      apply integral_prod
      exact hAt
    _ = ∫ p, Z p + c * (∫ s, Y s p ∂ν) ∂unitSpaceMeasure :=
      integral_congr_ae (unit_space_ae he)
    _ = ∫ p, Z p ∂unitSpaceMeasure := by
      rw [integral_add hZ (hI.const_mul c), integral_const_mul,
        hYzero, mul_zero, add_zero]
    _ = _ := hZeq

private lemma unit_weighted_conservation {U : EulerState} (hU : U.IsPhysical)
    {q T ε B : ℝ}
    (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp)) (hB : 0 < B)
    {F : UnitField} (hm : JointMeas F) (hp : IsSpatiallyPeriodic 1 F)
    (hs : IsSignedIntegralSolOn ε 0 T F)
    (hb : GaussianBound U q T B F)
    {w : Vel → ℝ} (hw : Measurable w)
    (hwb : ∀ v, |w v| ≤ 1 + ‖v‖ ^ 2)
    (hinv : UnitCollisionInvariant w)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, w v * F t x v) =
      ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, w v * F 0 x v := by
  obtain ⟨J, R, hJm, hRm, hJi, hRi, hstatic⟩ :=
    unit_collision_weights hU hq hq2 hB hw hwb hinv
  let A := fun s x v => w v * F s x v
  let Q := fun s x v => w v * boltzmannQ (F s x) (F s x) v
  have hA : JointMeas A := (hw.comp measurable_snd.snd).mul hm
  have hQ : JointMeas Q :=
    (hw.comp measurable_snd.snd).mul (band_collision_measurable hm)
  have hpA : IsSpatiallyPeriodic 1 A := by
    intro s x v
    unfold A
    rw [hp s x v]
  have hpQ : IsSpatiallyPeriodic 1 Q := by
    intro s x v
    have he : F s (x + 1) = F s x := funext (hp s x)
    unfold Q
    rw [he]
  have hsec (s : ℝ) (hss : s ∈ Set.Icc 0 t) :
      ∀ᵐ x : ℝ, (∀ᵐ v : Vel, ‖A s x v‖ ≤ J v ∧ ‖Q s x v‖ ≤ R v) ∧
        (∫ v : Vel, Q s x v) = 0 := by
    have hsT : s ∈ Set.Icc 0 T := ⟨hss.1, hss.2.trans ht.2⟩
    have hvel : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
        weightQ q U.bulkVel v * |F s x v - localMaxwellian U v| ≤ B :=
      Measure.ae_ae_of_ae_prod (hb s hsT)
    filter_upwards [hvel] with x hx
    have hfx : Measurable (F s x) :=
      hm.comp (measurable_const.prodMk
        (measurable_const.prodMk measurable_id))
    exact hstatic (F s x) hfx hx
  have hbound : ∀ s ∈ Set.Icc 0 t, ∀ᵐ p : ℝ × Vel,
      ‖A s p.1 p.2‖ ≤ J p.2 ∧ ‖Q s p.1 p.2‖ ≤ R p.2 := by
    intro s hss
    have hAm : Measurable (fun p : ℝ × Vel => A s p.1 p.2) :=
      hA.comp (measurable_const.prodMk measurable_id)
    have hQm : Measurable (fun p : ℝ × Vel => Q s p.1 p.2) :=
      hQ.comp (measurable_const.prodMk measurable_id)
    have hset : MeasurableSet {p : ℝ × Vel |
        ‖A s p.1 p.2‖ ≤ J p.2 ∧ ‖Q s p.1 p.2‖ ≤ R p.2} :=
      (measurableSet_le hAm.norm (hJm.comp measurable_snd)).inter
        (measurableSet_le hQm.norm (hRm.comp measurable_snd))
    apply (Measure.ae_prod_iff_ae_ae hset).mpr
    exact (hsec s hss).mono fun _ h => h.1
  have hzero : ∀ s ∈ Set.Icc 0 t, ∀ᵐ x : ℝ, (∫ v : Vel, Q s x v) = 0 :=
    fun s hss => (hsec s hss).mono fun _ h => h.2
  apply unit_transport_identity (c := ε⁻¹) ht.1 hA hQ hpA hpQ hJi hRi
    hbound hzero
  filter_upwards [hs t ht] with p h
  rw [sub_zero, intervalIntegral.integral_of_le ht.1] at h
  unfold A Q
  rw [h, integral_const_mul]
  ring

private lemma unit_periodic_conservation {U : EulerState} (hU : U.IsPhysical)
    {q T ε B : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    (hT : 0 < T) (hε : 0 < ε) (hB : 0 < B)
    {F : UnitField} (hm : JointMeas F) (hp : IsSpatiallyPeriodic 1 F)
    (hs : IsSignedIntegralSolOn ε 0 T F)
    (hb : GaussianBound U q T B F) :
    Conserves 1 T F (F 0) := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  have hcoord (v : Vel) : |v 0| ≤ 1 + ‖v‖ ^ 2 := by
    have he : ‖v‖ ^ 2 = ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    rw [Real.norm_eq_abs (v 0)] at he
    nlinarith [sq_nonneg ‖v 1‖, sq_nonneg ‖v 2‖, sq_nonneg (|v 0| - 1)]
  have hinv₁ : UnitCollisionInvariant (fun _ => 1) := by
    intro v z ω hω
    rfl
  have hinv₂ : UnitCollisionInvariant (fun v => v 0) := by
    intro v z ω hω
    exact congrArg (fun u : Vel => u 0)
      (elasticPostVel_add_elasticPostVelStar v z ω)
  have hinv₃ : UnitCollisionInvariant (fun v => ‖v‖ ^ 2) := by
    intro v z ω hω
    exact norm_sq_elasticPostVel_add_norm_sq v z hω
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · have h := unit_weighted_conservation hU hq hq2 hB hm hp hs hb
      (w := fun _ => 1) measurable_const
      (fun v => by simp [sq_nonneg]) hinv₁ ht
    simpa only [one_mul] using h
  · exact unit_weighted_conservation hU hq hq2 hB hm hp hs hb
      (w := fun v => v 0) (by fun_prop) hcoord hinv₂ ht
  · exact unit_weighted_conservation hU hq hq2 hB hm hp hs hb
      (w := fun v => ‖v‖ ^ 2) (by fun_prop)
      (fun v => by
        rw [abs_of_nonneg (sq_nonneg _)]
        linarith) hinv₃ ht

private lemma unit_correct_shift {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    {B : ℝ} (hB : 0 < B) :
    ∃ g > 0, ∃ b₀ > 0, ∀ {b T ε : ℝ},
      0 < b → b ≤ b₀ → 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {G : ℝ → ℝ → Vel → ℝ},
        JointMeas G → IsMildSolOn ε 0 T G →
        (∀ t x, IsTransverselyEven (G t x)) →
        GaussianBound U q T b G →
        (∀ x ∈ Set.Icc (-1 : ℝ) 0, ∀ v, G 0 (x + 1) v = G 0 x v) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 2 →
          weightQ q U.bulkVel p.2 * |G t (p.1 + 1) p.2 - G t p.1 p.2| ≤
            4 * b * Real.exp (-((g * T + 1) / ε))) →
        ∃ F : ℝ → ℝ → Vel → ℝ,
          JointMeas F ∧ IsSpatiallyPeriodic 1 F ∧
          IsSignedIntegralSolOn ε 0 T F ∧
          (∀ t x, IsTransverselyEven (F t x)) ∧
          (∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (0 : ℝ) 1 →
            F 0 p.1 p.2 = G 0 p.1 p.2) ∧
          GaussianBound U q T B F ∧
          Conserves 1 T F (F 0) := by
  obtain ⟨g, hg, r, hr, a, ha, hparameters⟩ :=
    unit_damped_parameters hU hq1 hq2
  let m := min B r
  let C := 24 / (1 - a) + 1
  have hm : 0 < m := lt_min hB hr
  have hma : 0 < 1 - a := sub_pos.mpr ha.2
  have hC : 0 < C := by unfold C; positivity
  have hC1 : 1 ≤ C := by
    unfold C
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨g, hg, m / C, div_pos hm hC, ?_⟩
  intro b T ε hb hb₀ hT hε hε1 G hG hsG heG hbG h0 hshift
  obtain ⟨A, hreg, hzero, hfixed, hstable⟩ :=
    hparameters hT hε hε1
  let W := unitWeight U q g ε
  let P := unitWrap G
  let e := 4 * b * Real.exp (-((g * T + 1) / ε))
  let D := 3 * e / (1 - a)
  have he : 0 < e := by unfold e; positivity
  have hD : 0 < D := by unfold D; positivity
  have hw (t : ℝ) (v : Vel) : 0 < W t v :=
    unitWeight_pos _ _ _ _ _ _
  have hbudget : a * D + 3 * e ≤ D := by
    have hh : D * (1 - a) = 3 * e := div_mul_cancel₀ _ hma.ne'
    linarith
  have hbC : b * C ≤ m := (le_div_iff₀ hC).mp hb₀
  have hbm : b ≤ m := (le_mul_of_one_le_right hb.le hC1).trans hbC
  have hbr : b ≤ r := hbm.trans (min_le_right _ _)
  have hbig : 2 * D * Real.exp (g * T / ε) + b ≤ m := by
    have hexp : Real.exp (-((g * T + 1) / ε)) *
        Real.exp (g * T / ε) ≤ 1 := by
      rw [← Real.exp_add]
      apply Real.exp_le_one_iff.mpr
      have hh := div_le_div_of_nonneg_right
        (show g * T ≤ g * T + 1 by linarith) hε.le
      linarith
    calc
      _ = (24 / (1 - a) * b) *
          (Real.exp (-((g * T + 1) / ε)) * Real.exp (g * T / ε)) + b := by
        unfold D e
        ring
      _ ≤ 24 / (1 - a) * b + b :=
        add_le_add_left (mul_le_of_le_one_right (by positivity) hexp) _
      _ = b * C := by unfold C; ring
      _ ≤ m := hbC
  have hP : UnitRegular P := unit_wrap_regular hG heG
  have hbP : GaussianBound U q T b P := unit_wrap_bound hbG
  have hPr := gaussianBound_mono hbP hbr
  have hGr := gaussianBound_mono hbG hbr
  have hnear : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Ico (-1 : ℝ) 2 →
      W t p.2 * |P t p.1 p.2 - G t p.1 p.2| ≤ e := by
    apply unit_wrap_near he.le
    intro t ht
    filter_upwards [hshift t ht] with p hp
    intro hx
    have hexp : Real.exp (-(g * t / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (div_nonneg (mul_nonneg hg.le ht.1) hε.le))
    unfold W unitWeight
    rw [mul_assoc]
    exact (mul_le_of_le_one_left
      (mul_nonneg (Real.exp_pos _).le (abs_nonneg _)) hexp).trans (hp hx)
  have hstart : UnitClose W T D (A P) P :=
    unit_first_step hε hε1 ha.1 ha.2 he.le hD.le hbudget hstable hzero
      hP (hreg P hP) hG hPr hGr ((hfixed G hG hGr).mp hsG.2) hnear
  have hball {H : UnitField} (hc : UnitClose W T (2 * D) H P) :
      GaussianBound U q T m H :=
    gaussianBound_mono
      (unit_close_gaussian hg hε (by positivity : 0 ≤ 2 * D) hc hbP)
      hbig
  have hcontract : ∀ {F H : UnitField} {c : ℝ}, 0 ≤ c →
      UnitRegular F → UnitRegular H →
      F 0 = P 0 → H 0 = P 0 →
      UnitClose W T (2 * D) F P → UnitClose W T (2 * D) H P →
      UnitClose W T c F H → UnitClose W T (c / 2) (A F) (A H) := by
    intro F H c hc hF hH hF0 hH0 hFP hHP hFH
    exact unit_global_step hstable hzero hF.1 hH.1
      (gaussianBound_mono (hball hFP) (min_le_right _ _))
      (gaussianBound_mono (hball hHP) (min_le_right _ _))
      (hF0.trans hH0.symm) hc hFH
  obtain ⟨F, hF, hF0, hFP, hAF⟩ :=
    unit_picard hw hD.le A P hP hreg hzero hstart hcontract
  have hFm := hball hFP
  have hFr := gaussianBound_mono hFm (min_le_right _ _)
  have hFB := gaussianBound_mono hFm (min_le_left _ _)
  have hFs := (hfixed F hF.1 hFr).mpr hAF
  refine ⟨F, hF.1, hF.2.1, hFs, hF.2.2, ?_, hFB,
    unit_periodic_conservation hU hq1 hq2 hT hε hB hF.1 hF.2.1 hFs hFB⟩
  filter_upwards with p
  intro hx
  rw [hF0]
  exact unit_wrap_trace h0 _ hx _

private lemma unit_periodic_solution {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    {B : ℝ} (hB : 0 < B) :
    ∃ a > 0, ∃ c > 0, ∃ b > 0, b ≤ B ∧
      ∀ {T ε : ℝ}, 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {f : ℝ → Vel → ℝ} {G : ℝ → ℝ → Vel → ℝ},
        IsPeriodic1D 1 f →
        UnitSegment U q ε T b (Nat.ceil (a * T + c)) f G →
        ∃ F : ℝ → ℝ → Vel → ℝ,
          JointMeas F ∧ IsSpatiallyPeriodic 1 F ∧
          IsMildSolOn ε 0 T F ∧
          (∀ t x, IsTransverselyEven (F t x)) ∧
          (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2) ∧
          GaussianBound U q T B F ∧ Conserves 1 T F f := by
  obtain ⟨ρ, hρ, hpos⟩ := prop_nonneg hU hq1 hq2
  obtain ⟨l, hl, r, hr, hcone⟩ := interior_parameters hU hq1 hq2
  obtain ⟨g, hg, b₀, hb₀, hcorrect⟩ :=
    unit_correct_shift hU hq1 hq2 (lt_min hB hρ)
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  let a := l + 2 * g / κ
  let c := 2 / κ + 5
  let b := min (min b₀ r) B
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hb : 0 < b := lt_min (lt_min hb₀ hr) hB
  have hbb : b ≤ b₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hbr : b ≤ r := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨a, ha, c, hc, b, hb, min_le_right _ _, ?_⟩
  intro T ε hT hε hε1 f G hp hseg
  let N := Nat.ceil (a * T + c)
  have hN : (l + 2 * g / κ) * T + 2 / κ + 5 ≤ (N : ℝ) := by
    have hh : a * T + c ≤ (N : ℝ) := Nat.le_ceil _
    unfold a c at hh
    linarith
  have hN₁ : 2 ≤ (N : ℝ) := by
    have h₁ : 0 < (l + 2 * g / κ) * T := by positivity
    have h₂ : 0 < (2 : ℝ) / κ := by positivity
    linarith
  have hcmp := unit_shift_comparison hU hl hg
    (hcone le_rfl hb.le hbr) hT hε hε1 hN hp hseg
  obtain ⟨hm, hs, hbound, heven, h0⟩ := hseg
  let H := fun t x v => G (max t 0) x v
  have hHm : JointMeas H := by
    have hh : Measurable (fun p : ℝ × ℝ × Vel => (max p.1 0, p.2)) :=
      by fun_prop
    exact hm.comp hh
  have hHe : ∀ t x, IsTransverselyEven (H t x) :=
    fun t x => heven _ (le_max_right _ _) x
  have hHb : GaussianBound U q T b H := by
    intro t ht
    simpa only [H, max_eq_left ht.1] using hbound t ht
  have hH0 (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 0) (v : Vel) :
      H 0 (x + 1) v = H 0 x v := by
    have h₁ : |x + 1| ≤ (N : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h₂ : |x| ≤ (N : ℝ) - 1 :=
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp only [H, max_self, h0 _ h₁, h0 _ h₂, hp x]
  have hHcmp : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 2 →
      weightQ q U.bulkVel p.2 * |H t (p.1 + 1) p.2 - H t p.1 p.2| ≤
        4 * b * Real.exp (-((g * T + 1) / ε)) := by
    intro t ht
    simpa only [H, max_eq_left ht.1] using hcmp t ht
  obtain ⟨F, hFm, hFp, hFs, hFe, hF0, hFb, hFc⟩ :=
    hcorrect hb hbb hT hε hε1 hHm (mild_clamp hs) hHe hHb hH0 hHcmp
  have htrace : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2 := by
    apply unit_periodic_ae (P := fun x v => F 0 x v = f x v)
    · intro x v
      rw [hFp 0 x v, hp x]
    · filter_upwards [hF0] with p h
      intro hx
      have hpx : |p.1| ≤ (N : ℝ) - 1 :=
        abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hh := h hx
      simp only [H, max_self] at hh
      exact hh.trans (h0 _ hpx _)
  have hinit : ∀ᵐ p : ℝ × Vel, 0 ≤ F 0 p.1 p.2 := by
    apply unit_periodic_ae (P := fun x v => 0 ≤ F 0 x v)
    · intro x v
      rw [hFp 0 x v]
    · filter_upwards [hF0, hs.1 0 ⟨le_rfl, hT.le⟩] with p h hn
      intro hx
      have hh := h hx
      simp only [H, max_self] at hh
      exact hn.trans hh.ge
  have hnonneg := hpos zero_lt_one hT hε hε1 hFm hFp hFs hinit
    (gaussianBound_mono hFb (min_le_right _ _))
  refine ⟨F, hFm, hFp, ⟨hnonneg, hFs⟩, hFe, htrace,
    gaussianBound_mono hFb (min_le_left _ _), ?_⟩
  intro t ht
  obtain ⟨h₁, h₂, h₃⟩ := hFc t ht
  let S := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  refine ⟨h₁.trans ?_, h₂.trans ?_, h₃.trans ?_⟩
  · simpa only [one_mul] using velocity_integral_congr htrace S (fun _ => 1)
  · exact velocity_integral_congr htrace S (fun v => v 0)
  · exact velocity_integral_congr htrace S (fun v => ‖v‖ ^ 2)

private lemma unit_gluing_sources {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hϱ4 : 4 * ϱ < 1 / (4 * U.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * U.temp)))
    (ck : CK2026WholeLine U φ ℓ0 ϱ)
    {Λ γ B : ℝ}
    (hΛ : |U.bulkVel| + U.soundSpeed + ck.CCK * ck.δCK < Λ)
    (hγ : 0 < γ) (hB : 0 < B) :
    let μ := localMaxwellian U
    let q := 1 / (4 * U.temp) + β
    let κ := nuLowerConst U / 2
    ∃ d > 0, ∀ {δ S : ℝ}, 0 < δ → δ ≤ d → 1 ≤ S →
      (∀ {T ε ℓ : ℝ} {U0 : ℝ → EulerState},
        0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        IsPeriodic1D 1 U0 →
        HasSmallPeriodicBV U U0 1 (δ / (S * (1 + T))) →
        let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
        let f := fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v
        let V := truncEulerM M U U0
        GluingData U q ε T B M f (ck.boltzPrepared ε ℓ V)) ∧
      (∀ {T ε ℓ : ℝ} {F0 : ℝ → Vel → ℝ},
        0 < T → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
        Measurable (Function.uncurry F0) →
        IsPeriodic1D 1 F0 →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0 1 (δ / (S * (1 + T))) →
        (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤
          δ / (S * (1 + T))) →
        let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
        let f := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
        let H := truncKineticM M μ F0
        GluingData U q ε T B M f
          (ck.boltzNonEq ε (if ℓ = 0 then H else kineticConv1D φ ℓ H))) := by
  obtain ⟨hq1, hq2⟩ := bridge_q_range hU hβ1 hβ2
  let q := 1 / (4 * U.temp) + β
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  have hCCK : 0 < ck.CCK := zero_lt_one.trans_le ck.hCCK
  have hsnd : 0 ≤ U.soundSpeed := Real.sqrt_nonneg _
  have hΛp : 0 < Λ := by
    linarith [abs_nonneg U.bulkVel, mul_pos hCCK ck.hδCK]
  obtain ⟨a, ha, c, hc, b, hb, hbB, hperiodic⟩ :=
    unit_periodic_solution hU hq1 hq2 hB
  obtain ⟨d₀, hd₀, hsegment⟩ :=
    unit_segment_parameters hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck hb
  obtain ⟨d₁, hd₁, hscale₁⟩ := unit_cut_scale
    (show 0 < Λ + 2 * γ / κ by positivity)
    (show 0 < 2 / κ + 4 by positivity) (le_refl (1 : ℝ)) hd₀
  obtain ⟨d₂, hd₂, hscale₂⟩ :=
    unit_cut_scale ha hc (le_refl (1 : ℝ)) hd₀
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, ?_⟩
  intro δ S hδ hδd hS
  have hδ₁ := hδd.trans (min_le_left _ _)
  have hδ₂ := hδd.trans (min_le_right _ _)
  have hsize (T : ℝ) (hT : 0 < T) :
      let D := δ / (S * (1 + T))
      let M := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
      let N := Nat.ceil (a * T + c)
      0 < D ∧ D ≤ d₀ ∧ 32 * ((M : ℝ) + 1) * D ≤ d₀ ∧
        32 * ((N : ℝ) + 1) * D ≤ d₀ := by
    obtain ⟨hD, hDd, hM⟩ := hscale₁ hδ hδ₁ hS hT
    obtain ⟨_, _, hN⟩ := hscale₂ hδ hδ₂ hS hT
    have he : (Λ + 2 * γ / κ) * T + (2 / κ + 4) =
        (Λ + 2 * γ / κ) * T + 2 / κ + 4 := by ring
    rw [he, one_mul] at hM
    rw [one_mul] at hN
    exact ⟨hD, hDd, hM, hN⟩
  have assemble {T ε : ℝ} {M : ℕ}
      {f : ℝ → Vel → ℝ} {FM G : ℝ → ℝ → Vel → ℝ}
      (hT : 0 < T) (hε : 0 < ε) (hε1 : ε ≤ 1)
      (hp : IsPeriodic1D 1 f)
      (hM : UnitSegment U q ε T b M f FM)
      (hN : UnitSegment U q ε T b (Nat.ceil (a * T + c)) f G) :
      GluingData U q ε T B M f FM := by
    obtain ⟨hm, hs, hw, _, h0⟩ := hM
    refine ⟨hm, hs, gaussianBound_mono hw hbB, ?_,
      hperiodic hT hε hε1 hp hN⟩
    exact Filter.Eventually.of_forall fun p hx => h0 p.1 hx p.2
  constructor
  · intro T ε ℓ U0 hT hε hε1 hℓ hℓ1 hp hs
    obtain ⟨hD, hDd, hM, hN⟩ := hsize T hT
    have hsegM := (hsegment hD hDd hM hT hε hε1 hℓ1).1 hℓ hp hs
    have hsegN := (hsegment hD hDd hN hT hε hε1 hℓ1).1 hℓ hp hs
    exact assemble hT hε hε1 (unit_prepared_periodic hp) hsegM hsegN
  · intro T ε ℓ F0 hT hε hε1 hℓ hℓ1 hm hp hev hn hs hw
    obtain ⟨hD, hDd, hM, hN⟩ := hsize T hT
    have hsegM := (hsegment hD hDd hM hT hε hε1 hℓ1).2
      hℓ hm hp hev hn hs hw
    have hsegN := (hsegment hD hDd hN hT hε hε1 hℓ1).2
      hℓ hm hp hev hn hs hw
    exact assemble hT hε hε1 (unit_kinetic_periodic hp) hsegM hsegN

private lemma unit_sources {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ)
    (hϱ4 : 4 * ϱ < 1 / (4 * U.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * U.temp)))
    (ck : CK2026WholeLine U φ ℓ0 ϱ)
    {Λ γ B : ℝ}
    (hΛ : |U.bulkVel| + U.soundSpeed + ck.CCK * ck.δCK < Λ)
    (hγ : 0 < γ) (hB : 0 < B) :
    let μ := localMaxwellian U
    let q := 1 / (4 * U.temp) + β
    let κ := nuLowerConst U / 2
    ∃ d > 0, ∀ {δ S : ℝ}, 0 < δ → δ ≤ d → 1 ≤ S →
      (∀ {T ε ℓ : ℝ} {U0 : ℝ → EulerState},
        0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        IsPeriodic1D 1 U0 →
        HasSmallPeriodicBV U U0 1 (δ / (S * (1 + T))) →
        let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
        let f := fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v
        let V := truncEulerM M U U0
        let FM := ck.boltzPrepared ε ℓ V
        HasSmallBV U V ck.δCK ∧
        GluingData U q ε T B M f FM ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 →
          ck.eulerSemigroup V t (x + 1) = ck.eulerSemigroup V t x)) ∧
      (∀ {T ε ℓ : ℝ} {F0 : ℝ → Vel → ℝ},
        0 < T → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
        Measurable (Function.uncurry F0) →
        IsPeriodic1D 1 F0 →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0 1 (δ / (S * (1 + T))) →
        (∀ᵐ p : ℝ × Vel, weightQ q U.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤
          δ / (S * (1 + T))) →
        let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
        let f := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
        let H := truncKineticM M μ F0
        let FM := ck.boltzNonEq ε (if ℓ = 0 then H else kineticConv1D φ ℓ H)
        let V := truncEulerM M U (fun x => moments (F0 x))
        HasSmallBV U V ck.δCK ∧
        GluingData U q ε T B M f FM ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 →
          ck.eulerSemigroup V t (x + 1) = ck.eulerSemigroup V t x)) := by
  obtain ⟨d₁, hd₁, heuler⟩ := unit_euler_parameters hU ck hΛ hγ
  obtain ⟨C, hC, hmom⟩ := unit_moment_bound hU
    (show 0 < 3 * ϱ / 2 by positivity)
  obtain ⟨d₂, hd₂, hglue⟩ :=
    unit_gluing_sources hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck hΛ hγ hB
  have hCp : 0 < C := zero_lt_one.trans_le hC
  refine ⟨min (d₁ / C) d₂, lt_min (div_pos hd₁ hCp) hd₂, ?_⟩
  intro δ S hδ hδd hS
  have hδC : C * δ ≤ d₁ := by
    rw [mul_comm]
    exact (le_div_iff₀ hCp).mp (hδd.trans (min_le_left _ _))
  have hδ₁ : δ ≤ d₁ :=
    (le_mul_of_one_le_left hδ.le hC).trans hδC
  obtain ⟨hga, hgb⟩ := hglue hδ (hδd.trans (min_le_right _ _)) hS
  constructor
  · intro T ε ℓ U0 hT hε hε1 hℓ hℓ1 hp hs
    obtain ⟨hv, he⟩ := heuler hδ hδ₁ hS hT hp hs
    exact ⟨hv, hga hT hε hε1 hℓ hℓ1 hp hs, he⟩
  · intro T ε ℓ F0 hT hε hε1 hℓ hℓ1 hm hp hev hn hs hw
    have hSp : 0 < S := zero_lt_one.trans_le hS
    have hη : 0 ≤ δ / (S * (1 + T)) := by positivity
    have hp' : IsPeriodic1D 1 (fun x => moments (F0 x)) := by
      intro x
      simp only [hp x]
    have hs' := hmom hη hm hs
    rw [← mul_div_assoc] at hs'
    obtain ⟨hv, he⟩ := heuler (mul_pos hCp hδ) hδC hS hT hp' hs'
    exact ⟨hv, hgb hT hε hε1 hℓ hℓ1 hm hp hev hn hs hw, he⟩

/-- **Theorem 4.4 (Fixed-unit-torus $1$-periodic gluing, conservation, and Theorem 4.4(ii)
periodic local small-BV Euler semigroup existence & uniqueness).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δ0, δstar, Λ, γ, C, Cstar` may depend
on `ck`). Covers all three regimes of v2:
(1) Case (a) prepared Maxwellian data (`ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (b) general non-equilibrium data (`ℓ ∈ [0, 1]`), and
(3) Case (a) exact unmollified Maxwellian data (`ℓ = 0`) directly from `HasSmallPeriodicBV Ubar U0`.
In all three regimes, Part (ii) establishes existence, a.e. agreement with `UM` on `[-1, 2]`, and
uniqueness (hence independence of `M`) of `Uper` in `IsPeriodicLocalEulerSol ck T δ0 U0`. -/
theorem thm_unit_gluing {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp)))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    let κ := nuLowerConst Ubar / 2
    ∃ δ0 > 0, ∃ δstar > 0, ∃ Λ > |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK,
      ∃ γ > 0, ∃ C > 0, ∃ Cstar > 0,
        C * δ0 ≤ δstar ∧
        (∀ {T ε ℓ : ℝ} {U0 : ℝ → EulerState},
          0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
          IsPeriodic1D 1 U0 →
          HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v
          let U0M := truncEulerM M Ubar U0
          let FM := ck.boltzPrepared ε ℓ U0M
          let UM := ck.eulerSemigroup U0M
          HasSmallBV Ubar U0M ck.δCK ∧
          (∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ t x, IsTransverselyEven (FT1 t x)) ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-1) 2 →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 → UM t (x + 1) = UM t x) ∧
          (∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 → Uper t x = UM t x) ∧
            (∀ Utilde : ℝ → ℝ → EulerState, IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x))) ∧
        (∀ {T ε ℓ : ℝ} {F0per : ℝ → Vel → ℝ},
          0 < T → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
          Measurable (Function.uncurry F0per) →
          IsPeriodic1D 1 F0per →
          (∀ x, IsTransverselyEven (F0per x)) →
          (∀ x v, 0 ≤ F0per x v) →
          HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0per 1 (δ0 / (Cstar * (1 + T))) →
          (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0per p.1 p.2 - μ p.2| ≤
            δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := if ℓ = 0 then F0per else kineticConv1D φ ℓ F0per
          let F0M := truncKineticM M μ F0per
          let F0Mℓ := if ℓ = 0 then F0M else kineticConv1D φ ℓ F0M
          let FM := ck.boltzNonEq ε F0Mℓ
          let U0 := fun x => moments (F0per x)
          let UM := ck.eulerSemigroup (truncEulerM M Ubar U0)
          HasSmallBV Ubar (truncEulerM M Ubar U0) ck.δCK ∧
          (∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ t x, IsTransverselyEven (FT1 t x)) ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-1) 2 →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 → UM t (x + 1) = UM t x) ∧
          (∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 → Uper t x = UM t x) ∧
            (∀ Utilde : ℝ → ℝ → EulerState, IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x))) ∧
        (∀ {T ε : ℝ} {U0 : ℝ → EulerState},
          0 < T → 0 < ε → ε ≤ 1 →
          IsPeriodic1D 1 U0 →
          HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := fun x v => localMaxwellian (U0 x) v
          let F0M := truncKineticM M μ F0tr
          let FM := ck.boltzNonEq ε F0M
          let U0M := truncEulerM M Ubar U0
          let UM := ck.eulerSemigroup U0M
          HasSmallBV Ubar U0M ck.δCK ∧
          (∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ t x, IsTransverselyEven (FT1 t x)) ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-1) 2 →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 → UM t (x + 1) = UM t x) ∧
          (∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 → Uper t x = UM t x) ∧
            (∀ Utilde : ℝ → ℝ → EulerState, IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x))) := by
  obtain ⟨hq1, hq2⟩ := bridge_q_range hU hβ1 hβ2
  obtain ⟨l, hl, r, hr, hg⟩ := gluing_parameters hU hq1 hq2
  let base := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
  let Λ := max l (base + 1)
  have hΛ : base < Λ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hlΛ : l ≤ Λ := le_max_left _ _
  let κ := nuLowerConst Ubar / 2
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  obtain ⟨d, hd, hs⟩ :=
    unit_sources hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck hΛ
      (by norm_num : (0 : ℝ) < 1) (show 0 < r / 4 by positivity)
  obtain ⟨δM, hδM, CM, hCM, hmaxw⟩ :=
    maxwellian_smallPeriodicBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨Cmom, hCmom, hmom⟩ := unit_moment_bound hU (show 0 < 3 * ϱ / 2 by positivity)
  let CM1 := max 1 CM
  have hCM1 : 1 ≤ CM1 := le_max_left _ _
  have hCM1p : 0 < CM1 := lt_of_lt_of_le zero_lt_one hCM1
  let δ0 := min d (min ck.δCK δM)
  have hδ0 : 0 < δ0 := lt_min hd (lt_min ck.hδCK hδM)
  have hδ0_d : δ0 ≤ d := min_le_left _ _
  have hδ0_ck : δ0 ≤ ck.δCK := (min_le_right _ _).trans (min_le_left _ _)
  have hδ0_δM : δ0 ≤ δM := (min_le_right _ _).trans (min_le_right _ _)
  let aM : ℝ := Λ + 2 * 1 / κ
  let bM : ℝ := 2 / κ + 4
  have haM : 0 < aM := by
    have : 0 ≤ base := by
      dsimp [base]; unfold EulerState.soundSpeed; have := ck.hCCK; have := ck.hδCK; positivity
    dsimp [aM]; positivity
  have hbM : 0 < bM := by dsimp [bM]; positivity
  let S0 : ℝ := max 1 (256 * ck.CCK * Cmom * (aM + bM + 2))
  have hS0 : 1 ≤ S0 := le_max_left _ _
  let Cstar : ℝ := S0 * CM1
  have hCstar1 : 1 ≤ Cstar := by dsimp [Cstar]; nlinarith
  have hCstar_pos : 0 < Cstar := lt_of_lt_of_le zero_lt_one hCstar1
  have hM_cone_pf : ∀ T > 0,
      (|Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK) * T + 7 / 2 ≤
        (Nat.ceil ((Λ + 2 * 1 / κ) * T + 2 / κ + 4) : ℝ) := fun T hT => by
    have hceil : (Λ + 2 * 1 / κ) * T + 2 / κ + 4 ≤
        (Nat.ceil ((Λ + 2 * 1 / κ) * T + 2 / κ + 4) : ℝ) := Nat.le_ceil _
    have h1 : 0 < 2 * 1 / κ * T := by positivity
    have h2 : 0 < 2 / κ := by positivity
    have h3 : (|Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK) * T ≤ Λ * T :=
      mul_le_mul_of_nonneg_right hΛ.le hT.le
    linarith
  have hM_tight : ∀ {T : ℝ} {U0 : ℝ → EulerState}, 0 < T → IsPeriodic1D 1 U0 →
      HasSmallPeriodicBV Ubar U0 1 (Cmom * (δ0 / (Cstar * (1 + T)))) →
      HasSmallBV Ubar (truncEulerM (Nat.ceil ((Λ + 2 * 1 / κ) * T + 2 / κ + 4)) Ubar U0)
        (δ0 / (8 * ck.CCK)) := by
    intro T U0 hT hp hsm
    let M := Nat.ceil ((Λ + 2 * 1 / κ) * T + 2 / κ + 4)
    have hD_nn : 0 ≤ Cmom * (δ0 / (Cstar * (1 + T))) := by
      have : 0 < Cmom := lt_of_lt_of_le zero_lt_one hCmom; positivity
    have hcut := unit_euler_cut hD_nn hp hsm M 0
    have hcut0 : truncEulerM M Ubar U0 = fun x => truncEulerM M Ubar U0 (x + 0) := by
      funext x; simp
    rw [hcut0]
    refine ⟨hcut.1, hcut.2.1, hcut.2.2.trans ?_⟩
    have hm_lt : (M : ℝ) < aM * T + bM + 1 := by
      have : aM * T + bM = (Λ + 2 * 1 / κ) * T + 2 / κ + 4 := by dsimp [aM, bM]; ring
      rw [this]; exact Nat.ceil_lt_add_one (by positivity)
    have hm1 : (M : ℝ) + 1 ≤ (aM + bM + 2) * (1 + T) := by nlinarith [mul_pos hbM hT]
    have hS_ge : 256 * ck.CCK * Cmom * (aM + bM + 2) ≤ Cstar := by
      have h1 : 256 * ck.CCK * Cmom * (aM + bM + 2) ≤ S0 := le_max_right _ _
      exact h1.trans (le_mul_of_one_le_right (by linarith) hCM1)
    have hCCK_pos : 0 < ck.CCK := lt_of_lt_of_le zero_lt_one ck.hCCK
    have hden_pos : 0 < Cstar * (1 + T) := by positivity
    rw [le_div_iff₀ (by positivity : 0 < 8 * ck.CCK)]
    have hstep : 32 * ((M : ℝ) + 1) * (Cmom * (δ0 / (Cstar * (1 + T)))) * (8 * ck.CCK) ≤
        (256 * ck.CCK * Cmom * (aM + bM + 2)) * (1 + T) * (δ0 / (Cstar * (1 + T))) := by
      have h1 : 0 ≤ Cmom * (δ0 / (Cstar * (1 + T))) * (8 * ck.CCK) := by
        have : 0 < Cmom := lt_of_lt_of_le zero_lt_one hCmom; positivity
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm1 (by norm_num : (0 : ℝ) ≤ 32)) h1
      linarith
    calc 32 * ((M : ℝ) + 1) * (Cmom * (δ0 / (Cstar * (1 + T)))) * (8 * ck.CCK)
        ≤ (256 * ck.CCK * Cmom * (aM + bM + 2)) * (1 + T) * (δ0 / (Cstar * (1 + T))) := hstep
      _ ≤ Cstar * (1 + T) * (δ0 / (Cstar * (1 + T))) := by
          have : 0 ≤ (1 + T) * (δ0 / (Cstar * (1 + T))) := by positivity
          have := mul_le_mul_of_nonneg_right hS_ge this
          linarith
      _ = δ0 := mul_div_cancel₀ _ hden_pos.ne'
  obtain ⟨ha, hb⟩ := hs hδ0 hδ0_d hCstar1
  obtain ⟨_, hb_S0⟩ := hs hδ0 hδ0_d hS0
  have hC : r / δ0 * δ0 = r := div_mul_cancel₀ _ hδ0.ne'
  refine ⟨δ0, hδ0, r, hr, Λ, hΛ, 1, zero_lt_one, r / δ0, by positivity,
    Cstar, hCstar_pos, hC.le, ?_, ?_, ?_⟩
  · intro T ε ℓ U0 hT hε hε1 hℓ hℓ1 hp hsmall
    obtain ⟨hv, hdata, he⟩ := ha hT hε hε1 hℓ hℓ1 hp hsmall
    have hsm_cm : HasSmallPeriodicBV Ubar U0 1 (Cmom * (δ0 / (Cstar * (1 + T)))) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans (le_mul_of_one_le_left (by positivity) hCmom)⟩
    have htight := hM_tight hT hp hsm_cm
    obtain ⟨hUper_sol, _, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hδ0 hδ0_ck hp (hM_cone_pf T hT) htight
    refine ⟨hv, ?_, he, _, hUper_sol, hUper_eq, fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hδ0 hδ0_ck hUt hUper_sol⟩
    have hout := hg hlΛ zero_lt_one hr le_rfl hT hε hε1 hdata
    rw [hC]; exact hout
  · intro T ε ℓ F0 hT hε hε1 hℓ hℓ1 hm hp hev hn hsmall hw
    obtain ⟨hv, hdata, he⟩ := hb hT hε hε1 hℓ hℓ1 hm hp hev hn hsmall hw
    have hpU : IsPeriodic1D 1 (fun x => moments (F0 x)) := fun x => by simp only [hp x]
    have hsmU := hmom (by positivity) hm hsmall
    have htight := hM_tight hT hpU hsmU
    obtain ⟨hUper_sol, _, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hδ0 hδ0_ck hpU (hM_cone_pf T hT) htight
    refine ⟨hv, ?_, he, _, hUper_sol, hUper_eq, fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hδ0 hδ0_ck hUt hUper_sol⟩
    have hout := hg hlΛ zero_lt_one hr le_rfl hT hε hε1 hdata
    rw [hC]; exact hout
  · intro T ε U0 hT hε hε1 hp hsmall
    have hD_nn : 0 ≤ δ0 / (Cstar * (1 + T)) := by positivity
    have hD_le_δM : δ0 / (Cstar * (1 + T)) ≤ δM := by
      have h1 : 1 ≤ Cstar * (1 + T) := by nlinarith
      exact (div_le_self hδ0.le h1).trans hδ0_δM
    obtain ⟨hFm, hFper, hFev, hFnn, hFK, hFgauss⟩ := hmaxw hD_nn hD_le_δM hp hsmall
    have hCM_scale : CM * (δ0 / (Cstar * (1 + T))) ≤ δ0 / (S0 * (1 + T)) := by
      have hS0p : 0 < S0 := lt_of_lt_of_le zero_lt_one hS0
      have h1 : CM / Cstar ≤ 1 / S0 := by
        dsimp [Cstar]
        rw [div_le_div_iff₀ (mul_pos hS0p hCM1p) hS0p]
        have : CM ≤ CM1 := le_max_right _ _
        nlinarith
      calc CM * (δ0 / (Cstar * (1 + T))) = (CM / Cstar) * (δ0 / (1 + T)) := by
            field_simp [hCstar_pos.ne', (show 0 < 1 + T by positivity).ne']
        _ ≤ (1 / S0) * (δ0 / (1 + T)) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = δ0 / (S0 * (1 + T)) := by
            field_simp [hS0p.ne', (show 0 < 1 + T by positivity).ne']
    have hFK' : HasSmallPeriodicKineticData (localMaxwellian Ubar) (3 * ϱ / 2)
        (fun x v => localMaxwellian (U0 x) v) 1 (δ0 / (S0 * (1 + T))) :=
      ⟨hFK.1, hFK.2.1, hFK.2.2.1, hFK.2.2.2.1, hFK.2.2.2.2.trans hCM_scale⟩
    have hFg' : ∀ᵐ p : ℝ × Vel, weightQ (1 / (4 * Ubar.temp) + β) Ubar.bulkVel p.2 *
        |localMaxwellian (U0 p.1) p.2 - localMaxwellian Ubar p.2| ≤ δ0 / (S0 * (1 + T)) :=
      Filter.Eventually.of_forall fun p => (hFgauss p.1 p.2).trans hCM_scale
    obtain ⟨_, hdata, _⟩ := hb_S0 hT hε hε1 le_rfl zero_le_one hFm hFper hFev hFnn hFK' hFg'
    have hsm_cm : HasSmallPeriodicBV Ubar U0 1 (Cmom * (δ0 / (Cstar * (1 + T)))) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans (le_mul_of_one_le_left (by positivity) hCmom)⟩
    have htight := hM_tight hT hp hsm_cm
    have hU0M_ck : HasSmallBV Ubar (truncEulerM (Nat.ceil ((Λ + 2 * 1 / κ) * T + 2 / κ + 4)) Ubar U0) ck.δCK :=
      ⟨htight.1, htight.2.1, htight.2.2.trans (by
        have h1 : δ0 / (8 * ck.CCK) ≤ δ0 := div_le_self hδ0.le (by linarith [ck.hCCK])
        linarith)⟩
    obtain ⟨hUper_sol, hUshift, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hδ0 hδ0_ck hp (hM_cone_pf T hT) htight
    refine ⟨hU0M_ck, ?_, hUshift, _, hUper_sol, hUper_eq, fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hδ0 hδ0_ck hUt hUper_sol⟩
    have hout := hg hlΛ zero_lt_one hr le_rfl hT hε hε1 hdata
    rw [hC]
    simp only [ite_true] at hout
    exact hout

private def SlabResult (U : EulerState) (q Λ γ r C S δ R ε ℓ T : ℝ)
    (FR : ℝ → ℝ → Vel → ℝ) : Prop :=
  let μ := localMaxwellian U
  let κ := nuLowerConst U / 2
  let cbox := κ / 4
  (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
    Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
      weightQ q U.bulkVel p.2 * |FR t p.1 p.2 - μ p.2| ≤ C * δ) ∧
  (∀ {L : ℝ}, S * (T + R + 1) ≤ L →
    let g := fun t x v => FR t x v - μ v
    let Ftilde := fun t x v => μ v + periodizedSum L g t x v
    ∃ Fper : ℝ → ℝ → Vel → ℝ,
      JointMeas Fper ∧
      IsSpatiallyPeriodic L Fper ∧
      IsMildSolOn ε 0 T Fper ∧
      (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = Ftilde 0 p.1 p.2) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        weightQ q U.bulkVel p.2 * |Fper t p.1 p.2 - Ftilde t p.1 p.2| ≤
          C * δ ^ 2 * Real.exp (-((γ * T + cbox * L + 1) / ε)) ∧
        weightQ q U.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ) ∧
      Conserves L T Fper (Ftilde 0) ∧
      UniqueBall U q L ε T r (Ftilde 0) Fper)

private lemma slab_size {Λ γ κ T R ℓ L : ℝ}
    (hΛ : 0 < Λ) (hγ : 0 < γ) (hκ : 0 < κ)
    (hT : 0 < T) (hR : 0 < R) (hℓ : ℓ ≤ 1)
    (hL : (4 + (4 * Λ + 4 * γ / κ) + 2 / κ) * (T + R + 1) ≤ L) :
    4 * (R + ℓ) + (4 * Λ + 4 * γ / κ) * T + 2 / κ ≤ L := by
  have ha : 0 < 4 * Λ + 4 * γ / κ := by positivity
  have hb : 0 < (2 : ℝ) / κ := by positivity
  apply le_trans _ hL
  nlinarith [mul_nonneg ha.le hR.le, mul_nonneg hb.le hR.le,
    mul_nonneg hb.le hT.le]

private lemma slab_parameters {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ l > 0, ∃ γ > 0, ∃ b > 0,
      ∀ {Λ r A : ℝ}, l ≤ Λ → 0 < r → r ≤ b → 0 < A →
      ∃ S ≥ 1, ∃ d > 0, ∀ {δ R ε ℓ T : ℝ},
        0 < δ → δ ≤ d → 0 < R → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 → 0 < T →
        ∀ {FR : ℝ → ℝ → Vel → ℝ},
          LineReady U q ε (R + ℓ) (A * δ) FR →
          SlabResult U q Λ γ r (r / δ) S δ R ε ℓ T FR := by
  let μ := localMaxwellian U
  let κ := nuLowerConst U / 2
  let cbox := κ / 4
  have hκ : 0 < κ := half_pos (nuLowerConst_pos hU)
  have hcbox : 0 < cbox := by unfold cbox; positivity
  obtain ⟨l, hl, B, hB, hext⟩ := lem_ext_decay hU hq1 hq2
  obtain ⟨γ, hγ, b, hb, M, hM, C₁, hC₁, C₂, hC₂, _, hslab⟩ :=
    thm_slab_contraction hU hq1 hq2
  refine ⟨l + |U.bulkVel|, by positivity, γ, hγ, b, hb, ?_⟩
  intro Λ r A hΛ hr hrb hA
  have hΛp : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  let S := 4 + (4 * Λ + 4 * γ / κ) + 2 / κ
  let D := 4 * C₁ * (2 * A) ^ 2
  have hD : 0 < D := by unfold D; positivity
  let d := min (min (B / A) (M / (2 * A))) (min (r / (8 * A)) (r / D))
  have hd : 0 < d := by unfold d; positivity
  have hS : 1 ≤ S := by
    have ha : 0 < 4 * Λ + 4 * γ / κ := by positivity
    have hb' : 0 < (2 : ℝ) / κ := by positivity
    unfold S
    linarith
  refine ⟨S, hS, d, hd, ?_⟩
  intro δ R ε ℓ T hδ hδd hR hε hε1 hℓ hℓ1 hT FR hready
  obtain ⟨hmeas, hmild, heven, hsupp, hbound⟩ := hready
  have hδ₁ : δ ≤ min (B / A) (M / (2 * A)) := hδd.trans (min_le_left _ _)
  have hδ₂ : δ ≤ min (r / (8 * A)) (r / D) := hδd.trans (min_le_right _ _)
  have hAB : A * δ ≤ B := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (hδ₁.trans (min_le_left _ _))
  have hAM : 2 * (A * δ) ≤ M := by
    have h := (le_div_iff₀ (show 0 < 2 * A by positivity)).mp
      (hδ₁.trans (min_le_right _ _))
    linarith
  have hAr : 8 * (A * δ) ≤ r := by
    have h := (le_div_iff₀ (show 0 < 8 * A by positivity)).mp
      (hδ₂.trans (min_le_left _ _))
    linarith
  have hDr : D ≤ r / δ := by
    apply (le_div_iff₀ hδ).mpr
    rw [mul_comm]
    exact (le_div_iff₀ hD).mp (hδ₂.trans (min_le_right _ _))
  have hCδ : r / δ * δ = r := div_mul_cancel₀ _ hδ.ne'
  have hRℓ : 0 < R + ℓ := add_pos_of_pos_of_nonneg hR hℓ
  let g := fun t x v => FR (max t 0) x v - μ v
  have hgmeas : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) := by
    have hcomp : Measurable (fun p : ℝ × ℝ × Vel => (max p.1 0, p.2)) := by
      fun_prop
    have hμ : Measurable μ := by
      unfold μ localMaxwellian
      fun_prop
    exact (hmeas.comp hcomp).sub (hμ.comp measurable_snd.snd)
  have hgmild : ∀ t > 0, IsMildSolOn ε 0 t (fun s x v => μ v + g s x v) := by
    intro t ht
    simpa only [g, add_sub_cancel] using mild_clamp (hmild t ht)
  have hgeven : ∀ t x, IsTransverselyEven (g t x) := by
    intro t x
    obtain ⟨ha, hb'⟩ := heven (max t 0) (le_max_right _ _) x
    obtain ⟨hc, hd'⟩ := localMaxwellian_isTransverselyEven U
    constructor
    · intro v
      unfold g μ
      rw [ha v, hc v]
    · intro v
      unfold g μ
      rw [hb' v, hd' v]
  have hgsupp : ∀ᵐ p : ℝ × Vel, R + ℓ < |p.1| → g 0 p.1 p.2 = 0 := by
    filter_upwards [hsupp] with p hp
    intro hx
    simp only [g, max_self, hp hx, μ, sub_self]
  have hgbound : ∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |g t p.1 p.2| ≤ A * δ := by
    intro t ht
    simpa only [g, max_eq_left ht, μ] using hbound t ht
  have hex := hext hΛ hε hε1 hRℓ (show 0 ≤ A * δ by positivity)
    hAB hgmeas hgmild hgsupp hgbound
  have hdec : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
        weightQ q U.bulkVel p.2 * |g t p.1 p.2| ≤ 2 * (A * δ) := by
    intro t ht
    filter_upwards [hex t ht.1] with p hp
    exact hp.1.trans hp.2
  constructor
  · intro t ht
    filter_upwards [hdec t ht] with p hp
    simp only [g, max_eq_left ht.1, μ] at hp
    rw [hCδ]
    exact hp.trans (by linarith [mul_pos hA hδ])
  · intro L hL
    have hLp : 0 < L := lt_of_lt_of_le
      (mul_pos (lt_of_lt_of_le zero_lt_one hS) (by positivity)) hL
    have hsize := slab_size hΛp hγ hκ hT hR hℓ1 hL
    have hdec' : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        weightQ q U.bulkVel p.2 * |g t p.1 p.2| ≤
          2 * (A * δ) * Real.exp (-(extConeWeight κ (R + ℓ) Λ t p.1 / ε)) := by
      intro t ht
      filter_upwards [hdec t ht] with p hp
      rw [Real.exp_neg, ← div_eq_mul_inv]
      apply (le_div_iff₀ (Real.exp_pos _)).mpr
      rw [mul_comm, ← mul_assoc]
      exact hp
    obtain ⟨_, _, _, F, hFm, hFp, hFs, _, hF0, hFb, _, hFu, hFc⟩ :=
      hslab hΛp hRℓ hT hε hε1 (show 0 ≤ 2 * (A * δ) by positivity)
        hAM hsize hgmeas (hgmild T hT) hgeven hgsupp hdec'
    let g₀ := fun t x v => FR t x v - μ v
    let H := fun t x v => μ v + periodizedSum L g₀ t x v
    have heq : ∀ t ≥ 0, ∀ x v,
        μ v + periodizedSum L g t x v = H t x v := by
      intro t ht x v
      simp only [H, periodizedSum, g, g₀, max_eq_left ht]
    have htrace : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = H 0 p.1 p.2 := by
      filter_upwards [hF0] with p hp
      exact hp.trans (heq 0 le_rfl _ _)
    refine ⟨F, hFm, hFp, hFs, htrace, ?_,
      conservation_trace htrace hFc, ?_⟩
    · intro t ht
      filter_upwards [hFb t ht] with p hp
      have hp' := hp.2
      have hcoef : 4 * C₁ * (2 * (A * δ)) ^ 2 ≤ r / δ * δ ^ 2 := by
        calc
          _ = D * δ ^ 2 := by unfold D; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hDr (sq_nonneg _)
      have hexp :
          Real.exp (-((γ * T + 2 * cbox * L + 1) / ε)) ≤
          Real.exp (-((γ * T + cbox * L + 1) / ε)) := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply div_le_div_of_nonneg_right _ hε.le
        nlinarith [mul_pos hcbox hLp]
      have hdef :
          weightQ q U.bulkVel p.2 * |F t p.1 p.2 - H t p.1 p.2| ≤
            r / δ * δ ^ 2 * Real.exp (-((γ * T + cbox * L + 1) / ε)) := by
        rw [← heq t ht.1]
        apply hp'.trans
        exact mul_le_mul hcoef hexp (Real.exp_pos _).le (by positivity)
      refine ⟨hdef, ?_⟩
      rw [hCδ]
      exact hp.1.trans (by linarith)
    · intro F' hF'm hF'p hF's hF'0 hF'b
      apply hFu F' hF'm hF'p hF's _ (gaussianBound_mono hF'b hrb)
      filter_upwards [hF'0] with p hp
      exact hp.trans (heq 0 le_rfl _ _).symm

private lemma restrict_glued {U : EulerState} {q ε T γ r A : ℝ}
    {f : ℝ → Vel → ℝ} {FM : ℝ → ℝ → Vel → ℝ}
    (h : Glued U q ε T γ r A f FM) :
    ∃ F : ℝ → ℝ → Vel → ℝ,
      JointMeas F ∧
      IsSpatiallyPeriodic 1 F ∧
      IsMildSolOn ε 0 T F ∧
      (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = f p.1 p.2) ∧
      GaussianBound U q T A F ∧
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-(1 / 2)) (1 / 2) →
        weightQ q U.bulkVel p.2 * |F t p.1 p.2 - FM t p.1 p.2| ≤
          A * Real.exp (-((γ * T + 1) / ε))) ∧
      Conserves 1 T F f ∧ UniqueBall U q 1 ε T r f F := by
  obtain ⟨F, hm, hp, hs, _, h0, hb, hc, hcons, hu⟩ := h
  refine ⟨F, hm, hp, hs, h0, hb, ?_, hcons, hu⟩
  intro t ht
  filter_upwards [hc t ht] with p hpp
  intro hx
  exact hpp ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **Main Theorem 1.5 (Standalone deterministic periodic-slab and fixed-torus Boltzmann bridge, v2 eqs. 1.35–1.37).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δ0, δstar, Λ, γ, C, Cstar` may depend
on `ck`). Six-branch theorem covering all three v2 cases (Case (a) prepared `ℓ ∈ [ℓ0 * ε, 1]`,
Case (b) non-equilibrium `ℓ ∈ [0, 1]`, and Case (a) exact unmollified Maxwellian `ℓ = 0` directly
from raw `HasSmallBV` / `HasSmallPeriodicBV`) on both large periodic slabs $\mathbb{T}^1_L$ and the
fixed unit torus $\mathbb{T}^1$. -/
theorem thm_kinetic_bridge {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp)))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    let κ := nuLowerConst Ubar / 2
    let cbox := κ / 4
    ∃ δ0 > 0, ∃ δstar > 0, ∃ Λ > |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK,
      ∃ γ > 0, ∃ C > 0, ∃ Cstar > 0,
        C * δ0 ≤ δstar ∧
        (∀ {U0 : ℝ → EulerState} {R ε ℓ T : ℝ},
          0 < R → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 → 0 < T →
          (∀ x, R < |x| → U0 x = Ubar) →
          HasSmallBV Ubar U0 δ0 →
          let FR := ck.boltzPrepared ε ℓ U0
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |FR t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
          (∀ {L : ℝ}, Cstar * (T + R + 1) ≤ L →
            let g := fun t x v => FR t x v - μ v
            let Ftilde := fun t x v => μ v + periodizedSum L g t x v
            ∃ Fper : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic L Fper ∧
              IsMildSolOn ε 0 T Fper ∧
              (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = Ftilde 0 p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - Ftilde t p.1 p.2| ≤
                  C * δ0 ^ 2 * Real.exp (-((γ * T + cbox * L + 1) / ε)) ∧
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Ftilde 0 x v)) ∧
              (∀ F' : ℝ → ℝ → Vel → ℝ,
                Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
                IsSpatiallyPeriodic L F' →
                IsSignedIntegralSolOn ε 0 T F' →
                (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = Ftilde 0 p.1 p.2) →
                (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                  weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
                ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = Fper t p.1 p.2))) ∧
        (∀ {F0 : ℝ → Vel → ℝ} {R ε ℓ T : ℝ},
          0 < R → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 → 0 < T →
          Measurable (Function.uncurry F0) →
          (∀ x, IsTransverselyEven (F0 x)) →
          (∀ x v, 0 ≤ F0 x v) →
          (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
          HasSmallKineticData μ (3 * ϱ / 2) F0 δ0 →
          (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ δ0) →
          let F0ℓ := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
          let FR := ck.boltzNonEq ε F0ℓ
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |FR t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
          (∀ {L : ℝ}, Cstar * (T + R + 1) ≤ L →
            let g := fun t x v => FR t x v - μ v
            let Ftilde := fun t x v => μ v + periodizedSum L g t x v
            ∃ Fper : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic L Fper ∧
              IsMildSolOn ε 0 T Fper ∧
              (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = Ftilde 0 p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - Ftilde t p.1 p.2| ≤
                  C * δ0 ^ 2 * Real.exp (-((γ * T + cbox * L + 1) / ε)) ∧
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Ftilde 0 x v)) ∧
              (∀ F' : ℝ → ℝ → Vel → ℝ,
                Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
                IsSpatiallyPeriodic L F' →
                IsSignedIntegralSolOn ε 0 T F' →
                (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = Ftilde 0 p.1 p.2) →
                (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                  weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
                ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = Fper t p.1 p.2))) ∧
        (∀ {T ε ℓ : ℝ} {U0 : ℝ → EulerState},
          0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
          IsPeriodic1D 1 U0 →
          HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v
          let FM := ck.boltzPrepared ε ℓ (truncEulerM M Ubar U0)
          ∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-(1 / 2)) (1 / 2) →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) ∧
        (∀ {T ε ℓ : ℝ} {F0per : ℝ → Vel → ℝ},
          0 < T → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 →
          Measurable (Function.uncurry F0per) →
          IsPeriodic1D 1 F0per →
          (∀ x, IsTransverselyEven (F0per x)) →
          (∀ x v, 0 ≤ F0per x v) →
          HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0per 1 (δ0 / (Cstar * (1 + T))) →
          (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0per p.1 p.2 - μ p.2| ≤
            δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := if ℓ = 0 then F0per else kineticConv1D φ ℓ F0per
          let F0M := truncKineticM M μ F0per
          let FM := ck.boltzNonEq ε (if ℓ = 0 then F0M else kineticConv1D φ ℓ F0M)
          ∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-(1 / 2)) (1 / 2) →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) ∧
        (∀ {U0 : ℝ → EulerState} {R ε T : ℝ},
          0 < R → 0 < ε → ε ≤ 1 → 0 < T →
          (∀ x, R < |x| → U0 x = Ubar) →
          HasSmallBV Ubar U0 δ0 →
          let FR := ck.boltzNonEq ε (fun x v => localMaxwellian (U0 x) v)
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            Real.exp (extConeWeight κ R Λ t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |FR t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
          (∀ {L : ℝ}, Cstar * (T + R + 1) ≤ L →
            let g := fun t x v => FR t x v - μ v
            let Ftilde := fun t x v => μ v + periodizedSum L g t x v
            ∃ Fper : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic L Fper ∧
              IsMildSolOn ε 0 T Fper ∧
              (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = Ftilde 0 p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - Ftilde t p.1 p.2| ≤
                  C * δ0 ^ 2 * Real.exp (-((γ * T + cbox * L + 1) / ε)) ∧
                weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Ftilde 0 x v) ∧
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * Ftilde 0 x v)) ∧
              (∀ F' : ℝ → ℝ → Vel → ℝ,
                Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
                IsSpatiallyPeriodic L F' →
                IsSignedIntegralSolOn ε 0 T F' →
                (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = Ftilde 0 p.1 p.2) →
                (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                  weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
                ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = Fper t p.1 p.2))) ∧
        (∀ {T ε : ℝ} {U0 : ℝ → EulerState},
          0 < T → 0 < ε → ε ≤ 1 →
          IsPeriodic1D 1 U0 →
          HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
          let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
          let F0tr := fun x v => localMaxwellian (U0 x) v
          let F0M := truncKineticM M μ F0tr
          let FM := ck.boltzNonEq ε F0M
          ∃ FT1 : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic 1 FT1 ∧
            IsMildSolOn ε 0 T FT1 ∧
            (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-(1 / 2)) (1 / 2) →
              weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - FM t p.1 p.2| ≤
                C * δ0 * Real.exp (-((γ * T + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, v 0 * F0tr x v) ∧
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * FT1 t x v) =
              (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0tr x v)) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic 1 F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = F0tr p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = FT1 t p.1 p.2)) := by
  obtain ⟨hq1, hq2⟩ := bridge_q_range hU hβ1 hβ2
  let q := 1 / (4 * Ubar.temp) + β
  obtain ⟨d₀, hd₀, A, hA, hline⟩ :=
    whole_line_parameters hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck
  obtain ⟨l₁, hl₁, γ, hγ, b₁, hb₁, hslab⟩ := slab_parameters hU hq1 hq2
  obtain ⟨l₂, hl₂, b₂, hb₂, hglue⟩ := gluing_parameters hU hq1 hq2
  obtain ⟨δM1, hδM1, CM1_raw, hCM1_raw, hmaxw1⟩ :=
    maxwellian_smallBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨δM2, hδM2, CM2_raw, hCM2_raw, hmaxw2⟩ :=
    maxwellian_smallPeriodicBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  let CM : ℝ := max 1 (max CM1_raw CM2_raw)
  have hCM1 : 1 ≤ CM := le_max_left _ _
  have hCMp : 0 < CM := lt_of_lt_of_le zero_lt_one hCM1
  let base := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
  let Λ := max (max l₁ l₂) (base + 1)
  let r := min b₁ b₂
  have hr : 0 < r := lt_min hb₁ hb₂
  have hr₁ : r ≤ b₁ := min_le_left _ _
  have hr₂ : r ≤ b₂ := min_le_right _ _
  have hΛ : base < Λ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hl₁Λ : l₁ ≤ Λ := (le_max_left _ _).trans (le_max_left _ _)
  have hl₂Λ : l₂ ≤ Λ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨S, hS, d₁, hd₁, hlarge⟩ := hslab hl₁Λ hr hr₁ (mul_pos hA hCMp)
  obtain ⟨d₂, hd₂, hunit⟩ :=
    unit_sources hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck hΛ hγ
      (show 0 < r / 4 by positivity)
  let d_base := min d₀ (min d₁ d₂)
  have hd_base : 0 < d_base := lt_min hd₀ (lt_min hd₁ hd₂)
  let δ := min d_base (min δM1 (min δM2 (d_base / CM)))
  have hδ : 0 < δ := lt_min hd_base (lt_min hδM1 (lt_min hδM2 (div_pos hd_base hCMp)))
  have hδ_base : δ ≤ d_base := min_le_left _ _
  have hδ_δM1 : δ ≤ δM1 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_δM2 : δ ≤ δM2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hCMδ : CM * δ ≤ d_base := by
    rw [mul_comm]
    exact (le_div_iff₀ hCMp).mp
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hδ₀ : δ ≤ d₀ := hδ_base.trans (min_le_left _ _)
  have hδ₁ : δ ≤ d₁ := hδ_base.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₂ : δ ≤ d₂ := hδ_base.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCMδ₀ : CM * δ ≤ d₀ := hCMδ.trans (min_le_left _ _)
  have hCMδ₂ : CM * δ ≤ d₂ := hCMδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCδ : r / δ * δ = r := div_mul_cancel₀ _ hδ.ne'
  obtain ⟨hla, hlb⟩ := hline hδ hδ₀
  obtain ⟨_, hlb_CM⟩ := hline (mul_pos hCMp hδ) hCMδ₀
  obtain ⟨hua, hub⟩ := hunit hδ hδ₂ hS
  obtain ⟨_, hub_CM⟩ := hunit (mul_pos hCMp hδ) hCMδ₂ hS
  have hline_mono : ∀ {ε R₀ : ℝ} {FR : ℝ → ℝ → Vel → ℝ},
      LineReady Ubar q ε R₀ (A * δ) FR → LineReady Ubar q ε R₀ (A * CM * δ) FR := by
    intro ε R₀ FR hlr
    refine ⟨hlr.1, hlr.2.1, hlr.2.2.1, hlr.2.2.2.1, fun t ht => ?_⟩
    filter_upwards [hlr.2.2.2.2 t ht] with p hp
    have hle : A * δ ≤ A * CM * δ := by
      have := mul_le_mul_of_nonneg_left hCM1 hA.le
      nlinarith [hδ]
    exact hp.trans hle
  refine ⟨δ, hδ, r, hr, Λ, hΛ, γ, hγ, r / δ, by positivity,
    S, zero_lt_one.trans_le hS, hCδ.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U0 R ε ℓ T hR hε hε1 hℓ hℓ1 hT hs hsmall
    have hℓp : 0 < ℓ := lt_of_lt_of_le (mul_pos hℓ0 hε) hℓ
    exact hlarge hδ hδ₁ hR hε hε1 hℓp.le hℓ1 hT
      (hline_mono (hla hR hε hε1 hℓ hℓ1 hs hsmall))
  · intro F0 R ε ℓ T hR hε hε1 hℓ hℓ1 hT hm hev hn hs hsmall hw
    exact hlarge hδ hδ₁ hR hε hε1 hℓ hℓ1 hT
      (hline_mono (hlb hR hε hε1 hℓ hℓ1 hm hev hn hs hsmall hw))
  · intro T ε ℓ U0 hT hε hε1 hℓ hℓ1 hp hsmall
    obtain ⟨_, hd, _⟩ := hua hT hε hε1 hℓ hℓ1 hp hsmall
    have hout := hglue hl₂Λ hγ hr hr₂ hT hε hε1 hd
    rw [hCδ]
    exact restrict_glued hout
  · intro T ε ℓ F0 hT hε hε1 hℓ hℓ1 hm hp hev hn hsmall hw
    obtain ⟨_, hd, _⟩ := hub hT hε hε1 hℓ hℓ1 hm hp hev hn hsmall hw
    have hout := hglue hl₂Λ hγ hr hr₂ hT hε hε1 hd
    rw [hCδ]
    exact restrict_glued hout
  · intro U0 R ε T hR hε hε1 hT hs hsmall
    obtain ⟨hFm, hev, hnn, hK, hgauss⟩ := hmaxw1 hδ.le hδ_δM1 hsmall
    have hCM1_le : CM1_raw * δ ≤ CM * δ :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hδ.le
    have hK' : HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2)
        (fun x v => localMaxwellian (U0 x) v) (CM * δ) :=
      ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, hK.2.2.2.2.trans hCM1_le⟩
    have hg' : ∀ᵐ p : ℝ × Vel, weightQ (1 / (4 * Ubar.temp) + β) Ubar.bulkVel p.2 *
        |localMaxwellian (U0 p.1) p.2 - localMaxwellian Ubar p.2| ≤ CM * δ :=
      Filter.Eventually.of_forall fun p => (hgauss p.1 p.2).trans hCM1_le
    have hsF : ∀ x, R < |x| → ∀ v, localMaxwellian (U0 x) v = localMaxwellian Ubar v :=
      fun x hx v => by rw [hs x hx]
    have hlr : LineReady Ubar q ε (R + 0) (A * CM * δ)
        (ck.boltzNonEq ε (if (0 : ℝ) = 0 then (fun x v => localMaxwellian (U0 x) v)
          else kineticConv1D φ 0 (fun x v => localMaxwellian (U0 x) v))) := by
      simpa only [mul_assoc] using hlb_CM hR hε hε1 le_rfl zero_le_one hFm hev hnn hsF hK' hg'
    have hres := hlarge hδ hδ₁ hR hε hε1 le_rfl zero_le_one hT hlr
    simp only [ite_true] at hres
    exact ⟨by simpa only [add_zero] using hres.1, hres.2⟩
  · intro T ε U0 hT hε hε1 hp hsmall
    have hD_nn : 0 ≤ δ / (S * (1 + T)) := by positivity
    have hD_le_δM2 : δ / (S * (1 + T)) ≤ δM2 := by
      have h1 : 1 ≤ S * (1 + T) := by nlinarith
      exact (div_le_self hδ.le h1).trans hδ_δM2
    obtain ⟨hFm, hFper, hFev, hFnn, hFK, hFg⟩ := hmaxw2 hD_nn hD_le_δM2 hp hsmall
    have hCM2_le : CM2_raw * (δ / (S * (1 + T))) ≤ CM * δ / (S * (1 + T)) := by
      calc CM2_raw * (δ / (S * (1 + T)))
          ≤ CM * (δ / (S * (1 + T))) :=
            mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
        _ = CM * δ / (S * (1 + T)) := by ring
    have hFK' : HasSmallPeriodicKineticData (localMaxwellian Ubar) (3 * ϱ / 2)
        (fun x v => localMaxwellian (U0 x) v) 1 (CM * δ / (S * (1 + T))) :=
      ⟨hFK.1, hFK.2.1, hFK.2.2.1, hFK.2.2.2.1, hFK.2.2.2.2.trans hCM2_le⟩
    have hFg' : ∀ᵐ p : ℝ × Vel, weightQ (1 / (4 * Ubar.temp) + β) Ubar.bulkVel p.2 *
        |localMaxwellian (U0 p.1) p.2 - localMaxwellian Ubar p.2| ≤ CM * δ / (S * (1 + T)) :=
      Filter.Eventually.of_forall fun p => (hFg p.1 p.2).trans hCM2_le
    obtain ⟨_, hd, _⟩ := hub_CM hT hε hε1 le_rfl zero_le_one hFm hFper hFev hFnn hFK' hFg'
    have hout := restrict_glued (hglue hl₂Λ hγ hr hr₂ hT hε hε1 hd)
    rw [hCδ]
    simp only [ite_true] at hout
    exact hout

end HardSphereEuler
