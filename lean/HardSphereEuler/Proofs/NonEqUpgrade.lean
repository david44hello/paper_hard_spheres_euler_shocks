-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.ExteriorDecay
public import HardSphereEuler.Proofs.V2BridgeHelpers
import HardSphereEuler.Proofs.KernelAndBoost
import Mathlib

@[expose] public section

open MeasureTheory MeasureTheory.Measure Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace HardSphereEuler

private lemma ne_maxwellian_measurable (U : EulerState) :
    Measurable (localMaxwellian U) := by
  unfold localMaxwellian
  fun_prop

private lemma ne_param_integral {X Y : Type*} [MeasurableSpace X]
    [MeasureSpace Y] [SigmaFinite (volume : Measure Y)]
    {f : X → Y → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y) := by
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private lemma ne_scaled_measurable {φ : ℝ → ℝ} (hφ : ValidMollifier φ) (ℓ : ℝ) :
    Measurable (scaledMollifier φ ℓ) := by
  have hm := hφ.smooth.continuous.measurable
  unfold scaledMollifier
  fun_prop

private lemma ne_scaled_nonneg {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    0 ≤ scaledMollifier φ ℓ x :=
  mul_nonneg (inv_nonneg.mpr hℓ.le) (hφ.nonneg _)

private lemma ne_scaled_integral (φ : ℝ → ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ y : ℝ, scaledMollifier φ ℓ y) = ∫ y : ℝ, φ y := by
  unfold scaledMollifier
  rw [integral_const_mul, integral_comp_div, abs_of_pos hℓ, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hℓ.ne', one_mul]

private lemma ne_scaled_mass {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) :
    (∫ y : ℝ, scaledMollifier φ ℓ y) = 1 := by
  rw [ne_scaled_integral φ hℓ, hφ.integral_one]

private lemma ne_shifted_mass {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    (∫ y : ℝ, scaledMollifier φ ℓ (x - y)) = 1 := by
  rw [integral_sub_left_eq_self, ne_scaled_mass hφ hℓ]

private lemma ne_integrable_of_mass {k : ℝ → ℝ}
    (hk : (∫ y, k y) = 1) : Integrable k := by
  by_contra hn
  rw [integral_undef hn] at hk
  exact zero_ne_one hk

private lemma ne_scaled_zero {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ z : ℝ} (hℓ : 0 < ℓ) (hz : ℓ < |z|) :
    scaledMollifier φ ℓ z = 0 := by
  have h : 1 < |z / ℓ| := by
    rw [abs_div, abs_of_pos hℓ, lt_div_iff₀ hℓ, one_mul]
    exact hz
  simp [scaledMollifier, hφ.supp _ h]

private lemma ne_conv_far {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ x, R < |x| → f x = c) {x : ℝ} (hx : R + ℓ < |x|) :
    conv1D φ ℓ f x = c := by
  calc
    conv1D φ ℓ f x = ∫ y : ℝ, scaledMollifier φ ℓ (x - y) * c := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hy : R < |y|
      · rw [hf y hy]
      · have hxy : ℓ < |x - y| := by
          have ht := abs_add_le (x - y) y
          rw [sub_add_cancel] at ht
          linarith
        rw [ne_scaled_zero hφ hℓ hxy, zero_mul, zero_mul]
    _ = c := by rw [integral_mul_const, ne_shifted_mass hφ hℓ, one_mul]

private lemma ne_euler_far {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) {U : ℝ → EulerState} {V : EulerState}
    (hU : ∀ x, R < |x| → U x = V) {x : ℝ} (hx : R + ℓ < |x|) :
    eulerConv1D φ ℓ U x = V := by
  apply EulerState.ext
  · exact ne_conv_far hφ hℓ (fun y hy => congrArg EulerState.ρ (hU y hy)) hx
  · exact ne_conv_far hφ hℓ (fun y hy => congrArg EulerState.m (hU y hy)) hx
  · exact ne_conv_far hφ hℓ (fun y hy => congrArg EulerState.E (hU y hy)) hx

private lemma ne_kinetic_measurable {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    (ℓ : ℝ) {F : ℝ → Vel → ℝ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (kineticConv1D φ ℓ F)) := by
  have hk := ne_scaled_measurable hφ ℓ
  apply ne_param_integral
    (f := fun p : ℝ × Vel => fun y : ℝ =>
      scaledMollifier φ ℓ (p.1 - y) * F y p.2)
  exact (hk.comp (measurable_fst.fst.sub measurable_snd)).mul
    (hF.comp (measurable_snd.prodMk measurable_fst.snd))

private lemma ne_kinetic_even {φ : ℝ → ℝ} {ℓ : ℝ}
    {F : ℝ → Vel → ℝ} (hF : ∀ x, IsTransverselyEven (F x)) :
    ∀ x, IsTransverselyEven (kineticConv1D φ ℓ F x) := by
  intro x
  constructor
  · intro v
    unfold kineticConv1D conv1D
    apply integral_congr_ae
    filter_upwards with y
    rw [(hF y).1 v]
  · intro v
    unfold kineticConv1D conv1D
    apply integral_congr_ae
    filter_upwards with y
    rw [(hF y).2 v]

private lemma ne_kinetic_nonneg {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {F : ℝ → Vel → ℝ} (hF : ∀ x v, 0 ≤ F x v) :
    ∀ x v, 0 ≤ kineticConv1D φ ℓ F x v := by
  intro x v
  exact integral_nonneg fun y => mul_nonneg (ne_scaled_nonneg hφ hℓ _) (hF y v)

private lemma ne_kinetic_far {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ R : ℝ} (hℓ : 0 < ℓ) {F : ℝ → Vel → ℝ} {μ : Vel → ℝ}
    (hF : ∀ x, R < |x| → ∀ v, F x v = μ v) :
    ∀ x, R + ℓ < |x| → ∀ v, kineticConv1D φ ℓ F x v = μ v := by
  intro x hx v
  exact ne_conv_far hφ hℓ (fun y hy => hF y hy v) hx

private lemma ne_average_sub {k f : ℝ → ℝ} {c : ℝ}
    (hk : (∫ y, k y) = 1)
    (hi : Integrable (fun y => k y * (f y - c))) :
    (∫ y, k y * f y) - c = ∫ y, k y * (f y - c) := by
  have hc := (ne_integrable_of_mass hk).mul_const c
  have he : (fun y => k y * f y) =
      (fun y => k y * (f y - c)) + (fun y => k y * c) := by
    funext y
    simp only [Pi.add_apply]
    ring
  rw [he]
  change (∫ y, k y * (f y - c) + k y * c) - c = _
  rw [integral_add hi hc, integral_mul_const, hk, one_mul, add_sub_cancel_right]

private lemma ne_average_bound {k f : ℝ → ℝ} {c w d : ℝ}
    (hk : (∫ y, k y) = 1) (hkn : ∀ y, 0 ≤ k y)
    (hkm : Measurable k) (hfm : Measurable f)
    (hw : 0 < w) (hd : 0 ≤ d)
    (hb : ∀ᵐ y, w * |f y - c| ≤ d) :
    w * |(∫ y, k y * f y) - c| ≤ d := by
  have hi := (ne_integrable_of_mass hk).mul_const (d / w)
  have hdom : ∀ᵐ y, ‖k y * (f y - c)‖ ≤ k y * (d / w) := by
    filter_upwards [hb] with y hy
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkn y)]
    apply mul_le_mul_of_nonneg_left _ (hkn y)
    rw [le_div_iff₀ hw, mul_comm]
    exact hy
  have hint : Integrable (fun y => k y * (f y - c)) :=
    hi.mono' (hkm.mul (hfm.sub measurable_const)).aestronglyMeasurable hdom
  rw [ne_average_sub hk hint, mul_comm, ← le_div_iff₀ hw, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, k y * (d / w) := norm_integral_le_of_norm_le hi hdom
    _ = d / w := by rw [integral_mul_const, hk, one_mul]

private lemma ne_kinetic_gauss {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ q u d : ℝ} (hℓ : 0 < ℓ) (hd : 0 ≤ d)
    {F : ℝ → Vel → ℝ} {μ : Vel → ℝ}
    (hF : Measurable (Function.uncurry F)) (hm : Measurable μ)
    (hb : ∀ᵐ p : ℝ × Vel, weightQ q u p.2 * |F p.1 p.2 - μ p.2| ≤ d) :
    ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * |kineticConv1D φ ℓ F p.1 p.2 - μ p.2| ≤ d := by
  have hswap : QuasiMeasurePreserving
      (Prod.swap : Vel × ℝ → ℝ × Vel) volume volume := by
    refine ⟨measurable_swap.aemeasurable, ?_⟩
    change ((volume : Measure Vel).prod (volume : Measure ℝ)).map Prod.swap ≪
      (volume : Measure ℝ).prod (volume : Measure Vel)
    rw [Measure.prod_swap]
  have hs : ∀ᵐ v : Vel, ∀ᵐ y : ℝ, weightQ q u v * |F y v - μ v| ≤ d :=
    ae_ae_of_ae_prod (hswap.ae hb)
  have hconv := ne_kinetic_measurable hφ ℓ hF
  have hweight : Measurable (weightQ q u) := by
    unfold weightQ
    fun_prop
  have hset : MeasurableSet {p : ℝ × Vel |
      weightQ q u p.2 * |kineticConv1D φ ℓ F p.1 p.2 - μ p.2| ≤ d} := by
    exact measurableSet_le
      ((hweight.comp measurable_snd).mul
        (hconv.sub (hm.comp measurable_snd)).abs) measurable_const
  apply (ae_prod_iff_ae_ae hset).2
  filter_upwards with x
  filter_upwards [hs] with v hv
  exact ne_average_bound (ne_shifted_mass hφ hℓ x)
    (fun y => ne_scaled_nonneg hφ hℓ _)
    ((ne_scaled_measurable hφ ℓ).comp (measurable_const.sub measurable_id))
    (hF.comp (measurable_id.prodMk measurable_const))
    (Real.exp_pos _) hd hv

private lemma ne_deriv_zero {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {a : ℝ} (ha : 1 < |a|) : deriv φ a = 0 := by
  have he : φ =ᶠ[𝓝 a] (fun _ => (0 : ℝ)) := by
    filter_upwards [continuous_abs.continuousAt.eventually
      (lt_mem_nhds ha)] with z hz
    exact hφ.supp z hz
  rw [he.deriv_eq]
  simp

private lemma ne_deriv_continuous {φ : ℝ → ℝ} (hφ : ValidMollifier φ) :
    Continuous (deriv φ) :=
  hφ.smooth.continuous_deriv (by simp)

private lemma ne_deriv_bound {φ : ℝ → ℝ} (hφ : ValidMollifier φ) :
    ∃ C ≥ 0, ∀ z, |deriv φ z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (ne_deriv_continuous hφ).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : 1 < |z|
  · rw [ne_deriv_zero hφ hz, abs_zero]
    exact le_max_right _ _
  · have hz' := abs_le.mp (le_of_not_gt hz)
    rw [← Real.norm_eq_abs]
    exact (hC z hz').trans (le_max_left _ _)

private lemma ne_mollifier_deriv {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (x y : ℝ) :
    HasDerivAt (fun z => scaledMollifier φ ℓ (z - y))
      (ℓ⁻¹ * scaledMollifier (deriv φ) ℓ (x - y)) x := by
  have hd : Differentiable ℝ φ := hφ.smooth.differentiable (by simp)
  have hh := (hd ((x - y) / ℓ)).hasDerivAt.comp x
    (((hasDerivAt_id' x).sub_const y).div_const ℓ)
  convert hh.const_mul ℓ⁻¹ using 1
  · rfl
  · unfold scaledMollifier
    ring

private lemma ne_conv_deriv {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {f : ℝ → ℝ} (hf : Measurable f)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ y, |f y| ≤ B) (x : ℝ) :
    HasDerivAt (conv1D φ ℓ f)
      (∫ y, ℓ⁻¹ * scaledMollifier (deriv φ) ℓ (x - y) * f y) x ∧
    |∫ y, ℓ⁻¹ * scaledMollifier (deriv φ) ℓ (x - y) * f y| ≤
      (∫ y, |deriv φ y|) * ℓ⁻¹ * B := by
  obtain ⟨C, hC, hCb⟩ := ne_deriv_bound hφ
  let S := Set.Icc (x - 2 * ℓ) (x + 2 * ℓ)
  let K := ℓ⁻¹ * (ℓ⁻¹ * C) * B
  let b := S.indicator (fun _ : ℝ => K)
  let F := fun z y : ℝ => scaledMollifier φ ℓ (z - y) * f y
  let D := fun z y : ℝ => ℓ⁻¹ * scaledMollifier (deriv φ) ℓ (z - y) * f y
  let A := fun y : ℝ =>
    ℓ⁻¹ * scaledMollifier (fun a => |deriv φ a|) ℓ (x - y) * B
  have hdm := (ne_deriv_continuous hφ).measurable
  have hkm := ne_scaled_measurable hφ ℓ
  have hFm (z : ℝ) : Measurable (F z) :=
    (hkm.comp (measurable_const.sub measurable_id)).mul hf
  have hDm (z : ℝ) : Measurable (D z) := by
    unfold D scaledMollifier
    fun_prop
  have hAm : Measurable A := by
    unfold A scaledMollifier
    fun_prop
  have hbi : Integrable b := by
    have hs : (volume : Measure ℝ) S ≠ ⊤ := measure_Icc_lt_top.ne
    have hi : IntegrableOn (fun _ : ℝ => K) S volume :=
      integrableOn_const (C := K) hs
    exact hi.integrable_indicator measurableSet_Icc
  have hFi (z : ℝ) : Integrable (F z) := by
    have hi := (ne_integrable_of_mass (ne_shifted_mass hφ hℓ z)).mul_const B
    apply hi.mono' (hFm z).aestronglyMeasurable
    filter_upwards with y
    change ‖scaledMollifier φ ℓ (z - y) * f y‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ne_scaled_nonneg hφ hℓ _)]
    exact mul_le_mul_of_nonneg_left (hb y) (ne_scaled_nonneg hφ hℓ _)
  have hlocal (y z : ℝ) (hz : z ∈ Metric.ball x ℓ) :
      ℓ⁻¹ * (ℓ⁻¹ * |deriv φ ((z - y) / ℓ)|) * B ≤ b y := by
    by_cases hy : y ∈ S
    · rw [show b y = K from Set.indicator_of_mem hy _]
      unfold K
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hCb _) (inv_nonneg.mpr hℓ.le))
          (inv_nonneg.mpr hℓ.le)) hB
    · have hz' := Metric.mem_ball.mp hz
      rw [Real.dist_eq] at hz'
      have hz'' := abs_lt.mp hz'
      have hzy : ℓ < |z - y| := by
        by_contra! he
        have hh := abs_le.mp he
        apply hy
        exact ⟨by linarith, by linarith⟩
      have ha : 1 < |(z - y) / ℓ| := by
        rw [abs_div, abs_of_pos hℓ, lt_div_iff₀ hℓ, one_mul]
        exact hzy
      rw [show b y = 0 from Set.indicator_of_notMem hy _, ne_deriv_zero hφ ha]
      simp
  have hpoint (y z : ℝ) :
      ‖D z y‖ ≤ ℓ⁻¹ * (ℓ⁻¹ * |deriv φ ((z - y) / ℓ)|) * B := by
    unfold D scaledMollifier
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hℓ)]
    exact mul_le_mul_of_nonneg_left (hb y) (by positivity)
  have hAi : Integrable A := by
    apply hbi.mono' hAm.aestronglyMeasurable
    filter_upwards with y
    have hx := hlocal y x (Metric.mem_ball_self hℓ)
    change ‖ℓ⁻¹ * (ℓ⁻¹ * |deriv φ ((x - y) / ℓ)|) * B‖ ≤ b y
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hx
  have hder : HasDerivAt (fun z => ∫ y, F z y) (∫ y, D x y) x := by
    have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := F) (F' := D) (bound := b)
      (Metric.ball_mem_nhds x hℓ)
      (Eventually.of_forall fun z => (hFm z).aestronglyMeasurable)
      (hFi x) (hDm x).aestronglyMeasurable
      (Eventually.of_forall fun y z hz => (hpoint y z).trans (hlocal y z hz))
      hbi
      (Eventually.of_forall fun y z _ =>
        (ne_mollifier_deriv hφ hℓ z y).mul_const (f y))
    exact hh.2
  refine ⟨hder, ?_⟩
  change |∫ y, D x y| ≤ _
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, A y :=
      norm_integral_le_of_norm_le hAi (Eventually.of_forall fun y => hpoint y x)
    _ = _ := by
      unfold A
      rw [integral_mul_const, integral_const_mul, integral_sub_left_eq_self,
        ne_scaled_integral _ hℓ]
      ring

private lemma ne_gradient {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hℓ : 0 < ℓ) {F : ℝ → Vel → ℝ}
    (hm : Measurable (Function.uncurry F)) {μ : Vel → ℝ} {q u d : ℝ}
    (hd : 0 ≤ d) (hb : ∀ x v, weightQ q u v * |F x v - μ v| ≤ d)
    (x : ℝ) (v : Vel) :
    DifferentiableAt ℝ (fun y => kineticConv1D φ ℓ F y v) x ∧
      weightQ q u v * |deriv (fun y => kineticConv1D φ ℓ F y v) x| ≤
        (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d := by
  let w := weightQ q u v
  let f := fun y => F y v - μ v
  have hw : 0 < w := Real.exp_pos _
  have hf : Measurable f :=
    (hm.comp (measurable_id.prodMk measurable_const)).sub measurable_const
  have hbd (y : ℝ) : |f y| ≤ d / w := by
    rw [le_div_iff₀ hw, mul_comm]
    exact hb y v
  obtain ⟨hder, hbound⟩ :=
    ne_conv_deriv hφ hℓ hf (div_nonneg hd hw.le) hbd x
  have he : (fun y => kineticConv1D φ ℓ F y v) =
      (fun y => conv1D φ ℓ f y + μ v) := by
    funext z
    have hi := (ne_integrable_of_mass (ne_shifted_mass hφ hℓ z)).mul_const (d / w)
    have hint : Integrable (fun y => scaledMollifier φ ℓ (z - y) * f y) := by
      apply hi.mono'
        (((ne_scaled_measurable hφ ℓ).comp
          (measurable_const.sub measurable_id)).mul hf).aestronglyMeasurable
      filter_upwards with y
      change ‖scaledMollifier φ ℓ (z - y) * f y‖ ≤ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ne_scaled_nonneg hφ hℓ _)]
      exact mul_le_mul_of_nonneg_left (hbd y) (ne_scaled_nonneg hφ hℓ _)
    exact (sub_eq_iff_eq_add.mp
      (ne_average_sub (f := fun y => F y v) (c := μ v)
        (ne_shifted_mass hφ hℓ z) hint))
  rw [he]
  have hh := hder.add_const (μ v)
  refine ⟨hh.differentiableAt, ?_⟩
  rw [hh.deriv]
  calc
    _ ≤ w * ((∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * (d / w)) :=
      mul_le_mul_of_nonneg_left hbound hw.le
    _ = _ := by field_simp

private lemma ne_hnorm_measurable {μ : Vel → ℝ} {b : ℝ}
    {f : ℝ → Vel → ℝ} (hm : Measurable μ)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => normHbeta μ b (f x)) := by
  unfold normHbeta
  apply Measurable.sqrt
  apply ne_param_integral
  exact ((by fun_prop : Measurable (fun p : ℝ × Vel =>
    Real.exp (2 * b * ‖p.2‖ ^ 2))).mul (hf.pow_const 2)).div
      (hm.comp measurable_snd)

private lemma ne_linf_ae {f : ℝ → ℝ} {B : ℝ}
    (hfin : eLpNorm f ⊤ volume ≠ ⊤)
    (hb : (eLpNorm f ⊤ volume).toReal ≤ B)
    (hm : Measurable f) :
    ∀ᵐ x, f x ≤ B := by
  have he : eLpNorm f ⊤ volume = eLpNormEssSup f volume := by
    apply eLpNorm_exponent_top <;> exact hm.aestronglyMeasurable
  rw [he] at hfin hb
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume)] with x hx
  have hh := (ENNReal.toReal_mono hfin hx).trans hb
  have ha : |f x| ≤ B := by
    simpa [Real.norm_eq_abs] using hh
  exact (le_abs_self _).trans ha

private lemma ne_linf_bound {f : ℝ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hb : ∀ x, |f x| ≤ B) (hm : Measurable f) :
    eLpNorm f ⊤ volume ≠ ⊤ ∧ (eLpNorm f ⊤ volume).toReal ≤ B := by
  have he : eLpNorm f ⊤ volume ≤ ENNReal.ofReal B := by
    have ht : eLpNorm f ⊤ volume = eLpNormEssSup f volume := by
      apply eLpNorm_exponent_top <;> exact hm.aestronglyMeasurable
    rw [ht]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using hb x)
  exact ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top he,
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (ENNReal.toReal_ofReal hB).le⟩

private lemma ne_freq_growth {U : EulerState} (hU : U.IsPhysical)
    {a : ℝ} (ha : 0 < a) :
    ∃ C > 0, ∀ v, collFreq (localMaxwellian U) v ≤ C * Real.exp (a * ‖v‖ ^ 2) := by
  let μ := localMaxwellian U
  have hm : Measurable μ := ne_maxwellian_measurable U
  have hp (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hn (v : Vel) : 0 ≤ collFreq μ v :=
    mul_nonneg Real.pi_pos.le (integral_nonneg fun z =>
      mul_nonneg (norm_nonneg _) (hp z).le)
  have he (v : Vel) : 1 ≤ Real.exp (a * ‖v‖ ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  by_cases h : ∃ v, 0 < collFreq μ v
  · obtain ⟨v, hv⟩ := h
    by_cases h' : ∃ w, collFreq μ v < collFreq μ w
    · obtain ⟨w, hw⟩ := h'
      have hvw : v ≠ w := by
        intro h
        subst w
        exact lt_irrefl _ hw
      have hi (z : Vel) (hz : 0 < collFreq μ z) :
          Integrable (fun y => ‖z - y‖ * μ y) := by
        by_contra hbad
        unfold collFreq at hz
        rw [integral_undef hbad, mul_zero] at hz
        exact lt_irrefl _ hz
      have hiv := hi v hv
      have hiw := hi w (hv.trans hw)
      have hd : 0 < ‖v - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hvw)
      have hμi : Integrable μ := by
        apply ((hiv.add hiw).const_mul ‖v - w‖⁻¹).mono' hm.aestronglyMeasurable
        filter_upwards with y
        simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_pos (hp y)]
        rw [← add_mul, ← mul_assoc]
        apply le_mul_of_one_le_left (hp y).le
        rw [one_le_inv_mul₀ hd]
        rw [norm_sub_rev w y]
        simpa only [dist_eq_norm] using dist_triangle v y w
      let m := ∫ y, μ y
      let A := ∫ y, ‖v - y‖ * μ y
      have hm0 : 0 ≤ m := integral_nonneg fun y => (hp y).le
      have hA0 : 0 ≤ A :=
        integral_nonneg fun y => mul_nonneg (norm_nonneg _) (hp y).le
      let L := 1 + a⁻¹ + ‖v‖
      have hL : 0 < L := by unfold L; positivity
      refine ⟨Real.pi * (L * m + A) + 1, by positivity, fun z => ?_⟩
      let E := Real.exp (a * ‖z‖ ^ 2)
      have hE : 1 ≤ E := he z
      have hzsq : ‖z‖ ^ 2 ≤ a⁻¹ * E := by
        rw [← div_eq_inv_mul, le_div_iff₀ ha]
        have ht := Real.add_one_le_exp (a * ‖z‖ ^ 2)
        unfold E
        nlinarith
      have hd' : ‖z - v‖ ≤ L * E := by
        have h1 := norm_sub_le z v
        have h2 := mul_le_mul_of_nonneg_left hE (norm_nonneg v)
        unfold L
        nlinarith [sq_nonneg (‖z‖ - 1)]
      have hdom (y : Vel) :
          ‖z - y‖ * μ y ≤ L * E * μ y + ‖v - y‖ * μ y := by
        rw [← add_mul]
        apply mul_le_mul_of_nonneg_right _ (hp y).le
        have ht : ‖z - y‖ ≤ ‖z - v‖ + ‖v - y‖ := by
          simpa [dist_eq_norm] using dist_triangle z v y
        linarith
      have hright := (hμi.const_mul (L * E)).add hiv
      have hleft : Integrable (fun y => ‖z - y‖ * μ y) := by
        apply hright.mono' (by fun_prop)
        filter_upwards with y
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (norm_nonneg _) (hp y).le)]
        exact hdom y
      have hle := integral_mono hleft hright hdom
      simp only [Pi.add_apply] at hle
      rw [integral_add (hμi.const_mul (L * E)) hiv, integral_const_mul] at hle
      change (∫ y, ‖z - y‖ * μ y) ≤ L * E * m + A at hle
      change Real.pi * (∫ y, ‖z - y‖ * μ y) ≤ (Real.pi * (L * m + A) + 1) * E
      calc
        _ ≤ Real.pi * (L * E * m + A) :=
          mul_le_mul_of_nonneg_left hle Real.pi_pos.le
        _ ≤ Real.pi * (L * m + A) * E := by
          rw [mul_assoc Real.pi (L * m + A) E]
          apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
          nlinarith [mul_le_mul_of_nonneg_left hE hA0]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    · push_neg at h'
      exact ⟨collFreq μ v, hv, fun z =>
        (h' z).trans (le_mul_of_one_le_right hv.le (he z))⟩
  · push_neg at h
    exact ⟨1, one_pos, fun v => (h v).trans (by positivity)⟩

private lemma ne_V_embedding {U : EulerState} (hU : U.IsPhysical)
    {b : ℝ} (hb : 0 < b) :
    let μ := localMaxwellian U
    ∃ L > 0, ∀ g : Vel → ℝ, Measurable g →
      Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) →
      Integrable (fun v => collFreq μ v * (g v) ^ 2 / μ v) ∧
      normV μ g ≤ L * normHbeta μ b g := by
  let μ := localMaxwellian U
  have hμ : Measurable μ := ne_maxwellian_measurable U
  have hμp (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hν : Measurable (collFreq μ) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    exact (measurable_fst.sub measurable_snd).norm.mul (hμ.comp measurable_snd)
  obtain ⟨C, hC, hbound⟩ := ne_freq_growth hU (show 0 < 2 * b by positivity)
  refine ⟨Real.sqrt C, Real.sqrt_pos.2 hC, ?_⟩
  intro g hg hi
  let f := fun v => collFreq μ v * (g v) ^ 2 / μ v
  let k := fun v => Real.exp (2 * b * ‖v‖ ^ 2) * (g v) ^ 2 / μ v
  have hn (v : Vel) : 0 ≤ f v := by
    have hνn : 0 ≤ collFreq μ v :=
      mul_nonneg Real.pi_pos.le (integral_nonneg fun z =>
        mul_nonneg (norm_nonneg _) (hμp z).le)
    exact div_nonneg (mul_nonneg hνn (sq_nonneg _)) (hμp v).le
  have hle (v : Vel) : f v ≤ C * k v := by
    unfold f k
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hbound v) (sq_nonneg _)) (hμp v).le
  have hi' : Integrable f := by
    have hfm : Measurable f := (hν.mul (hg.pow_const 2)).div hμ
    apply (hi.const_mul C).mono' hfm.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (hn v)]
    exact hle v
  refine ⟨hi', ?_⟩
  have h := integral_mono hi' (hi.const_mul C) hle
  rw [integral_const_mul] at h
  exact (Real.sqrt_le_sqrt h).trans (Real.sqrt_mul hC.le _).le

private def ne_VBall (μ : Vel → ℝ) (η : ℝ) (F : ℝ → ℝ → Vel → ℝ)
    (t : ℝ) : Prop :=
  ∀ᵐ x : ℝ,
    Integrable (fun v : Vel => collFreq μ v * (F t x v - μ v) ^ 2 / μ v) ∧
    normV μ (fun v => F t x v - μ v) ≤ η

private def ne_HBall (μ : Vel → ℝ) (b r : ℝ) (F : ℝ → ℝ → Vel → ℝ)
    (t : ℝ) : Prop :=
  ∀ᵐ x : ℝ,
    Integrable (fun v : Vel =>
      Real.exp (2 * b * ‖v‖ ^ 2) * (F t x v - μ v) ^ 2 / μ v) ∧
    normHbeta μ b (fun v => F t x v - μ v) ≤ r

private def ne_GBall (U : EulerState) (q B : ℝ) (F : ℝ → ℝ → Vel → ℝ)
    (t : ℝ) : Prop :=
  ∀ᵐ p : ℝ × Vel,
    weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ B

private lemma ne_HBall_congr {μ : Vel → ℝ} {b r t : ℝ}
    {F G : ℝ → ℝ → Vel → ℝ}
    (he : ∀ᵐ p : ℝ × Vel, F t p.1 p.2 = G t p.1 p.2)
    (hF : ne_HBall μ b r F t) : ne_HBall μ b r G t := by
  filter_upwards [ae_ae_of_ae_prod he, hF] with x hx h
  have he' : (fun v => Real.exp (2 * b * ‖v‖ ^ 2) *
      (F t x v - μ v) ^ 2 / μ v) =ᵐ[volume]
      (fun v => Real.exp (2 * b * ‖v‖ ^ 2) *
      (G t x v - μ v) ^ 2 / μ v) := by
    filter_upwards [hx] with v hv
    rw [hv]
  refine ⟨h.1.congr he', ?_⟩
  unfold normHbeta
  rw [← integral_congr_ae he']
  exact h.2

private lemma ne_pos_integral {f : Vel → ℝ} (hi : Integrable f)
    (hp : ∀ᵐ v, 0 < f v) : 0 < ∫ v, f v := by
  have hn : ∀ᵐ v, 0 ≤ f v := hp.mono fun _ h => h.le
  refine lt_of_le_of_ne (integral_nonneg_of_ae hn) ?_
  intro he
  have hz : f =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hn hi).mp he.symm
  obtain ⟨v, hv, hv'⟩ := (hp.and hz).exists
  exact hv.ne' hv'

private lemma ne_gauss_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun v : Vel => Real.exp (-(a * ‖v‖ ^ 2))) := by
  let c := Real.sqrt (2 * a)
  let f := standardMaxwellian 3
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hp (v : Vel) : 0 < f v :=
    globalMaxwellian_pos one_pos one_pos 0 v
  have hf : 0 < ∫ v : Vel, f v :=
    ne_pos_integral (integrable_standardMaxwellian 3) (Eventually.of_forall hp)
  have hi : Integrable (fun v : Vel => f (c • v)) := by
    by_contra hbad
    have he := integral_undef hbad
    rw [Measure.integral_comp_smul, smul_eq_mul] at he
    exact (mul_ne_zero (by positivity) hf.ne') he
  have he (v : Vel) : f (c • v) = f 0 * Real.exp (-(a * ‖v‖ ^ 2)) := by
    have hs : ‖c • v‖ ^ 2 = 2 * a * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hc2]
    have hx : -(‖c • v‖ ^ 2) / (2 * (1 : ℝ)) = -(a * ‖v‖ ^ 2) := by
      rw [hs]
      ring
    unfold f standardMaxwellian globalMaxwellian
    simp only [mul_one] at hx
    simp only [sub_zero, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
      neg_zero, zero_div, Real.exp_zero, mul_one, hx]
  have hi' := hi.const_mul (f 0)⁻¹
  simpa only [he, inv_mul_cancel_left₀ (hp 0).ne'] using hi'

private lemma ne_freq_pos_rest {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) (v : Vel) :
    0 < collFreq (localMaxwellian U) v := by
  let a := 1 / (4 * U.temp)
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  let E := fun w : Vel => Real.exp (-(a * ‖w‖ ^ 2))
  let L := ‖v‖ + 1 + a⁻¹
  have ht := EulerState.temp_pos hU
  have hρ := hU.1
  have ha : 0 < a := by unfold a; positivity
  have hA : 0 < A := by unfold A; positivity
  have hL : 0 < L := by unfold L; positivity
  have hE (w : Vel) : 0 < E w := Real.exp_pos _
  have hμ (w : Vel) : localMaxwellian U w = A * (E w * E w) := by
    unfold localMaxwellian
    rw [h0, zero_smul, sub_zero]
    unfold E A
    rw [← Real.exp_add]
    congr 2
    unfold a
    field_simp
    <;> ring
  have hbound (w : Vel) : ‖v - w‖ ≤ L * Real.exp (a * ‖w‖ ^ 2) := by
    have h1 : 1 ≤ Real.exp (a * ‖w‖ ^ 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have h2 : ‖w‖ ^ 2 ≤ a⁻¹ * Real.exp (a * ‖w‖ ^ 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ ha]
      nlinarith [Real.add_one_le_exp (a * ‖w‖ ^ 2)]
    have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
    unfold L
    nlinarith [norm_sub_le v w, sq_nonneg (‖w‖ - 1)]
  have hi : Integrable (fun w => ‖v - w‖ * localMaxwellian U w) := by
    have hm := ne_maxwellian_measurable U
    apply ((ne_gauss_integrable ha).const_mul (L * A)).mono' (by fun_prop)
    filter_upwards with w
    change ‖‖v - w‖ * localMaxwellian U w‖ ≤ L * A * E w
    rw [Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU w).le)]
    have he : Real.exp (a * ‖w‖ ^ 2) * E w = 1 := by
      unfold E
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      _ ≤ L * Real.exp (a * ‖w‖ ^ 2) * localMaxwellian U w :=
        mul_le_mul_of_nonneg_right (hbound w) (localMaxwellian_pos hU w).le
      _ = L * A * E w * (Real.exp (a * ‖w‖ ^ 2) * E w) := by
        rw [hμ]
        ring
      _ = _ := by rw [he, mul_one]
  apply mul_pos Real.pi_pos
  apply ne_pos_integral hi
  have hne : ∀ᵐ w : Vel, w ≠ v := by
    simp [ae_iff]
  filter_upwards [hne] with w hw
  exact mul_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hw)))
    (localMaxwellian_pos hU w)

private lemma ne_gauss_V_embedding {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq : 1 / (4 * U.temp) < q) :
    ∃ L > 0, ∀ {B : ℝ}, 0 ≤ B → ∀ g : Vel → ℝ, Measurable g →
      (∀ᵐ v, weightQ q U.bulkVel v * |g v| ≤ B) →
      Integrable (fun v => collFreq (localMaxwellian U) v *
        (g v) ^ 2 / localMaxwellian U v) ∧
      normV (localMaxwellian U) g ≤ L * B := by
  let a := (q - 1 / (4 * U.temp)) / 2
  have ha : 0 < a := div_pos (sub_pos.mpr hq) (by norm_num)
  let μ := localMaxwellian U
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have ht := EulerState.temp_pos hU
  have hρ := hU.1
  have hA : 0 < A := by unfold A; positivity
  have hmp (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hmm : Measurable μ := ne_maxwellian_measurable U
  have hνm : Measurable (collFreq μ) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    exact (measurable_fst.sub measurable_snd).norm.mul (hmm.comp measurable_snd)
  have hνp (v : Vel) : 0 ≤ collFreq μ v :=
    mul_nonneg Real.pi_pos.le (integral_nonneg fun w =>
      mul_nonneg (norm_nonneg _) (hmp w).le)
  obtain ⟨C, hC, hν⟩ := ne_freq_growth hU ha
  obtain ⟨c, hc, _, _, hw⟩ :=
    weightQ_equiv_unshifted (ubar := U.bulkVel)
      (show 0 < 2 * a by positivity)
      (show 2 * a < 4 * a by linarith)
      (show 4 * a < 4 * a + 1 by linarith)
  let E := fun v : Vel => Real.exp (-(a * ‖v‖ ^ 2))
  let D := C / (A * c)
  have hD : 0 < D := by unfold D; positivity
  have hE : Integrable E := ne_gauss_integrable ha
  have hEp (v : Vel) : 0 < E v := Real.exp_pos _
  have hI : 0 ≤ ∫ v, E v := integral_nonneg fun v => (hEp v).le
  have hid (v : Vel) :
      μ v * weightQ q U.bulkVel v ^ 2 =
        A * weightQ (4 * a) U.bulkVel v := by
    rw [pow_two (weightQ q U.bulkVel v)]
    unfold μ localMaxwellian A weightQ
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add]
    congr 2
    unfold a
    field_simp
    <;> ring
  refine ⟨Real.sqrt (D * ∫ v, E v) + 1, by positivity, ?_⟩
  intro B hB g hg hb
  let f := fun v => collFreq μ v * (g v) ^ 2 / μ v
  have hfm : Measurable f := (hνm.mul (hg.pow_const 2)).div hmm
  have hfn (v : Vel) : 0 ≤ f v :=
    div_nonneg (mul_nonneg (hνp v) (sq_nonneg _)) (hmp v).le
  have hdom : ∀ᵐ v, f v ≤ D * B ^ 2 * E v := by
    filter_upwards [hb] with v hv
    have hwq : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    have hsq := pow_le_pow_left₀ (mul_nonneg hwq.le (abs_nonneg _)) hv 2
    have he : E v * weightQ0 (2 * a) v = Real.exp (a * ‖v‖ ^ 2) := by
      unfold E weightQ0
      rw [← Real.exp_add]
      congr 1
      ring
    unfold f
    rw [div_le_iff₀ (hmp v)]
    apply le_of_mul_le_mul_right _ (pow_pos hwq 2)
    calc
      _ = collFreq μ v * (weightQ q U.bulkVel v * |g v|) ^ 2 := by
        rw [mul_pow, sq_abs]
        ring
      _ ≤ C * Real.exp (a * ‖v‖ ^ 2) * B ^ 2 :=
        mul_le_mul (hν v) hsq (sq_nonneg _) (by positivity)
      _ = D * B ^ 2 * E v * (A * (c * weightQ0 (2 * a) v)) := by
        rw [← he]
        unfold D
        field_simp
        <;> ring
      _ ≤ D * B ^ 2 * E v * (A * weightQ (4 * a) U.bulkVel v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hw v).1 hA.le)
          (mul_nonneg (mul_nonneg hD.le (sq_nonneg _)) (hEp v).le)
      _ = _ := by rw [← hid]; ring
  have hi : Integrable f := by
    apply (hE.const_mul (D * B ^ 2)).mono' hfm.aestronglyMeasurable
    filter_upwards [hdom] with v hv
    rw [Real.norm_of_nonneg (hfn v)]
    exact hv
  refine ⟨hi, ?_⟩
  have hle := integral_mono_ae hi (hE.const_mul (D * B ^ 2)) hdom
  rw [integral_const_mul] at hle
  change Real.sqrt (∫ v, f v) ≤ _
  calc
    _ ≤ Real.sqrt (D * B ^ 2 * ∫ v, E v) := Real.sqrt_le_sqrt hle
    _ = Real.sqrt (D * ∫ v, E v) * B := by
      rw [show D * B ^ 2 * (∫ v, E v) = (D * ∫ v, E v) * B ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hD.le hI), Real.sqrt_sq hB]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB

private abbrev ne_Field := ℝ → ℝ → Vel → ℝ

private def ne_Joint (f : ne_Field) : Prop :=
  Measurable (fun p : ℝ × ℝ × Vel => f p.1 p.2.1 p.2.2)

private def ne_Box (q a b R : ℝ) (f : ne_Field) : Prop :=
  ∀ s ∈ Set.Icc a b, ∀ᵐ p : ℝ × Vel,
    weightQ0 q p.2 * |f s p.1 p.2| ≤ R

private def ne_Close (q a b D : ℝ) (f g : ne_Field) : Prop :=
  ∀ s ∈ Set.Icc a b, ∀ᵐ p : ℝ × Vel,
    weightQ0 q p.2 * |f s p.1 p.2 - g s p.1 p.2| ≤ D

private lemma ne_real_limit {u : ℕ → ℝ} {r : ℕ → ℝ} {w : ℝ}
    (hw : 0 < w) (hr : Tendsto r atTop (𝓝 0))
    (h : ∀ n m : ℕ, n ≤ m → w * |u n - u m| ≤ r n) :
    ∃ z : ℝ, Tendsto u atTop (𝓝 z) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro e he
  have hpos := mul_pos hw he
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hr.eventually (gt_mem_nhds hpos))
  refine ⟨N, ?_⟩
  intro i hi j hj
  rw [Real.dist_eq]
  rcases le_total i j with hij | hji
  · exact lt_of_mul_lt_mul_left ((h i j hij).trans_lt (hN i hi)) hw.le
  · rw [abs_sub_comm]
    exact lt_of_mul_lt_mul_left ((h j i hji).trans_lt (hN j hj)) hw.le

set_option maxHeartbeats 800000 in
private lemma ne_picard {q a b R : ℝ} (hR : 0 ≤ R)
    (P : ne_Field → ne_Field)
    (hmap : ∀ f, ne_Joint f → ne_Box q a b R f →
      ne_Joint (P f) ∧ ne_Box q a b R (P f))
    (hlip : ∀ f g, ne_Joint f → ne_Joint g →
      ne_Box q a b R f → ne_Box q a b R g →
      ∀ D ≥ 0, ne_Close q a b D f g →
        ne_Close q a b (D / 2) (P f) (P g)) :
    ∃ f : ne_Field, ne_Joint f ∧ ne_Box q a b R f ∧
      ∀ t ∈ Set.Icc a b, ∀ᵐ p : ℝ × Vel, f t p.1 p.2 = P f t p.1 p.2 := by
  let u : ℕ → ne_Field := fun n => P^[n] (fun _ _ _ => 0)
  have hu0 : u 0 = (fun _ _ _ => 0) := rfl
  have hus (n : ℕ) : u (n + 1) = P (u n) := by
    exact Function.iterate_succ_apply' P n _
  have hu (n : ℕ) : ne_Joint (u n) ∧ ne_Box q a b R (u n) := by
    induction n with
    | zero =>
      rw [hu0]
      refine ⟨measurable_const, ?_⟩
      intro t ht
      filter_upwards with p
      simpa using hR
    | succ n ih =>
      rw [hus]
      exact hmap _ ih.1 ih.2
  let r := fun n : ℕ => (1 / 2 : ℝ) ^ n * R
  have hrp (n : ℕ) : 0 ≤ r n := by unfold r; positivity
  have hr : Tendsto r atTop (𝓝 0) := by
    have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 < 1)
    simpa only [zero_mul, r] using hh.mul_const R
  have hdiff (n m : ℕ) (hnm : n ≤ m) :
      ne_Close q a b (r n) (u n) (u m) := by
    induction n generalizing m with
    | zero =>
      intro t ht
      filter_upwards [(hu m).2 t ht] with p hp
      simpa only [hu0, zero_sub, abs_neg, r, pow_zero, one_mul] using hp
    | succ n ih =>
      cases m with
      | zero => omega
      | succ m =>
        have hh := hlip _ _ (hu n).1 (hu m).1 (hu n).2 (hu m).2
          (r n) (hrp n) (ih m (by omega))
        rw [hus n, hus m, show r (n + 1) = r n / 2 by
          unfold r; rw [pow_succ]; ring]
        exact hh
  let X := ℝ × ℝ × Vel
  let U := fun (n : ℕ) (p : X) => u n p.1 p.2.1 p.2.2
  let W := fun p : X => weightQ0 q p.2.2
  have hUm (n : ℕ) : Measurable (U n) := (hu n).1
  have hW : Measurable W := by
    unfold W weightQ0
    fun_prop
  let S : Set X := {p | ∀ n m : ℕ, n ≤ m →
    W p * |U n p - U m p| ≤ r n}
  have hSm : MeasurableSet S := by
    simp only [S, Set.setOf_forall]
    refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (hW.mul ((hUm n).sub (hUm m)).abs) measurable_const
  let V := fun n => S.indicator (U n)
  have hVm (n : ℕ) : Measurable (V n) := (hUm n).indicator hSm
  have hlim (p : X) : ∃ z : ℝ, Tendsto (fun n => V n p) atTop (𝓝 z) := by
    by_cases hp : p ∈ S
    · have hh := ne_real_limit (u := fun n => U n p)
        (show 0 < W p from Real.exp_pos _) hr hp
      simpa only [V, Set.indicator_of_mem hp] using hh
    · refine ⟨0, ?_⟩
      simpa only [V, Set.indicator_of_notMem hp] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  choose L hL using hlim
  have hLm : Measurable L :=
    measurable_of_tendsto_metrizable hVm (tendsto_pi_nhds.2 hL)
  let f : ne_Field := fun t x v => L (t, x, v)
  have hfm : ne_Joint f := hLm
  have hgood (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∀ᵐ p : ℝ × Vel, (t, p) ∈ S := by
    change ∀ᵐ p : ℝ × Vel, ∀ n m : ℕ, n ≤ m →
      W (t, p) * |U n (t, p) - U m (t, p)| ≤ r n
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun m => ?_
    by_cases hnm : n ≤ m
    · filter_upwards [hdiff n m hnm t ht] with p hp
      exact fun _ => hp
    · exact Eventually.of_forall fun _ h => False.elim (hnm h)
  have htend (t : ℝ) (ht : t ∈ Set.Icc a b) :
      ∀ᵐ p : ℝ × Vel,
        Tendsto (fun n => u n t p.1 p.2) atTop (𝓝 (f t p.1 p.2)) := by
    filter_upwards [hgood t ht] with p hp
    simpa only [V, Set.indicator_of_mem hp, U, f] using hL (t, p)
  have hfb : ne_Box q a b R f := by
    intro t ht
    have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
        weightQ0 q p.2 * |u n t p.1 p.2| ≤ R :=
      ae_all_iff.2 fun n => (hu n).2 t ht
    filter_upwards [htend t ht, hall] with p hp h
    exact le_of_tendsto (hp.abs.const_mul (weightQ0 q p.2))
      (Eventually.of_forall h)
  have hnear (n : ℕ) : ne_Close q a b (r n) (u n) f := by
    intro t ht
    filter_upwards [hgood t ht, htend t ht] with p hp ht'
    apply le_of_tendsto
      (((tendsto_const_nhds.sub ht').abs).const_mul (weightQ0 q p.2))
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hp n m hm
  refine ⟨f, hfm, hfb, ?_⟩
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      weightQ0 q p.2 * |u (n + 1) t p.1 p.2 - P f t p.1 p.2| ≤ r n / 2 := by
    refine ae_all_iff.2 fun n => ?_
    rw [hus]
    exact hlip _ _ (hu n).1 hfm (hu n).2 hfb (r n) (hrp n) (hnear n) t ht
  filter_upwards [htend t ht, hall] with p hp h
  have ht' : Tendsto (fun n => u (n + 1) t p.1 p.2) atTop
      (𝓝 (f t p.1 p.2)) :=
    hp.comp (tendsto_add_atTop_nat 1)
  have hh : weightQ0 q p.2 * |f t p.1 p.2 - P f t p.1 p.2| ≤ 0 := by
    have hz : Tendsto (fun n => r n / 2) atTop (𝓝 0) := by
      simpa only [zero_div] using hr.div_const 2
    exact le_of_tendsto_of_tendsto
      ((ht'.sub_const (P f t p.1 p.2)).abs.const_mul (weightQ0 q p.2))
      hz (Eventually.of_forall h)
  have hw : 0 < weightQ0 q p.2 := Real.exp_pos _
  have hz : |f t p.1 p.2 - P f t p.1 p.2| ≤ 0 :=
    le_of_mul_le_mul_left (by simpa only [mul_zero] using hh) hw
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hz (abs_nonneg _)))

private lemma ne_damped_scalar {ε ν w B t a : ℝ} {H : ℝ → ℝ}
    (hε : 0 < ε) (hw : 0 < w) (ht : 0 ≤ t)
    (ha : w * |a| ≤ B)
    (hH : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), w * |H s| ≤ ν * B) :
    w * |Real.exp (-(ν * (t - 0) / ε)) * a +
      ε⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(ν * (t - s) / ε)) * H s| ≤ B := by
  let z := fun s : ℝ => Real.exp (-(ν * (t - s) / ε))
  let D := fun s : ℝ => z s * (ν / ε)
  have hz (s : ℝ) : 0 < z s := Real.exp_pos _
  have hd (s : ℝ) : HasDerivAt z (D s) s := by
    have hh := ((((hasDerivAt_id' s).const_sub t).const_mul ν).div_const ε).neg.exp
    change HasDerivAt z (z s * -(ν * -1 / ε)) s at hh
    rw [show D s = z s * -(ν * -1 / ε) by unfold D; ring]
    exact hh
  have hc : Continuous D := by
    unfold D z
    fun_prop
  have hi : IntervalIntegrable D volume 0 t := hc.intervalIntegrable _ _
  have he : (∫ s in (0 : ℝ)..t, D s) = z t - z 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  have hzt : z t = 1 := by simp [z]
  rw [hzt, intervalIntegral.integral_of_le ht] at he
  have hdom : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      ‖z s * H s‖ ≤ D s * (ε * B / w) := by
    filter_upwards [hH] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hz s)]
    have hs' : |H s| ≤ ν * B / w := by
      rw [le_div_iff₀ hw, mul_comm]
      exact hs
    calc
      _ ≤ z s * (ν * B / w) := mul_le_mul_of_nonneg_left hs' (hz s).le
      _ = D s * (ε * B / w) := by
        unfold D
        field_simp
  have hdi : Integrable D (volume.restrict (Set.Ioc 0 t)) := hi.1
  have hle := norm_integral_le_of_norm_le (hdi.mul_const (ε * B / w)) hdom
  rw [Real.norm_eq_abs, integral_mul_const, he] at hle
  change w * |z 0 * a + ε⁻¹ * ∫ s in (0 : ℝ)..t, z s * H s| ≤ B
  rw [intervalIntegral.integral_of_le ht]
  let J := ∫ s in Set.Ioc 0 t, z s * H s
  change w * |z 0 * a + ε⁻¹ * J| ≤ B
  calc
    _ ≤ w * (|z 0 * a| + |ε⁻¹ * J|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le
    _ = z 0 * (w * |a|) + (w * ε⁻¹) * |J| := by
      rw [abs_mul, abs_mul, abs_of_pos (hz 0), abs_of_pos (inv_pos.mpr hε)]
      ring
    _ ≤ z 0 * B + (w * ε⁻¹) * ((1 - z 0) * (ε * B / w)) :=
      add_le_add (mul_le_mul_of_nonneg_left ha (hz 0).le)
        (mul_le_mul_of_nonneg_left hle (by positivity))
    _ = B := by
      field_simp
      <;> ring

private lemma ne_line_estimate {ε ν w K D a t : ℝ} {H : ℝ → ℝ}
    (hε : 0 < ε) (hν : 0 ≤ ν) (hw : 0 < w)
    (hK : 0 ≤ K) (hD : 0 ≤ D) (hat : a ≤ t)
    (hm : Measurable H)
    (hb : ∀ᵐ s ∂volume.restrict (Set.Ioc a t),
      w * |H s| ≤ (K + ν / 4) * D) :
    IntegrableOn (fun s => Real.exp (-(ν * (t - s) / ε)) * H s)
      (Set.Ioc a t) ∧
    w * |ε⁻¹ * ∫ s in Set.Ioc a t,
      Real.exp (-(ν * (t - s) / ε)) * H s| ≤
        (K * (t - a) / ε + 1 / 4) * D := by
  let z := fun s : ℝ => Real.exp (-(ν * (t - s) / ε))
  let dz := fun s => z s * (ν / ε)
  let A := K * D / w
  let E := ε * D / (4 * w)
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hz (s : ℝ) : 0 < z s := Real.exp_pos _
  have hzc : Continuous z := by unfold z; fun_prop
  have hdc : Continuous dz := hzc.mul continuous_const
  have hd (s : ℝ) : HasDerivAt z (dz s) s := by
    have hh := ((((hasDerivAt_id' s).const_sub t).const_mul ν).div_const ε).neg.exp
    change HasDerivAt z (z s * -(ν * -1 / ε)) s at hh
    rw [show dz s = z s * -(ν * -1 / ε) by unfold dz; ring]
    exact hh
  have hi : IntervalIntegrable dz volume a t := hdc.intervalIntegrable _ _
  have he : (∫ s in a..t, dz s) = z t - z a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) hi
  rw [show z t = 1 by simp [z], intervalIntegral.integral_of_le hat] at he
  have hci : Integrable (fun _ : ℝ => A) (volume.restrict (Set.Ioc a t)) :=
    (continuous_const.intervalIntegrable a t).1
  have hdi : Integrable dz (volume.restrict (Set.Ioc a t)) := hi.1
  have hdom : ∀ᵐ s ∂volume.restrict (Set.Ioc a t),
      ‖z s * H s‖ ≤ A + dz s * E := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with s hs hst
    have hz1 : z s ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (mul_nonneg hν (sub_nonneg.mpr hst.2)) hε.le))
    have hH : |H s| ≤ (K + ν / 4) * D / w := by
      rw [le_div_iff₀ hw, mul_comm]
      exact hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hz s)]
    calc
      _ ≤ z s * ((K + ν / 4) * D / w) :=
        mul_le_mul_of_nonneg_left hH (hz s).le
      _ = z s * A + dz s * E := by
        unfold A dz E
        field_simp
        <;> ring
      _ ≤ _ := add_le_add_left (mul_le_of_le_one_left hA hz1) _
  have hbound : Integrable (fun s => A + dz s * E)
      (volume.restrict (Set.Ioc a t)) := hci.add (hdi.mul_const E)
  have hzi : Integrable (fun s => z s * H s)
      (volume.restrict (Set.Ioc a t)) :=
    hbound.mono' (hzc.measurable.mul hm).aestronglyMeasurable hdom
  refine ⟨hzi, ?_⟩
  have hle := norm_integral_le_of_norm_le hbound hdom
  have hconst : (∫ _s in Set.Ioc a t, A) = (t - a) * A := by
    rw [← intervalIntegral.integral_of_le hat, intervalIntegral.integral_const,
      smul_eq_mul]
  rw [Real.norm_eq_abs, integral_add hci (hdi.mul_const E),
    hconst, integral_mul_const, he] at hle
  change w * |ε⁻¹ * ∫ s in Set.Ioc a t, z s * H s| ≤ _
  rw [abs_mul, abs_of_pos (inv_pos.mpr hε), ← mul_assoc]
  calc
    _ ≤ w * ε⁻¹ * ((t - a) * A + (1 - z a) * E) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ ≤ w * ε⁻¹ * ((t - a) * A + E) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact add_le_add_right
        (mul_le_of_le_one_left hE (sub_le_self _ (hz a).le)) _
    _ = _ := by
      unfold A E
      field_simp
      <;> ring

private lemma ne_translate_pair (a : ℝ × Vel) :
    MeasurePreserving (fun p : ℝ × Vel => p + a) volume volume := by
  have hx : MeasurePreserving (fun x : ℝ => x + a.1) volume volume := by
    apply measurePreserving_add_right
  have hv : MeasurePreserving (fun v : Vel => v + a.2) volume volume := by
    apply measurePreserving_add_right
  change MeasurePreserving
    (Prod.map (fun x : ℝ => x + a.1) (fun v : Vel => v + a.2))
    ((volume : Measure ℝ).prod (volume : Measure Vel))
    ((volume : Measure ℝ).prod (volume : Measure Vel))
  first
  | exact hx.prod hv
  | exact hx.prodMap hv
  | refine ⟨hx.measurable.prodMap hv.measurable, ?_⟩
    rw [← Measure.map_prod_map hx.measurable hv.measurable, hx.map_eq, hv.map_eq]

private lemma ne_boost_signed {ε T u : ℝ} {F : ℝ → ℝ → Vel → ℝ}
    (hs : IsSignedIntegralSolOn ε 0 T F) :
    IsSignedIntegralSolOn ε 0 T (galileanBoost u F) := by
  intro t ht
  have hmp := ne_translate_pair (u * t, u • e1)
  filter_upwards [hmp.quasiMeasurePreserving.ae (hs t ht)] with p hp
  let x := p.1 + u * t
  let v := p.2 + u • e1
  have hv : v 0 = p.2 0 + u := by
    simp [v, e1]
  have hx (s : ℝ) : p.1 - (t - s) * p.2 0 + u * s = x - (t - s) * v 0 := by
    rw [hv]
    unfold x
    ring
  have hf (s : ℝ) :
      galileanBoost u F s (p.1 - (t - s) * p.2 0) =
        velShift u (F s (x - (t - s) * v 0)) := by
    funext z
    unfold galileanBoost velShift
    rw [hx s]
  simp only [hf, boltzmannQ_velShift]
  exact hp

private lemma ne_boost_G {U V : EulerState} {u q B t : ℝ}
    (hu : U.bulkVel = u) (hv : V.bulkVel = 0)
    (hμ : ∀ v, localMaxwellian V v = localMaxwellian U (v + u • e1))
    {F : ℝ → ℝ → Vel → ℝ} :
    ne_GBall U q B F t ↔ ne_GBall V q B (galileanBoost u F) t := by
  let a : ℝ × Vel := (u * t, u • e1)
  let P := fun p : ℝ × Vel =>
    weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ B
  have he : ne_GBall V q B (galileanBoost u F) t ↔
      ∀ᵐ p : ℝ × Vel, P (p + a) := by
    unfold ne_GBall P galileanBoost a
    simp only [Prod.fst_add, Prod.snd_add, hu, hv, hμ, weightQ_velShift_eq,
      weightQ, weightQ0, zero_smul, sub_zero, add_sub_cancel_right]
  rw [he]
  constructor
  · intro h
    have hmp := ne_translate_pair a
    exact hmp.quasiMeasurePreserving.ae h
  · intro h
    have hmp := ne_translate_pair (-a)
    change ∀ᵐ p : ℝ × Vel, P p
    filter_upwards [hmp.quasiMeasurePreserving.ae h] with p hp
    simpa only [neg_add_cancel_right] using hp

private lemma ne_boost_H {U V : EulerState} (hU : U.IsPhysical)
    {b u r t : ℝ} (hb : 0 < b)
    (hμ : ∀ v, localMaxwellian V v = localMaxwellian U (v + u • e1))
    {F : ℝ → ℝ → Vel → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hH : ne_HBall (localMaxwellian U) b r F t) :
    ne_HBall (localMaxwellian V) 0 r (galileanBoost u F) t := by
  have hmx : MeasurePreserving (fun x : ℝ => x + u * t) volume volume := by
    apply measurePreserving_add_right
  have hmv : MeasurePreserving (fun v : Vel => v + u • e1) volume volume := by
    apply measurePreserving_add_right
  filter_upwards [hmx.quasiMeasurePreserving.ae hH] with x hx
  let g := fun v => F t (x + u * t) v - localMaxwellian U v
  let k := fun v => Real.exp (2 * b * ‖v‖ ^ 2) * (g v) ^ 2 / localMaxwellian U v
  let j := fun v => (g (v + u • e1)) ^ 2 / localMaxwellian U (v + u • e1)
  have hg : Measurable g :=
    (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
      (ne_maxwellian_measurable U)
  have hj : Measurable j :=
    ((hg.comp hmv.measurable).pow_const 2).div
      ((ne_maxwellian_measurable U).comp hmv.measurable)
  have hki : Integrable k := hx.1
  have hkm : Measurable k := by
    have hμm := ne_maxwellian_measurable U
    unfold k
    fun_prop
  have hki' : Integrable (fun v => k (v + u • e1)) := by
    have hi : Integrable k (volume.map (fun v : Vel => v + u • e1)) := by
      rw [hmv.map_eq]
      exact hki
    exact (integrable_map_measure hkm.aestronglyMeasurable
      hmv.measurable.aemeasurable).mp hi
  have hle (v : Vel) : j v ≤ k (v + u • e1) := by
    apply div_le_div_of_nonneg_right _ (localMaxwellian_pos hU _).le
    exact le_mul_of_one_le_left (sq_nonneg _)
      (Real.one_le_exp_iff.mpr (by positivity))
  have hji : Integrable j := by
    apply hki'.mono' hj.aestronglyMeasurable
    filter_upwards with v
    have hn : 0 ≤ j v := div_nonneg (sq_nonneg _) (localMaxwellian_pos hU _).le
    rw [Real.norm_of_nonneg hn]
    exact hle v
  have hint := integral_mono hji hki' hle
  rw [integral_add_right_eq_self] at hint
  have hbound : Real.sqrt (∫ v, j v) ≤ r :=
    (Real.sqrt_le_sqrt hint).trans hx.2
  simpa only [normHbeta, galileanBoost, hμ, mul_zero, zero_mul, Real.exp_zero,
    one_mul, j, g] using And.intro hji hbound

private lemma ne_ae_swap_sections {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {m : Measure X} {n : Measure Y} [SigmaFinite m] [SigmaFinite n]
    {P : X × Y → Prop} (hm : MeasurableSet {p | P p})
    (h : ∀ᵐ y ∂n, ∀ᵐ x ∂m, P (x, y)) :
    ∀ᵐ p ∂m.prod n, P p := by
  have hs : MeasurePreserving (Prod.swap : X × Y → Y × X)
      (m.prod n) (n.prod m) := by
    apply measurePreserving_swap
  have hh : ∀ᵐ p ∂n.prod m, P p.swap := by
    apply (ae_prod_iff_ae_ae
      (p := fun p : Y × X => P p.swap) (measurable_swap hm)).2
    exact h
  exact hs.quasiMeasurePreserving.ae hh

private lemma ne_transport_ae {P : ℝ × Vel → Prop}
    (hm : MeasurableSet {p | P p}) (hp : ∀ᵐ p, P p) (d : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - d * p.2 0, p.2) := by
  have hs : MeasurePreserving (Prod.swap : Vel × ℝ → ℝ × Vel)
      volume volume := by
    apply measurePreserving_swap
  have hv : ∀ᵐ v : Vel, ∀ᵐ x : ℝ, P (x, v) :=
    ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae hp)
  have hmap : Measurable
      (fun p : ℝ × Vel => (p.1 - d * p.2 0, p.2)) := by
    fun_prop
  apply ne_ae_swap_sections
    (P := fun p : ℝ × Vel => P (p.1 - d * p.2 0, p.2)) (hmap hm)
  filter_upwards [hv] with v h
  have htr : MeasurePreserving (fun x : ℝ => x + -(d * v 0))
      volume volume := by
    apply measurePreserving_add_right
  simpa only [sub_eq_add_neg] using htr.quasiMeasurePreserving.ae h

private lemma ne_post_congr {g f : Vel → ℝ}
    (hg : Measurable g) (hf : Measurable f) (he : g =ᵐ[volume] f) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂sphereSurfaceMeasure 3,
      g (elasticPostVel v w σ) = f (elasticPostVel v w σ) ∧
      g (elasticPostVelStar v w σ) = f (elasticPostVelStar v w σ) := by
  let P := fun p : (Vel × Vel) × Vel =>
    g (elasticPostVel p.1.1 p.1.2 p.2) = f (elasticPostVel p.1.1 p.1.2 p.2) ∧
    g (elasticPostVelStar p.1.1 p.1.2 p.2) =
      f (elasticPostVelStar p.1.1 p.1.2 p.2)
  have hm1 : Measurable (fun p : (Vel × Vel) × Vel =>
      elasticPostVel p.1.1 p.1.2 p.2) := by
    unfold elasticPostVel
    fun_prop
  have hm2 : Measurable (fun p : (Vel × Vel) × Vel =>
      elasticPostVelStar p.1.1 p.1.2 p.2) := by
    unfold elasticPostVelStar
    fun_prop
  have hm : MeasurableSet {p | P p} :=
    (measurableSet_eq_fun (hg.comp hm1) (hf.comp hm1)).inter
      (measurableSet_eq_fun (hg.comp hm2) (hf.comp hm2))
  have he2 : ∀ᵐ p : Vel × Vel, g p.1 = f p.1 ∧ g p.2 = f p.2 := by
    have hset : MeasurableSet {p : Vel × Vel |
        g p.1 = f p.1 ∧ g p.2 = f p.2} :=
      (measurableSet_eq_fun (hg.comp measurable_fst) (hf.comp measurable_fst)).inter
        (measurableSet_eq_fun (hg.comp measurable_snd) (hf.comp measurable_snd))
    apply (ae_prod_iff_ae_ae hset).2
    filter_upwards [he] with v hv
    filter_upwards [he] with w hw
    exact ⟨hv, hw⟩
  have hprod : ∀ᵐ p ∂((volume : Measure Vel).prod
      (volume : Measure Vel)).prod (sphereSurfaceMeasure 3), P p := by
    apply ne_ae_swap_sections hm
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure] with σ hσ
    exact (measurePreserving_elasticCollisionEquiv σ hσ).quasiMeasurePreserving.ae he2
  exact ae_ae_of_ae_prod (ae_ae_of_ae_prod hprod)

private lemma ne_Q_congr {g f : Vel → ℝ}
    (hg : Measurable g) (hf : Measurable f) (he : g =ᵐ[volume] f) :
    ∀ᵐ v, boltzmannQ g g v = boltzmannQ f f v := by
  filter_upwards [ne_post_congr hg hf he, he] with v hv hv'
  unfold boltzmannQ
  congr 1
  apply integral_congr_ae
  filter_upwards [hv, he] with w hw hw'
  apply integral_congr_ae
  filter_upwards [hw] with σ hσ
  rw [hσ.1, hσ.2, hv', hw']

private lemma ne_linearK_congr {μ g f : Vel → ℝ}
    (hg : Measurable g) (hf : Measurable f) (he : g =ᵐ[volume] f) :
    ∀ᵐ v, linearK μ g v = linearK μ f v := by
  have hsec := ne_post_congr hg hf he
  filter_upwards [hsec] with v hv
  have hgain : boltzmannQPlus μ g v = boltzmannQPlus μ f v := by
    unfold boltzmannQPlus
    congr 1
    apply integral_congr_ae
    filter_upwards [hv] with w hw
    apply integral_congr_ae
    filter_upwards [hw] with σ hσ
    have h1 : g (elasticPostVel v w σ) = f (elasticPostVel v w σ) := hσ.1
    have h2 : g (elasticPostVelStar v w σ) =
        f (elasticPostVelStar v w σ) := hσ.2
    rw [h1, h2]
  have hfreq : collFreq g v = collFreq f v := by
    unfold collFreq
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with w hw
    rw [hw]
  unfold linearK
  rw [hgain, hfreq]

private lemma ne_velocity_source {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let μ := localMaxwellian U
    ∃ C > 0, ∀ {r B : ℝ}, 0 ≤ r → 0 ≤ B →
      ∀ g : Vel → ℝ, Measurable g → normH μ g ≤ r →
      (∀ᵐ v, weightQ0 q v * |g v| ≤ B) →
      ∀ᵐ v, weightQ0 q v * |linearK μ g v + boltzmannQ g g v| ≤
        collFreq μ v * (C * r + B / 4 + C * B ^ 2) := by
  let μ := localMaxwellian U
  obtain ⟨_, _, K', hK', _, _, hsplit, _⟩ :=
    lem_carleman_K hU h0 hq1 hq2 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Q, hQ, _, _, hquad, _, _⟩ := lem_Q_bounds hU h0 hq1 hq2
  let K := 4 * K' + 1
  have hK : 1 ≤ K := by unfold K; linarith
  have hKp : 0 < K := one_pos.trans_le hK
  have hsmall : K' * K ^ (-(2 : ℤ)) ≤ 1 / 4 := by
    rw [zpow_neg, show K ^ (2 : ℤ) = K ^ (2 : ℕ) by norm_num,
      ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    have he : K = 4 * K' + 1 := rfl
    nlinarith [sq_nonneg (K - 1)]
  obtain ⟨A, hA, hlinear⟩ := hsplit K hK
  refine ⟨A + Q, add_pos hA hQ, ?_⟩
  intro r B hr hB g hg hH hgB
  let f := fun v => if weightQ0 q v * |g v| ≤ B then g v else 0
  have hwm : Measurable (weightQ0 q) := by
    unfold weightQ0
    fun_prop
  have hfm : Measurable f :=
    Measurable.ite (measurableSet_le (hwm.mul hg.abs) measurable_const)
      hg measurable_const
  have he : g =ᵐ[volume] f := by
    filter_upwards [hgB] with v hv
    simp only [f, if_pos hv]
  have hfB (v : Vel) : weightQ0 q v * |f v| ≤ B := by
    unfold f
    split_ifs with hv
    · exact hv
    · simpa using hB
  have hHf : normH μ f ≤ r := by
    have he' : normH μ f = normH μ g := by
      unfold normH normHsq
      congr 1
      apply integral_congr_ae
      filter_upwards [he] with v hv
      rw [hv]
    rw [he']
    exact hH
  have hQb := hquad g g B B hB hB hg hg hgB hgB
  have hKe := ne_linearK_congr (μ := μ) hg hfm he
  filter_upwards [hQb, hKe] with v hv hkv
  have hν : 0 < collFreq μ v := ne_freq_pos_rest hU h0 v
  have hlin := hlinear f B hB hfm hfB v
  rw [mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hν] at hlin
  have hw : 0 < weightQ0 q v := Real.exp_pos _
  calc
    _ ≤ weightQ0 q v * (|linearK μ g v| + |boltzmannQ g g v|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw.le
    _ = weightQ0 q v * |linearK μ f v| +
        weightQ0 q v * |boltzmannQ g g v| := by rw [hkv, mul_add]
    _ ≤ (A * normH μ f + K' * K ^ (-(2 : ℤ)) * B) * collFreq μ v +
        Q * collFreq μ v * B * B := add_le_add hlin hv.2.2
    _ = collFreq μ v *
        (A * normH μ f + K' * K ^ (-(2 : ℤ)) * B + Q * B ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hν.le
      have h1 := mul_le_mul_of_nonneg_left hHf hA.le
      have h2 := mul_le_mul_of_nonneg_right hsmall hB
      nlinarith only [h1, h2, mul_nonneg hQ.le hr,
        mul_nonneg hA.le (sq_nonneg B)]

private lemma ne_sphere_integral {X : Type*} [MeasurableSpace X]
    {f : X → Vel → ℝ} (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ σ, f x σ ∂sphereSurfaceMeasure 3) := by
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private lemma ne_source_measurable {X : Type*} [MeasurableSpace X]
    {μ : Vel → ℝ} (hm : Measurable μ)
    {f : X × Vel → ℝ} (hf : Measurable f)
    {v : X → Vel} (hv : Measurable v) :
    Measurable (fun x =>
      linearK μ (fun w => f (x, w)) (v x) +
        boltzmannQ (fun w => f (x, w)) (fun w => f (x, w)) (v x)) := by
  have hgain : Measurable (fun x =>
      boltzmannQPlus μ (fun w => f (x, w)) (v x)) := by
    unfold boltzmannQPlus
    apply measurable_const.mul
    apply ne_param_integral
    unfold Function.uncurry
    apply ne_sphere_integral
    unfold Function.uncurry elasticPostVel elasticPostVelStar
    fun_prop
  have hfreq : Measurable (fun x =>
      collFreq (fun w => f (x, w)) (v x)) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    unfold Function.uncurry
    fun_prop
  have hquad : Measurable (fun x =>
      boltzmannQ (fun w => f (x, w)) (fun w => f (x, w)) (v x)) := by
    unfold boltzmannQ
    apply measurable_const.mul
    apply ne_param_integral
    unfold Function.uncurry
    apply ne_sphere_integral
    unfold Function.uncurry elasticPostVel elasticPostVelStar
    fun_prop
  exact ((measurable_const.mul hgain).sub
    (hfreq.mul (hm.comp hv))).add hquad

set_option maxHeartbeats 4000000 in
private lemma ne_source_on_lines {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ C > 0, ∀ {T r B : ℝ}, 0 < T → 0 ≤ r → 0 ≤ B →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        ne_GBall U q r F 0 →
        (∀ s ∈ Set.Icc 0 T, ne_HBall (localMaxwellian U) 0 r F s) →
        (∀ s ∈ Set.Icc 0 T, ne_GBall U q B F s) →
        let μ := localMaxwellian U
        let g := fun s x v => F s x v - μ v
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ0 q p.2 * |g 0 (p.1 - (t - 0) * p.2 0) p.2| ≤ r ∧
          (∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
            let f := g s (p.1 - (t - s) * p.2 0)
            weightQ0 q p.2 *
              |linearK μ f p.2 + boltzmannQ f f p.2| ≤
                collFreq μ p.2 * (C * r + B / 4 + C * B ^ 2)) := by
  obtain ⟨C, hC, hvel⟩ := ne_velocity_source hU h0 hq1 hq2
  refine ⟨C, hC, ?_⟩
  intro T r B hT hr hB F hm hinit hH hG μ g
  let D := C * r + B / 4 + C * B ^ 2
  have hμ : Measurable μ := ne_maxwellian_measurable U
  have hν : Measurable (collFreq μ) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    exact (measurable_fst.sub measurable_snd).norm.mul (hμ.comp measurable_snd)
  have hw : Measurable (weightQ0 q) := by
    unfold weightQ0
    fun_prop
  have hgm : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) :=
    hm.sub (hμ.comp measurable_snd.snd)
  let P := fun p : ℝ × ℝ × Vel =>
    weightQ0 q p.2.2 *
      |linearK μ (g p.1 p.2.1) p.2.2 +
        boltzmannQ (g p.1 p.2.1) (g p.1 p.2.1) p.2.2| ≤
          collFreq μ p.2.2 * D
  have hfm : Measurable (fun z : (ℝ × ℝ × Vel) × Vel =>
      g z.1.1 z.1.2.1 z.2) :=
    hgm.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))
  have hsource : Measurable (fun p : ℝ × ℝ × Vel =>
      linearK μ (g p.1 p.2.1) p.2.2 +
        boltzmannQ (g p.1 p.2.1) (g p.1 p.2.1) p.2.2) :=
    ne_source_measurable hμ hfm measurable_snd.snd
  have hPm : MeasurableSet {p | P p} :=
    measurableSet_le ((hw.comp measurable_snd.snd).mul hsource.abs)
      ((hν.comp measurable_snd.snd).mul measurable_const)
  have hPs (s : ℝ) : MeasurableSet {p : ℝ × Vel | P (s, p)} :=
    (measurable_const.prodMk measurable_id) hPm
  have hs (s : ℝ) (hst : s ∈ Set.Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, P (s, p) := by
    apply (ae_prod_iff_ae_ae (hPs s)).2
    filter_upwards [hH s hst, ae_ae_of_ae_prod (hG s hst)] with x hx hx'
    have hgs : Measurable (g s x) :=
      hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hh : normH μ (g s x) ≤ r := by
      simpa only [normH, normHsq, normHbeta, μ, g, mul_zero, zero_mul,
        Real.exp_zero, one_mul] using hx.2
    have hgb : ∀ᵐ v, weightQ0 q v * |g s x v| ≤ B := by
      simpa only [weightQ, weightQ0, h0, zero_smul, sub_zero, μ, g] using hx'
    have hv := hvel hr hB (g s x) hgs hh hgb
    simpa only [P, D, μ] using hv
  have h0m : Measurable (fun p : ℝ × Vel => g 0 p.1 p.2) :=
    hgm.comp (measurable_const.prodMk measurable_id)
  have h0set : MeasurableSet {p : ℝ × Vel |
      weightQ0 q p.2 * |g 0 p.1 p.2| ≤ r} :=
    measurableSet_le ((hw.comp measurable_snd).mul h0m.abs) measurable_const
  have h0b : ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g 0 p.1 p.2| ≤ r := by
    simpa only [ne_GBall, weightQ, weightQ0, h0, zero_smul, sub_zero,
      μ, g] using hinit
  intro t ht
  have hstart := ne_transport_ae h0set h0b (t - 0)
  let J := volume.restrict (Set.Ioc 0 t)
  let L := fun z : (ℝ × Vel) × ℝ =>
    (z.2, z.1.1 - (t - z.2) * z.1.2 0, z.1.2)
  have hLm : Measurable L := by
    unfold L
    fun_prop
  have hprod : ∀ᵐ z ∂(volume : Measure (ℝ × Vel)).prod J, P (L z) := by
    apply ne_ae_swap_sections (P := fun z => P (L z)) (hLm hPm)
    have hj : ∀ᵐ s ∂J, s ∈ Set.Ioc 0 t :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hj] with s hst
    have hsT : s ∈ Set.Icc 0 T := ⟨hst.1.le, hst.2.trans ht.2⟩
    exact ne_transport_ae (hPs s) (hs s hsT) (t - s)
  exact hstart.and (ae_ae_of_ae_prod hprod)

private lemma ne_rest_improvement {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ M ≥ 1, ∃ d > 0, ∀ {ε T r : ℝ}, 0 < ε → 0 < T → 0 ≤ r → r ≤ d →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 T F →
        ne_GBall U q r F 0 →
        (∀ s ∈ Set.Icc 0 T, ne_HBall (localMaxwellian U) 0 r F s) →
        (∀ s ∈ Set.Icc 0 T, ne_GBall U q (2 * (M * r)) F s) →
        ∀ s ∈ Set.Icc 0 T, ne_GBall U q (M * r) F s := by
  obtain ⟨C, hC, hsource⟩ := ne_source_on_lines hU h0 hq1 hq2
  let M := 4 * C + 1
  have hM : 1 ≤ M := by unfold M; linarith
  have hMp : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨M, hM, 1 / (16 * C * M), by positivity, ?_⟩
  intro ε T r hε hT hr hr' F hm hs hinit hH hG
  let μ := localMaxwellian U
  let g := fun s x v => F s x v - μ v
  let B := 2 * (M * r)
  have hB : 0 ≤ B := by unfold B; positivity
  have hsmall : C * r + B / 4 + C * B ^ 2 ≤ M * r := by
    have h1 := (le_div_iff₀ (show 0 < 16 * C * M by positivity)).mp hr'
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hMp.le hr)
    have he : M * r = (4 * C + 1) * r := rfl
    unfold B
    nlinarith only [h2, he, hr]
  have hgm : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) :=
    hm.sub ((ne_maxwellian_measurable U).comp measurable_snd.snd)
  have hgb (s : ℝ) (hst : s ∈ Set.Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g s p.1 p.2| ≤ B := by
    simpa only [ne_GBall, weightQ, weightQ0, h0, zero_smul, sub_zero,
      g, μ, B] using hG s hst
  have heq : (fun s x v => μ v + g s x v) = F := by
    funext s x v
    unfold g
    ring
  have hsg : IsSignedIntegralSolOn ε 0 T (fun s x v => μ v + g s x v) := by
    rw [heq]
    exact hs
  have hexp := (lem_mild_equiv hU h0 hq1 hq2 hε hT hgm
    ⟨B, hB, hgb⟩).mp hsg
  have hsrc := hsource hT hr hB hm hinit hH hG
  intro t ht
  have hresult : ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g t p.1 p.2| ≤ M * r := by
    filter_upwards [hexp t ht, hsrc t ht] with p hp hsp
    let H := fun s =>
      linearK μ (g s (p.1 - (t - s) * p.2 0)) p.2 +
      boltzmannQ (g s (p.1 - (t - s) * p.2 0))
        (g s (p.1 - (t - s) * p.2 0)) p.2
    have hν : 0 ≤ collFreq μ p.2 :=
      mul_nonneg Real.pi_pos.le (integral_nonneg fun v =>
        mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU v).le)
    have hline : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
        weightQ0 q p.2 * |H s| ≤ collFreq μ p.2 * (M * r) := by
      filter_upwards [hsp.2] with s h
      exact h.trans (mul_le_mul_of_nonneg_left hsmall hν)
    rw [hp]
    exact ne_damped_scalar hε (Real.exp_pos _) ht.1
      (hsp.1.trans (le_mul_of_one_le_left hr hM)) hline
  simpa only [ne_GBall, weightQ, weightQ0, h0, zero_smul, sub_zero,
    g, μ] using hresult

private lemma ne_duhamel_improvement {U : EulerState} (hU : U.IsPhysical)
    {q b : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    (hb : 0 < b) :
    ∃ M ≥ 1, ∃ d > 0, ∀ {ε T r : ℝ}, 0 < ε → 0 < T → 0 ≤ r → r ≤ d →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 T F →
        ne_GBall U q r F 0 →
        (∀ s ∈ Set.Icc 0 T, ne_HBall (localMaxwellian U) b r F s) →
        (∀ s ∈ Set.Icc 0 T, ne_GBall U q (2 * (M * r)) F s) →
        ∀ s ∈ Set.Icc 0 T, ne_GBall U q (M * r) F s := by
  let u := U.bulkVel
  let V : EulerState := ⟨U.ρ, 0, 3 * U.ρ * U.temp / 2⟩
  have hρ := hU.1
  have hθ := EulerState.temp_pos hU
  have hV : V.IsPhysical := by
    refine ⟨hρ, ?_⟩
    change (0 : ℝ) ^ 2 < 2 * U.ρ * (3 * U.ρ * U.temp / 2)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have hV0 : V.bulkVel = 0 := by
    simp [EulerState.bulkVel, V]
  have hVT : V.temp = U.temp := by
    change (2 * U.ρ * (3 * U.ρ * U.temp / 2) - 0 ^ 2) /
      (3 * U.ρ ^ 2) = U.temp
    field_simp
    <;> ring
  have hμ (v : Vel) : localMaxwellian V v = localMaxwellian U (v + u • e1) := by
    unfold localMaxwellian
    rw [hV0, hVT, zero_smul, sub_zero]
    change U.ρ / _ * _ = _
    simp only [u, add_sub_cancel_right]
  have hvq1 : 1 / (4 * V.temp) < q := by rw [hVT]; exact hq1
  have hvq2 : q < 1 / (2 * V.temp) := by rw [hVT]; exact hq2
  obtain ⟨M, hM, d, hd, himp⟩ := ne_rest_improvement hV hV0 hvq1 hvq2
  refine ⟨M, hM, d, hd, ?_⟩
  intro ε T r hε hT hr hr' F hm hs hinit hH hG
  have hbm : Measurable
      (fun p : ℝ × ℝ × Vel => galileanBoost u F p.1 p.2.1 p.2.2) := by
    exact hm.comp (measurable_fst.prodMk
      ((measurable_snd.fst.add (measurable_const.mul measurable_fst)).prodMk
        (measurable_snd.snd.add measurable_const)))
  have hbs : IsSignedIntegralSolOn ε 0 T (galileanBoost u F) :=
    ne_boost_signed hs
  have hbi : ne_GBall V q r (galileanBoost u F) 0 :=
    (ne_boost_G (U := U) (u := u) rfl hV0 hμ).mp hinit
  have hbH (s : ℝ) (hst : s ∈ Set.Icc 0 T) :
      ne_HBall (localMaxwellian V) 0 r (galileanBoost u F) s :=
    ne_boost_H hU hb hμ hm (hH s hst)
  have hbG (s : ℝ) (hst : s ∈ Set.Icc 0 T) :
      ne_GBall V q (2 * (M * r)) (galileanBoost u F) s :=
    (ne_boost_G (U := U) (u := u) rfl hV0 hμ).mp (hG s hst)
  intro s hst
  exact (ne_boost_G (U := U) (u := u) rfl hV0 hμ).mpr
    (himp hε hT hr hr' hbm hbs hbi hbH hbG s hst)

private noncomputable def ne_S (μ f : Vel → ℝ) (v : Vel) : ℝ :=
  linearK μ f v + boltzmannQ f f v

private lemma ne_S_zero (μ : Vel → ℝ) (v : Vel) :
    ne_S μ (fun _ => 0) v = 0 := by
  simp [ne_S, linearK, boltzmannQPlus, boltzmannQ, collFreq]

private lemma ne_S_measurable {μ : Vel → ℝ} (hm : Measurable μ)
    {f : ne_Field} (hf : ne_Joint f) :
    ne_Joint (fun t x v => ne_S μ (f t x) v) := by
  have hfm : Measurable (fun z : (ℝ × ℝ × Vel) × Vel =>
      f z.1.1 z.1.2.1 z.2) :=
    hf.comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.fst.prodMk measurable_snd))
  exact ne_source_measurable hm hfm measurable_snd.snd

private lemma ne_radial_integrable {q : ℝ} (hq : 0 < q) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := by
  let a := q / 2
  let L := ‖v‖ + 1 + a⁻¹
  have ha : 0 < a := by unfold a; positivity
  have hbound (w : Vel) : ‖v - w‖ ≤ L * Real.exp (a * ‖w‖ ^ 2) := by
    have h1 : 1 ≤ Real.exp (a * ‖w‖ ^ 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have h2 : ‖w‖ ^ 2 ≤ a⁻¹ * Real.exp (a * ‖w‖ ^ 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ ha]
      nlinarith [Real.add_one_le_exp (a * ‖w‖ ^ 2)]
    have h3 := mul_le_mul_of_nonneg_left h1 (norm_nonneg v)
    unfold L
    nlinarith [norm_sub_le v w, sq_nonneg (‖w‖ - 1)]
  apply ((ne_gauss_integrable ha).const_mul L).mono' (by fun_prop)
  filter_upwards with w
  change ‖‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))‖ ≤
    L * Real.exp (-(a * ‖w‖ ^ 2))
  rw [Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ L * Real.exp (a * ‖w‖ ^ 2) * Real.exp (-(q * ‖w‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right (hbound w) (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      unfold a
      ring

private lemma ne_double_sub {F G H : Vel → Vel → ℝ} {A : Vel → ℝ}
    (hf : Measurable (Function.uncurry F))
    (hg : Measurable (Function.uncurry G))
    (hi : Integrable A)
    (hfb : ∀ w σ, ‖σ‖ = 1 → |F w σ| ≤ A w)
    (hgb : ∀ w σ, ‖σ‖ = 1 → |G w σ| ≤ A w)
    (he : ∀ w σ, F w σ - G w σ = H w σ) :
    (1 / 4 : ℝ) * (∫ w, ∫ σ, F w σ ∂sphereSurfaceMeasure 3) -
      (1 / 4 : ℝ) * (∫ w, ∫ σ, G w σ ∂sphereSurfaceMeasure 3) =
    (1 / 4 : ℝ) * (∫ w, ∫ σ, H w σ ∂sphereSurfaceMeasure 3) := by
  have hint (J : Vel → Vel → ℝ) (hm : Measurable (Function.uncurry J))
      (hb : ∀ w σ, ‖σ‖ = 1 → |J w σ| ≤ A w) :
      (∀ w, Integrable (J w) (sphereSurfaceMeasure 3)) ∧
      Integrable (fun w => ∫ σ, J w σ ∂sphereSurfaceMeasure 3) := by
    have hc (w : Vel) :
        Integrable (fun _ : Vel => A w) (sphereSurfaceMeasure 3) :=
      integrable_const _
    have hd (w : Vel) :
        ∀ᵐ σ ∂sphereSurfaceMeasure 3, ‖J w σ‖ ≤ A w := by
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure] with σ hσ
      rw [Real.norm_eq_abs]
      exact hb w σ hσ
    constructor
    · intro w
      have hj : Measurable (J w) :=
        hm.comp (measurable_const.prodMk measurable_id)
      exact (hc w).mono' hj.aestronglyMeasurable (hd w)
    · have hj := ne_sphere_integral hm
      apply (hi.mul_const (∫ _σ, (1 : ℝ) ∂sphereSurfaceMeasure 3)).mono'
        hj.aestronglyMeasurable
      filter_upwards with w
      change ‖∫ σ, J w σ ∂sphereSurfaceMeasure 3‖ ≤
        A w * (∫ _σ, (1 : ℝ) ∂sphereSurfaceMeasure 3)
      have hh := norm_integral_le_of_norm_le (hc w) (hd w)
      rw [← integral_const_mul]
      simpa only [mul_one] using hh
  obtain ⟨hfi, hfo⟩ := hint F hf hfb
  obtain ⟨hgi, hgo⟩ := hint G hg hgb
  rw [← mul_sub, ← integral_sub hfo hgo]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_sub (hfi w) (hgi w)]
  apply integral_congr_ae
  filter_upwards with σ
  exact he w σ

set_option maxHeartbeats 3000000 in
private lemma ne_S_algebra {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    {f g : Vel → ℝ} (hf : Measurable f) (hg : Measurable g)
    {R : ℝ} (hR : 0 ≤ R)
    (hfb : ∀ v, weightQ0 q v * |f v| ≤ R)
    (hgb : ∀ v, weightQ0 q v * |g v| ≤ R) :
    ∀ v, ne_S (localMaxwellian U) f v - ne_S (localMaxwellian U) g v =
      linearK (localMaxwellian U) (fun z => f z - g z) v +
        boltzmannQ (fun z => f z - g z) (fun z => f z + g z) v := by
  intro v
  let μ := localMaxwellian U
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  let M := R + A
  let E := fun w : Vel => Real.exp (-(q * ‖w‖ ^ 2))
  let Bound := fun k : Vel → ℝ => ∀ w, |k w| ≤ M * E w
  have ht := EulerState.temp_pos hU
  have hρ := hU.1
  have hq : 0 < q := lt_trans (by positivity) hq1
  have hA : 0 < A := by unfold A; positivity
  have hM : 0 < M := add_pos_of_nonneg_of_pos hR hA
  have hE (w : Vel) : 0 < E w := Real.exp_pos _
  have hμm : Measurable μ := ne_maxwellian_measurable U
  have hdecay (k : Vel → ℝ)
      (hk : ∀ w, weightQ0 q w * |k w| ≤ R) : Bound k := by
    intro w
    change |k w| ≤ M * Real.exp (-(q * ‖w‖ ^ 2))
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact (hk w).trans (le_add_of_nonneg_right hA.le)
  have hbf := hdecay f hfb
  have hbg := hdecay g hgb
  have hbμ : Bound μ := by
    intro w
    have he : -(‖w‖ ^ 2) / (2 * U.temp) ≤ -(q * ‖w‖ ^ 2) := by
      rw [neg_div, neg_le_neg_iff]
      calc
        _ ≤ 1 / (2 * U.temp) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hq2.le (sq_nonneg _)
        _ = _ := by ring
    change |localMaxwellian U w| ≤ M * E w
    rw [abs_of_pos (localMaxwellian_pos hU w)]
    unfold localMaxwellian
    rw [h0, zero_smul, sub_zero]
    exact mul_le_mul (le_add_of_nonneg_left hR) (Real.exp_le_exp.mpr he)
      (Real.exp_pos _).le hM.le
  have hi : Integrable (fun w : Vel => ‖v - w‖ * E w) :=
    ne_radial_integrable hq v
  have hpair (k l : Vel → ℝ) (hk : Bound k) (hl : Bound l)
      (x y w : Vel) (hxy : ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2) :
      |k x * l y| ≤ M ^ 2 * E w := by
    rw [abs_mul]
    calc
      _ ≤ M * E x * (M * E y) :=
        mul_le_mul (hk x) (hl y) (abs_nonneg _) (mul_nonneg hM.le (hE x).le)
      _ = M ^ 2 * (E x * E y) := by ring
      _ ≤ M ^ 2 * E w := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        unfold E
        rw [← Real.exp_add, Real.exp_le_exp]
        nlinarith only [mul_le_mul_of_nonneg_left hxy hq.le]
  have hpost (k l : Vel → ℝ) (hk : Bound k) (hl : Bound l)
      (w σ : Vel) (hσ : ‖σ‖ = 1) :
      |k (elasticPostVel v w σ) * l (elasticPostVelStar v w σ)| ≤
        M ^ 2 * E w := by
    apply hpair k l hk hl
    rw [norm_sq_elasticPostVel_add_norm_sq v w hσ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hker (w σ : Vel) (hσ : ‖σ‖ = 1) {z c : ℝ}
      (hz : |z| ≤ c * E w) :
      |(|inner ℝ (v - w) σ| * z)| ≤ c * (‖v - w‖ * E w) := by
    have hh := abs_real_inner_le_norm (v - w) σ
    rw [hσ, mul_one] at hh
    rw [abs_mul, abs_abs, mul_left_comm c]
    exact mul_le_mul hh hz (abs_nonneg _) (norm_nonneg _)
  let G := fun (k : Vel → ℝ) (w σ : Vel) =>
    |inner ℝ (v - w) σ| *
      (μ (elasticPostVel v w σ) * k (elasticPostVelStar v w σ) +
       k (elasticPostVel v w σ) * μ (elasticPostVelStar v w σ))
  let Q := fun (k : Vel → ℝ) (w σ : Vel) =>
    |inner ℝ (v - w) σ| *
      (k (elasticPostVel v w σ) * k (elasticPostVelStar v w σ) +
       k (elasticPostVel v w σ) * k (elasticPostVelStar v w σ) -
       k v * k w - k v * k w)
  have hGm (k : Vel → ℝ) (hk : Measurable k) :
      Measurable (Function.uncurry (G k)) := by
    unfold Function.uncurry G elasticPostVel elasticPostVelStar
    fun_prop
  have hQm (k : Vel → ℝ) (hk : Measurable k) :
      Measurable (Function.uncurry (Q k)) := by
    unfold Function.uncurry Q elasticPostVel elasticPostVelStar
    fun_prop
  have hGb (k : Vel → ℝ) (hk : Bound k) (w σ : Vel) (hσ : ‖σ‖ = 1) :
      |G k w σ| ≤ (2 * M ^ 2) * (‖v - w‖ * E w) := by
    unfold G
    apply hker w σ hσ
    exact (abs_add_le _ _).trans
      ((add_le_add (hpost μ k hbμ hk w σ hσ)
        (hpost k μ hk hbμ w σ hσ)).trans (le_of_eq (by ring)))
  have hfour (a b D : ℝ) (ha : |a| ≤ D) (hb : |b| ≤ D) :
      |a + a - b - b| ≤ 4 * D := by
    rw [abs_le] at ha hb ⊢
    constructor <;> linarith only [ha.1, ha.2, hb.1, hb.2]
  have hQb (k : Vel → ℝ) (hk : Bound k) (w σ : Vel) (hσ : ‖σ‖ = 1) :
      |Q k w σ| ≤ (4 * M ^ 2) * (‖v - w‖ * E w) := by
    unfold Q
    apply hker w σ hσ
    have hp := hpost k k hk hk w σ hσ
    have hl := hpair k k hk hk v w w (le_add_of_nonneg_left (sq_nonneg _))
    exact (hfour _ _ _ hp hl).trans (le_of_eq (by ring))
  have hfreq (k : Vel → ℝ) (hm : Measurable k) (hk : Bound k) :
      Integrable (fun w => ‖v - w‖ * k w) := by
    apply (hi.const_mul M).mono' (by fun_prop)
    filter_upwards with w
    change ‖‖v - w‖ * k w‖ ≤ M * (‖v - w‖ * E w)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _),
      mul_left_comm M]
    exact mul_le_mul_of_nonneg_left (hk w) (norm_nonneg _)
  have hνdiff : collFreq f v - collFreq g v =
      collFreq (fun z => f z - g z) v := by
    unfold collFreq
    rw [← mul_sub, ← integral_sub (hfreq f hf hbf) (hfreq g hg hbg)]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    ring
  have hGdiff : boltzmannQPlus μ f v - boltzmannQPlus μ g v =
      boltzmannQPlus μ (fun z => f z - g z) v := by
    unfold boltzmannQPlus
    refine ne_double_sub (F := G f) (G := G g)
      (H := G (fun z => f z - g z))
      (hGm f hf) (hGm g hg) (hi.const_mul (2 * M ^ 2))
      (hGb f hbf) (hGb g hbg) ?_
    intro w σ
    unfold G
    ring
  have hQdiff : boltzmannQ f f v - boltzmannQ g g v =
      boltzmannQ (fun z => f z - g z) (fun z => f z + g z) v := by
    unfold boltzmannQ
    refine ne_double_sub (F := Q f) (G := Q g)
      (hQm f hf) (hQm g hg) (hi.const_mul (4 * M ^ 2))
      (hQb f hbf) (hQb g hbg) ?_
    intro w σ
    unfold Q
    ring
  change ne_S μ f v - ne_S μ g v =
    linearK μ (fun z => f z - g z) v +
      boltzmannQ (fun z => f z - g z) (fun z => f z + g z) v
  unfold ne_S linearK
  rw [← hGdiff, ← hνdiff, ← hQdiff]
  ring

private lemma ne_clip {q R : ℝ} (hR : 0 ≤ R)
    {f : Vel → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ v, weightQ0 q v * |f v| ≤ R) :
    ∃ g : Vel → ℝ, Measurable g ∧ f =ᵐ[volume] g ∧
      ∀ v, weightQ0 q v * |g v| ≤ R := by
  let g := fun v => if weightQ0 q v * |f v| ≤ R then f v else 0
  have hw : Measurable (weightQ0 q) := by unfold weightQ0; fun_prop
  refine ⟨g, Measurable.ite (measurableSet_le (hw.mul hf.abs) measurable_const)
    hf measurable_const, ?_, ?_⟩
  · filter_upwards [hb] with v hv
    simp only [g, if_pos hv]
  · intro v
    unfold g
    split_ifs with hv
    · exact hv
    · simpa using hR

set_option maxHeartbeats 800000 in
private lemma ne_S_lipschitz {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let μ := localMaxwellian U
    ∃ K > 0, ∃ d > 0, ∀ {R D : ℝ}, 0 ≤ R → R ≤ d → 0 ≤ D →
      ∀ f g : Vel → ℝ, Measurable f → Measurable g →
      (∀ᵐ v, weightQ0 q v * |f v| ≤ R) →
      (∀ᵐ v, weightQ0 q v * |g v| ≤ R) →
      (∀ᵐ v, weightQ0 q v * |f v - g v| ≤ D) →
      ∀ᵐ v, weightQ0 q v * |ne_S μ f v - ne_S μ g v| ≤
        (K + collFreq μ v / 4) * D := by
  let μ := localMaxwellian U
  obtain ⟨K, hK, _, _, _, hlin, _, _⟩ :=
    lem_carleman_K hU h0 hq1 hq2 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨Q, hQ, _, _, hquad, _, _⟩ := lem_Q_bounds hU h0 hq1 hq2
  refine ⟨K, hK, 1 / (8 * Q), by positivity, ?_⟩
  intro R D hR hRd hD f g hf hg hfb hgb hdiff
  obtain ⟨f', hf', hef, hfb'⟩ := ne_clip hR hf hfb
  obtain ⟨g', hg', heg, hgb'⟩ := ne_clip hR hg hgb
  let l := fun v => f' v - g' v
  let m := fun v => f' v + g' v
  have hl : Measurable l := hf'.sub hg'
  have hm : Measurable m := hf'.add hg'
  have hlb : ∀ᵐ v, weightQ0 q v * |l v| ≤ D := by
    filter_upwards [hdiff, hef, heg] with v hv hvf hvg
    simpa only [l, ← hvf, ← hvg] using hv
  have hmb (v : Vel) : weightQ0 q v * |m v| ≤ 2 * R := by
    have hw : 0 ≤ weightQ0 q v := (Real.exp_pos _).le
    calc
      _ ≤ weightQ0 q v * (|f' v| + |g' v|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
      _ ≤ _ := by rw [mul_add]; linarith [hfb' v, hgb' v]
  obtain ⟨l', hl', hel, hlb'⟩ := ne_clip hD hl hlb
  have hqb := hquad l m D (2 * R) hD (by positivity) hl hm hlb
    (Eventually.of_forall hmb)
  have heq := ne_S_algebra hU h0 hq1 hq2 hf' hg' hR hfb' hgb'
  have hsmall : Q * (2 * R) ≤ 1 / 4 := by
    have hh := (le_div_iff₀ (show 0 < 8 * Q by positivity)).mp hRd
    nlinarith
  filter_upwards [ne_linearK_congr (μ := μ) hf hf' hef,
    ne_linearK_congr (μ := μ) hg hg' heg,
    ne_Q_congr hf hf' hef, ne_Q_congr hg hg' heg,
    ne_linearK_congr (μ := μ) hl hl' hel, hqb] with v hvf hvg hqf hqg hvl hvq
  have hν : 0 < collFreq μ v := ne_freq_pos_rest hU h0 v
  have hw : 0 ≤ weightQ0 q v := (Real.exp_pos _).le
  have hbr : 1 ≤ velBracket v := by
    have hh : (1 : ℝ) ^ 2 ≤ 1 + ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hh)
  have hki : (velBracket v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hbr
  have hkl : weightQ0 q v * |linearK μ l v| ≤ K * D := by
    rw [hvl]
    have hlin' : weightQ0 q v * |linearK μ l' v| ≤ K * (velBracket v)⁻¹ * D :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hw).trans
        (hlin l' D hD hl' hlb' v)
    exact hlin'.trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hki) hD)
  have hqq : weightQ0 q v * |boltzmannQ l m v| ≤ collFreq μ v / 4 * D := by
    calc
      _ ≤ Q * collFreq μ v * D * (2 * R) := hvq.2.2
      _ = Q * (2 * R) * (collFreq μ v * D) := by ring
      _ ≤ 1 / 4 * (collFreq μ v * D) :=
        mul_le_mul_of_nonneg_right hsmall (mul_nonneg hν.le hD)
      _ = _ := by ring
  have he : ne_S μ f v - ne_S μ g v =
      linearK μ l v + boltzmannQ l m v := by
    calc
      _ = ne_S μ f' v - ne_S μ g' v := by
        unfold ne_S
        rw [hvf, hvg, hqf, hqg]
      _ = _ := heq v
  rw [he]
  calc
    _ ≤ weightQ0 q v * (|linearK μ l v| + |boltzmannQ l m v|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hw
    _ ≤ _ := by rw [mul_add, add_mul]; exact add_le_add hkl hqq

private lemma ne_transport_time {a t : ℝ}
    {P : ℝ × ℝ × Vel → Prop}
    (hm : MeasurableSet {p | P p})
    (hp : ∀ s ∈ Set.Icc a t, ∀ᵐ p : ℝ × Vel, P (s, p)) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Set.Ioc a t),
      P (s, p.1 - (t - s) * p.2 0, p.2) := by
  let J := volume.restrict (Set.Ioc a t)
  let L := fun z : (ℝ × Vel) × ℝ =>
    (z.2, z.1.1 - (t - z.2) * z.1.2 0, z.1.2)
  have hLm : Measurable L := by unfold L; fun_prop
  have hprod : ∀ᵐ z ∂(volume : Measure (ℝ × Vel)).prod J, P (L z) := by
    apply ne_ae_swap_sections (P := fun z => P (L z)) (hLm hm)
    have hj : ∀ᵐ s ∂J, s ∈ Set.Ioc a t :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hj] with s hs
    have hsm : MeasurableSet {p : ℝ × Vel | P (s, p)} :=
      (measurable_const.prodMk measurable_id) hm
    exact ne_transport_ae hsm (hp s ⟨hs.1.le, hs.2⟩) (t - s)
  exact ae_ae_of_ae_prod hprod

private noncomputable def ne_track (μ : Vel → ℝ) (ε : ℝ)
    (f : ne_Field) (t x : ℝ) (v : Vel) (s : ℝ) : ℝ :=
  Real.exp (-(collFreq μ v * (t - s) / ε)) *
    ne_S μ (f s (x - (t - s) * v 0)) v

private noncomputable def ne_flow (μ : Vel → ℝ) (ε a : ℝ)
    (h : ℝ → Vel → ℝ) (f : ne_Field) (t x : ℝ) (v : Vel) : ℝ :=
  Real.exp (-(collFreq μ v * (t - a) / ε)) * h (x - (t - a) * v 0) v +
    ε⁻¹ * ∫ s in Set.Ioc a t, ne_track μ ε f t x v s

private lemma ne_flow_measurable {μ : Vel → ℝ} (hm : Measurable μ)
    {ε a : ℝ} {h : ℝ → Vel → ℝ} (hh : Measurable (Function.uncurry h))
    {f : ne_Field} (hf : ne_Joint f) :
    ne_Joint (ne_flow μ ε a h f) := by
  have hν : Measurable (collFreq μ) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    exact (measurable_fst.sub measurable_snd).norm.mul (hm.comp measurable_snd)
  have hs := ne_S_measurable hm hf
  unfold ne_Joint at hs ⊢
  let L := fun z : (ℝ × ℝ × Vel) × ℝ =>
    (z.2, z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0, z.1.2.2)
  have hLm : Measurable L := by unfold L; fun_prop
  have htm : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ =>
      ne_track μ ε f z.1.1 z.1.2.1 z.1.2.2 z.2) := by
    unfold ne_track
    exact (by fun_prop : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ =>
      Real.exp (-(collFreq μ z.1.2.2 * (z.1.1 - z.2) / ε)))).mul (hs.comp hLm)
  have hset : MeasurableSet {z : (ℝ × ℝ × Vel) × ℝ |
      z.2 ∈ Set.Ioc a z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hi : Measurable (fun p : ℝ × ℝ × Vel =>
      ∫ s in Set.Ioc a p.1, ne_track μ ε f p.1 p.2.1 p.2.2 s) := by
    simp_rw [← integral_indicator measurableSet_Ioc]
    apply ne_param_integral
    exact htm.indicator hset
  have hx : Measurable (fun p : ℝ × ℝ × Vel =>
      (p.2.1 - (p.1 - a) * p.2.2 0, p.2.2)) := by fun_prop
  unfold ne_flow
  exact ((by fun_prop : Measurable (fun p : ℝ × ℝ × Vel =>
    Real.exp (-(collFreq μ p.2.2 * (p.1 - a) / ε)))).mul
    (hh.comp hx)).add (measurable_const.mul hi)

private def ne_SourceBound (μ : Vel → ℝ) (q K d : ℝ) : Prop :=
  ∀ {R D : ℝ}, 0 ≤ R → R ≤ d → 0 ≤ D →
    ∀ f g : Vel → ℝ, Measurable f → Measurable g →
    (∀ᵐ v, weightQ0 q v * |f v| ≤ R) →
    (∀ᵐ v, weightQ0 q v * |g v| ≤ R) →
    (∀ᵐ v, weightQ0 q v * |f v - g v| ≤ D) →
    ∀ᵐ v, weightQ0 q v * |ne_S μ f v - ne_S μ g v| ≤
      (K + collFreq μ v / 4) * D

set_option maxHeartbeats 8000000 in
private lemma ne_damped_difference {ν : Vel → ℝ}
    (hν : Measurable ν) (hνp : ∀ v, 0 ≤ ν v)
    {q K ε a t D : ℝ}
    (hK : 0 < K) (hε : 0 < ε) (hD : 0 ≤ D) (hat : a ≤ t)
    {A B : ne_Field} (hA : ne_Joint A) (hB : ne_Joint B)
    (hb : ∀ s ∈ Set.Icc a t, ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      weightQ0 q v * |A s x v - B s x v| ≤ (K + ν v / 4) * D) :
    let J := fun (f : ne_Field) (p : ℝ × Vel) (s : ℝ) =>
      Real.exp (-(ν p.2 * (t - s) / ε)) *
        f s (p.1 - (t - s) * p.2 0) p.2
    ∀ᵐ p : ℝ × Vel,
      IntegrableOn (fun s => J A p s - J B p s) (Set.Ioc a t) ∧
      weightQ0 q p.2 * |ε⁻¹ * ∫ s in Set.Ioc a t,
        J A p s - J B p s| ≤
        (K * (t - a) / ε + 1 / 4) * D := by
  intro J
  unfold ne_Joint at hA hB
  have hw : Measurable (weightQ0 q) := by
    unfold weightQ0
    fun_prop
  let P := fun z : ℝ × ℝ × Vel =>
    weightQ0 q z.2.2 * |A z.1 z.2.1 z.2.2 - B z.1 z.2.1 z.2.2| ≤
      (K + ν z.2.2 / 4) * D
  have hPm : MeasurableSet {z | P z} :=
    measurableSet_le ((hw.comp measurable_snd.snd).mul (hA.sub hB).abs)
      ((measurable_const.add ((hν.comp measurable_snd.snd).div
        measurable_const)).mul measurable_const)
  have hPs (s : ℝ) (hs : s ∈ Set.Icc a t) :
      ∀ᵐ p : ℝ × Vel, P (s, p) := by
    have hset : MeasurableSet {p : ℝ × Vel | P (s, p)} :=
      (measurable_const.prodMk measurable_id) hPm
    apply (ae_prod_iff_ae_ae hset).2
    exact hb s hs
  filter_upwards [ne_transport_time (P := P) hPm hPs] with p hp
  let L := fun s : ℝ => (s, p.1 - (t - s) * p.2 0, p.2)
  let H := fun s : ℝ =>
    A s (p.1 - (t - s) * p.2 0) p.2 -
      B s (p.1 - (t - s) * p.2 0) p.2
  have hLm : Measurable L := by unfold L; fun_prop
  have hHm : Measurable H := (hA.sub hB).comp hLm
  have hbound : ∀ᵐ s ∂volume.restrict (Set.Ioc a t),
      weightQ0 q p.2 * |H s| ≤ (K + ν p.2 / 4) * D := hp
  have hh := ne_line_estimate (H := H) hε (hνp p.2)
    (show 0 < weightQ0 q p.2 from Real.exp_pos _) hK.le hD hat hHm hbound
  have he : (fun s => Real.exp (-(ν p.2 * (t - s) / ε)) * H s) =
      (fun s => J A p s - J B p s) := by
    funext s
    unfold H J
    exact mul_sub _ _ _
  rw [he] at hh
  exact hh

set_option maxHeartbeats 8000000 in
private lemma ne_track_difference {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q K d ε a b R D : ℝ}
    (hK : 0 < K) (hε : 0 < ε)
    (hsrc : ne_SourceBound (localMaxwellian U) q K d)
    (hR : 0 ≤ R) (hRd : R ≤ d) (hD : 0 ≤ D)
    {f g : ne_Field} (hf : ne_Joint f) (hg : ne_Joint g)
    (hfb : ne_Box q a b R f) (hgb : ne_Box q a b R g)
    (hdiff : ne_Close q a b D f g)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    let μ := localMaxwellian U
    ∀ᵐ p : ℝ × Vel,
      IntegrableOn (fun s => ne_track μ ε f t p.1 p.2 s -
        ne_track μ ε g t p.1 p.2 s) (Set.Ioc a t) ∧
      weightQ0 q p.2 * |ε⁻¹ * ∫ s in Set.Ioc a t,
        ne_track μ ε f t p.1 p.2 s - ne_track μ ε g t p.1 p.2 s| ≤
        (K * (t - a) / ε + 1 / 4) * D := by
  let μ := localMaxwellian U
  have hμ : Measurable μ := ne_maxwellian_measurable U
  have hν : Measurable (collFreq μ) := by
    unfold collFreq
    apply measurable_const.mul
    apply ne_param_integral
    exact (measurable_fst.sub measurable_snd).norm.mul (hμ.comp measurable_snd)
  have hνp (v : Vel) : 0 ≤ collFreq μ v :=
    (ne_freq_pos_rest hU h0 v).le
  have hsf := ne_S_measurable hμ hf
  have hsg := ne_S_measurable hμ hg
  have hs (s : ℝ) (hs : s ∈ Set.Icc a t) :
      ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
        weightQ0 q v * |ne_S μ (f s x) v - ne_S μ (g s x) v| ≤
          (K + collFreq μ v / 4) * D := by
    have hst : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
    unfold ne_Joint at hf hg
    filter_upwards [ae_ae_of_ae_prod (hfb s hst), ae_ae_of_ae_prod (hgb s hst),
      ae_ae_of_ae_prod (hdiff s hst)] with x hfx hgx hdx
    have hfm : Measurable (f s x) :=
      hf.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hgm : Measurable (g s x) :=
      hg.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hsrc hR hRd hD (f s x) (g s x) hfm hgm hfx hgx hdx
  exact ne_damped_difference (q := q) (a := a) (t := t)
    (A := fun s x v => ne_S μ (f s x) v)
    (B := fun s x v => ne_S μ (g s x) v)
    hν hνp hK hε hD ht.1 hsf hsg hs

private lemma ne_track_bound {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q K d ε a b R : ℝ}
    (hK : 0 < K) (hε : 0 < ε)
    (hsrc : ne_SourceBound (localMaxwellian U) q K d)
    (hR : 0 ≤ R) (hRd : R ≤ d)
    {f : ne_Field} (hf : ne_Joint f) (hfb : ne_Box q a b R f)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    let μ := localMaxwellian U
    ∀ᵐ p : ℝ × Vel,
      IntegrableOn (ne_track μ ε f t p.1 p.2) (Set.Ioc a t) ∧
      weightQ0 q p.2 * |ε⁻¹ * ∫ s in Set.Ioc a t,
        ne_track μ ε f t p.1 p.2 s| ≤ (K * (t - a) / ε + 1 / 4) * R := by
  let g : ne_Field := fun _ _ _ => 0
  have hg : ne_Joint g := measurable_const
  have hgb : ne_Box q a b R g := by
    intro s hs
    filter_upwards with p
    simpa only [g, abs_zero, mul_zero] using hR
  have hd : ne_Close q a b R f g := by
    intro s hs
    simpa only [g, sub_zero] using hfb s hs
  have hh := ne_track_difference hU h0 hK hε hsrc hR hRd hR hf hg hfb hgb hd ht
  have hz (u x : ℝ) (v : Vel) (s : ℝ) :
      ne_track (localMaxwellian U) ε g u x v s = 0 := by
    unfold ne_track g
    rw [ne_S_zero, mul_zero]
  simp only [hz, sub_zero] at hh
  exact hh

set_option maxHeartbeats 800000 in
private lemma ne_slab_fixed {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q K d ε a b B : ℝ}
    (hK : 0 < K) (hε : 0 < ε)
    (hsrc : ne_SourceBound (localMaxwellian U) q K d)
    (hB : 0 ≤ B) (hBd : 2 * B ≤ d)
    (hshort : K * (b - a) / ε ≤ 1 / 4)
    {h : ℝ → Vel → ℝ} (hm : Measurable (Function.uncurry h))
    (hb : ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |h p.1 p.2| ≤ B) :
    let μ := localMaxwellian U
    ∃ f : ne_Field, ne_Joint f ∧ ne_Box q a b (2 * B) f ∧
      ∀ t ∈ Set.Icc a b, ∀ᵐ p : ℝ × Vel,
        f t p.1 p.2 = ne_flow μ ε a h f t p.1 p.2 := by
  let μ := localMaxwellian U
  let P := ne_flow μ ε a h
  have hR : 0 ≤ 2 * B := by positivity
  have hc (t : ℝ) (ht : t ∈ Set.Icc a b) :
      K * (t - a) / ε + 1 / 4 ≤ 1 / 2 := by
    have hh : K * (t - a) / ε ≤ K * (b - a) / ε :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) hK.le) hε.le
    linarith only [hh, hshort]
  have hmap (f : ne_Field) (hf : ne_Joint f) (hfb : ne_Box q a b (2 * B) f) :
      ne_Joint (P f) ∧ ne_Box q a b (2 * B) (P f) := by
    refine ⟨ne_flow_measurable (ne_maxwellian_measurable U) hm hf, ?_⟩
    intro t ht
    have hw : Measurable (weightQ0 q) := by unfold weightQ0; fun_prop
    have hset : MeasurableSet {p : ℝ × Vel |
        weightQ0 q p.2 * |h p.1 p.2| ≤ B} :=
      measurableSet_le ((hw.comp measurable_snd).mul hm.abs) measurable_const
    have hstart := ne_transport_ae hset hb (t - a)
    have hint := ne_track_bound hU h0 hK hε hsrc hR hBd hf hfb ht
    filter_upwards [hstart, hint] with p hp hi
    let z := Real.exp (-(collFreq μ p.2 * (t - a) / ε))
    let A := h (p.1 - (t - a) * p.2 0) p.2
    let J := ε⁻¹ * ∫ s in Set.Ioc a t, ne_track μ ε f t p.1 p.2 s
    have hz : 0 < z := Real.exp_pos _
    have hz1 : z ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (mul_nonneg (ne_freq_pos_rest hU h0 _).le
          (sub_nonneg.mpr ht.1)) hε.le))
    have hw' : 0 ≤ weightQ0 q p.2 := (Real.exp_pos _).le
    have hA : weightQ0 q p.2 * |A| ≤ B := hp
    have hJ : weightQ0 q p.2 * |J| ≤ B := by
      exact hi.2.trans ((mul_le_mul_of_nonneg_right (hc t ht) hR).trans
        (by linarith))
    change weightQ0 q p.2 * |z * A + J| ≤ 2 * B
    calc
      _ ≤ weightQ0 q p.2 * (|z * A| + |J|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) hw'
      _ = z * (weightQ0 q p.2 * |A|) + weightQ0 q p.2 * |J| := by
        rw [abs_mul, abs_of_pos hz]
        ring
      _ ≤ 2 * B := by
        have hh := mul_le_of_le_one_left (mul_nonneg hw' (abs_nonneg A)) hz1
        linarith
  apply ne_picard hR P hmap
  intro f g hf hg hfb hgb D hD hd t ht
  have hif := ne_track_bound hU h0 hK hε hsrc hR hBd hf hfb ht
  have hig := ne_track_bound hU h0 hK hε hsrc hR hBd hg hgb ht
  have hdiff := ne_track_difference hU h0 hK hε hsrc hR hBd hD hf hg hfb hgb hd ht
  filter_upwards [hif, hig, hdiff] with p hfi hgi hdi
  have hle := hdi.2
  rw [integral_sub hfi.1 hgi.1, mul_sub] at hle
  unfold P ne_flow
  rw [add_sub_add_left_eq_sub]
  exact hle.trans ((mul_le_mul_of_nonneg_right (hc t ht) hD).trans
    (by linarith))

private lemma ne_transport_fields {f g : ne_Field}
    (hf : ne_Joint f) (hg : ne_Joint g) {s : ℝ}
    (he : ∀ᵐ p : ℝ × Vel, f s p.1 p.2 = g s p.1 p.2) (d : ℝ) :
    ∀ᵐ p : ℝ × Vel,
      f s (p.1 - d * p.2 0) p.2 = g s (p.1 - d * p.2 0) p.2 := by
  have hs : Measurable (fun p : ℝ × Vel => (s, p)) :=
    measurable_const.prodMk measurable_id
  unfold ne_Joint at hf hg
  have hm : MeasurableSet {p : ℝ × Vel | f s p.1 p.2 = g s p.1 p.2} :=
    measurableSet_eq_fun (hf.comp hs) (hg.comp hs)
  exact ne_transport_ae
    (P := fun p => f s p.1 p.2 = g s p.1 p.2) hm he d

set_option maxHeartbeats 5000000 in
private lemma ne_exp_continue {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ Bmax > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ τ > 0,
      ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B → B ≤ Bmax →
      ∀ {g : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) →
        IsExpMildSolOn (localMaxwellian U) ε 0 t g →
        (∀ s ∈ Set.Icc 0 t, ∀ᵐ p : ℝ × Vel,
          weightQ0 q p.2 * |g s p.1 p.2| ≤ B) →
        ∃ j : ℝ → ℝ → Vel → ℝ,
          Measurable (fun p : ℝ × ℝ × Vel => j p.1 p.2.1 p.2.2) ∧
          IsExpMildSolOn (localMaxwellian U) ε 0 (t + τ) j ∧
          (∀ᵐ p : ℝ × Vel, g 0 p.1 p.2 = j 0 p.1 p.2) ∧
          (∀ s ∈ Set.Icc 0 (t + τ), ∀ᵐ p : ℝ × Vel,
            weightQ0 q p.2 * |j s p.1 p.2| ≤ 2 * B) := by
  let μ := localMaxwellian U
  obtain ⟨K, hK, d, hd, hsrc⟩ := ne_S_lipschitz hU h0 hq1 hq2
  have hsource : ne_SourceBound μ q K d := hsrc
  refine ⟨d / 2, by positivity, ?_⟩
  intro ε hε _
  let τ := ε / (4 * K)
  have hτ : 0 < τ := by unfold τ; positivity
  refine ⟨τ, hτ, ?_⟩
  intro t B ht hB hBd g hgm hgs hgb
  have hsmall : 2 * B ≤ d := by linarith
  have hshort : K * (t + τ - t) / ε ≤ 1 / 4 := by
    rw [add_sub_cancel_left]
    unfold τ
    apply le_of_eq
    field_simp
    <;> ring
  have htm : Measurable (Function.uncurry (g t)) :=
    hgm.comp (measurable_const.prodMk measurable_id)
  obtain ⟨f, hfm, hfb, hfe⟩ :=
    ne_slab_fixed hU h0 hK hε hsource hB hsmall hshort htm (hgb t ⟨ht, le_rfl⟩)
  let j : ne_Field := fun s x v => if s ≤ t then g s x v else f s x v
  have hjm : ne_Joint j := by
    exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hgm hfm
  have hjold (s : ℝ) (hs : s ≤ t) : j s = g s := by
    funext x v
    exact if_pos hs
  have hjnew (s : ℝ) (hs : t < s) : j s = f s := by
    funext x v
    exact if_neg (not_le.mpr hs)
  have hj0 : j 0 = g 0 := hjold 0 ht
  have hjb : ne_Box q 0 (t + τ) (2 * B) j := by
    intro s hs
    rcases le_or_gt s t with h | h
    · rw [hjold s h]
      filter_upwards [hgb s ⟨hs.1, h⟩] with p hp
      exact hp.trans (by linarith)
    · rw [hjnew s h]
      exact hfb s ⟨h.le, hs.2⟩
  refine ⟨j, hjm, ?_, ?_, hjb⟩
  · intro u hu
    have hmu : Measurable μ := ne_maxwellian_measurable U
    have hgm' : ne_Joint g := hgm
    have hgzero : Measurable (Function.uncurry (g 0)) :=
      hgm.comp (measurable_const.prodMk measurable_id)
    have hflow : ne_Joint (ne_flow μ ε 0 (g 0) g) :=
      ne_flow_measurable hmu hgzero hgm'
    have hge (s : ℝ) (hs : s ∈ Set.Icc 0 t) :
        ∀ᵐ p : ℝ × Vel, g s p.1 p.2 = ne_flow μ ε 0 (g 0) g s p.1 p.2 := by
      simpa only [ne_flow, ne_track, ne_S, intervalIntegral.integral_of_le hs.1]
        using hgs s hs
    have hgoal : ∀ᵐ p : ℝ × Vel,
        j u p.1 p.2 = ne_flow μ ε 0 (j 0) j u p.1 p.2 := by
      rcases le_or_gt u t with hut | htu
      · filter_upwards [hge u ⟨hu.1, hut⟩] with p hp
        have he : (∫ s in Set.Ioc 0 u, ne_track μ ε j u p.1 p.2 s) =
            ∫ s in Set.Ioc 0 u, ne_track μ ε g u p.1 p.2 s := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          unfold ne_track
          rw [hjold s (hs.2.trans hut)]
        unfold ne_flow
        rw [hjold u hut, hj0, he]
        exact hp
      · have hpast := ne_transport_fields hgm' hflow (s := t)
          (hge t ⟨ht, le_rfl⟩) (u - t)
        have hnew := hfe u ⟨htu.le, hu.2⟩
        have hji := ne_track_bound hU h0 hK hε hsource
          (show 0 ≤ 2 * B by positivity) hsmall hjm hjb hu
        filter_upwards [hpast, hnew, hji] with p hp hf hi
        let x := p.1 - (u - t) * p.2 0
        let v := p.2
        let z := Real.exp (-(collFreq μ v * (u - t) / ε))
        have hx (s : ℝ) : x - (t - s) * v 0 = p.1 - (u - s) * v 0 := by
          unfold x v
          ring
        have hz (s : ℝ) :
            Real.exp (-(collFreq μ v * (u - s) / ε)) =
              z * Real.exp (-(collFreq μ v * (t - s) / ε)) := by
          unfold z
          rw [← Real.exp_add]
          congr 1
          ring
        have hleft : (∫ s in Set.Ioc 0 t, ne_track μ ε j u p.1 v s) =
            z * ∫ s in Set.Ioc 0 t, ne_track μ ε g t x v s := by
          rw [← integral_const_mul]
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          unfold ne_track
          rw [hjold s hs.2, hx s, hz s, mul_assoc]
        have hright : (∫ s in Set.Ioc t u, ne_track μ ε j u p.1 v s) =
            ∫ s in Set.Ioc t u, ne_track μ ε f u p.1 v s := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          unfold ne_track
          rw [hjnew s hs.1]
        have hsplit : (∫ s in Set.Ioc 0 u, ne_track μ ε j u p.1 v s) =
            (∫ s in Set.Ioc 0 t, ne_track μ ε j u p.1 v s) +
            ∫ s in Set.Ioc t u, ne_track μ ε j u p.1 v s := by
          have hdj : Disjoint (Set.Ioc (0 : ℝ) t) (Set.Ioc t u) := by
            rw [Set.disjoint_left]
            intro s hs hs'
            exact (not_lt.mpr hs.2) hs'.1
          have he : Set.Ioc (0 : ℝ) u = Set.Ioc 0 t ∪ Set.Ioc t u := by
            ext s
            simp only [Set.mem_Ioc, Set.mem_union]
            constructor
            · intro hs
              rcases le_or_gt s t with h | h
              · exact Or.inl ⟨hs.1, h⟩
              · exact Or.inr ⟨h, hs.2⟩
            · rintro (hs | hs)
              · exact ⟨hs.1, hs.2.trans htu.le⟩
              · exact ⟨ht.trans_lt hs.1, hs.2⟩
          have hil : IntegrableOn (ne_track μ ε j u p.1 v) (Set.Ioc 0 t) :=
            hi.1.mono_set (fun _ hs => ⟨hs.1, hs.2.trans htu.le⟩)
          have hir : IntegrableOn (ne_track μ ε j u p.1 v) (Set.Ioc t u) :=
            hi.1.mono_set (fun _ hs => ⟨ht.trans_lt hs.1, hs.2⟩)
          rw [he, setIntegral_union hdj measurableSet_Ioc hil hir]
        change g t x v = ne_flow μ ε 0 (g 0) g t x v at hp
        change f u p.1 v = ne_flow μ ε t (g t) f u p.1 v at hf
        change j u p.1 v = ne_flow μ ε 0 (j 0) j u p.1 v
        rw [hjnew u htu, hf, hj0]
        unfold ne_flow at hp ⊢
        rw [hsplit, hleft, hright, hz 0]
        change z * g t x v + _ = _
        rw [hp, hx 0]
        ring
    simpa only [ne_flow, ne_track, ne_S, intervalIntegral.integral_of_le hu.1]
      using hgoal
  · filter_upwards with p
    rw [hj0]

private lemma ne_boost_measurable (u : ℝ) {F : ℝ → ℝ → Vel → ℝ}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel =>
      galileanBoost u F p.1 p.2.1 p.2.2) := by
  exact hm.comp (measurable_fst.prodMk
    ((measurable_snd.fst.add (measurable_const.mul measurable_fst)).prodMk
      (measurable_snd.snd.add measurable_const)))

private lemma ne_unboost (u : ℝ) (F : ℝ → ℝ → Vel → ℝ) :
    galileanBoost (-u) (galileanBoost u F) = F := by
  funext t x v
  simp [galileanBoost, neg_mul, neg_smul, neg_add_cancel_right]

private lemma ne_rest_extension {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ Bmax > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ τ > 0,
      ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B → B ≤ Bmax →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 t F →
        (∀ s ∈ Set.Icc 0 t, ne_GBall U q B F s) →
        ∃ G : ℝ → ℝ → Vel → ℝ,
          Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) ∧
          IsSignedIntegralSolOn ε 0 (t + τ) G ∧
          (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = G 0 p.1 p.2) ∧
          (∀ s ∈ Set.Icc 0 (t + τ), ne_GBall U q (2 * B) G s) := by
  obtain ⟨Bmax, hBmax, hext⟩ := ne_exp_continue hU h0 hq1 hq2
  refine ⟨Bmax, hBmax, ?_⟩
  intro ε hε hε1
  obtain ⟨τ, hτ, hstep⟩ := hext hε hε1
  refine ⟨τ, hτ, ?_⟩
  intro t B ht hB hB' F hm hs hG
  let μ := localMaxwellian U
  let g := fun s x v => F s x v - μ v
  have hμ : Measurable μ := ne_maxwellian_measurable U
  have hgm : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) :=
    hm.sub (hμ.comp measurable_snd.snd)
  have hgb (s : ℝ) (hst : s ∈ Set.Icc 0 t) :
      ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g s p.1 p.2| ≤ B := by
    simpa only [ne_GBall, weightQ, weightQ0, h0, zero_smul, sub_zero,
      μ, g] using hG s hst
  have heq : (fun s x v => localMaxwellian U v + g s x v) = F := by
    funext s x v
    unfold g μ
    ring
  have hsg : IsExpMildSolOn μ ε 0 t g := by
    rcases ht.eq_or_lt with he | hp
    · subst t
      intro s hst
      have hz : s = 0 := le_antisymm hst.2 hst.1
      subst s
      filter_upwards with p
      simp
    · apply (lem_mild_equiv hU h0 hq1 hq2 hε hp hgm ⟨B, hB, hgb⟩).mp
      rw [heq]
      exact hs
  obtain ⟨j, hjm, hjs, hj0, hjb⟩ := hstep ht hB hB' hgm hsg hgb
  let G := fun s x v => μ v + j s x v
  have hGm : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) :=
    (hμ.comp measurable_snd.snd).add hjm
  have hGs : IsSignedIntegralSolOn ε 0 (t + τ) G :=
    (lem_mild_equiv hU h0 hq1 hq2 hε (show 0 < t + τ by linarith) hjm
      ⟨2 * B, by positivity, hjb⟩).mpr hjs
  refine ⟨G, hGm, hGs, ?_, ?_⟩
  · filter_upwards [hj0] with p hp
    change F 0 p.1 p.2 = μ p.2 + j 0 p.1 p.2
    rw [← hp]
    unfold g
    ring
  · intro s hst
    simpa only [ne_GBall, weightQ, weightQ0, h0, zero_smul, sub_zero,
      G, μ, add_sub_cancel_left] using hjb s hst

private lemma ne_local_extension {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    {η : ℝ} (hη : 0 < η) :
    ∃ Bmax > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ τ > 0,
      ∀ {t B : ℝ}, 0 ≤ t → 0 ≤ B → B ≤ Bmax →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 t F →
        (∀ s ∈ Set.Icc 0 t, ne_GBall U q B F s) →
        ∃ G : ℝ → ℝ → Vel → ℝ,
          Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) ∧
          IsSignedIntegralSolOn ε 0 (t + τ) G ∧
          (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = G 0 p.1 p.2) ∧
          (∀ s ∈ Set.Icc 0 (t + τ), ne_VBall (localMaxwellian U) η G s) ∧
          (∀ s ∈ Set.Icc 0 (t + τ), ne_GBall U q (2 * B) G s) := by
  let u := U.bulkVel
  let V : EulerState := ⟨U.ρ, 0, 3 * U.ρ * U.temp / 2⟩
  have hρ := hU.1
  have hθ := EulerState.temp_pos hU
  have hV : V.IsPhysical := by
    refine ⟨hρ, ?_⟩
    change (0 : ℝ) ^ 2 < 2 * U.ρ * (3 * U.ρ * U.temp / 2)
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)]
    positivity
  have hV0 : V.bulkVel = 0 := by simp [EulerState.bulkVel, V]
  have hVT : V.temp = U.temp := by
    change (2 * U.ρ * (3 * U.ρ * U.temp / 2) - 0 ^ 2) /
      (3 * U.ρ ^ 2) = U.temp
    field_simp
    <;> ring
  have hμ (v : Vel) : localMaxwellian V v = localMaxwellian U (v + u • e1) := by
    unfold localMaxwellian
    rw [hV0, hVT, zero_smul, sub_zero]
    change U.ρ / _ * _ = _
    simp only [u, add_sub_cancel_right]
  have hvq1 : 1 / (4 * V.temp) < q := by rw [hVT]; exact hq1
  have hvq2 : q < 1 / (2 * V.temp) := by rw [hVT]; exact hq2
  obtain ⟨D, hD, hext⟩ := ne_rest_extension hV hV0 hvq1 hvq2
  obtain ⟨L, hL, hLV⟩ := ne_gauss_V_embedding hU hq1
  refine ⟨min D (η / (2 * L)), by positivity, ?_⟩
  intro ε hε hε1
  obtain ⟨τ, hτ, hstep⟩ := hext hε hε1
  refine ⟨τ, hτ, ?_⟩
  intro t B ht hB hB' F hm hs hG
  have hBD := hB'.trans (min_le_left _ _)
  have hBL : L * (2 * B) ≤ η := by
    have hh := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp
      (hB'.trans (min_le_right _ _))
    nlinarith
  have hbm := ne_boost_measurable u hm
  have hbs : IsSignedIntegralSolOn ε 0 t (galileanBoost u F) :=
    ne_boost_signed hs
  have hbG (s : ℝ) (hst : s ∈ Set.Icc 0 t) :
      ne_GBall V q B (galileanBoost u F) s :=
    (ne_boost_G (U := U) (u := u) rfl hV0 hμ).mp (hG s hst)
  obtain ⟨J, hjm, hjs, hj0, hjb⟩ :=
    hstep ht hB hBD hbm hbs hbG
  let G := galileanBoost (-u) J
  have hgm : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) :=
    ne_boost_measurable (-u) hjm
  have hgs : IsSignedIntegralSolOn ε 0 (t + τ) G :=
    ne_boost_signed hjs
  have heG : galileanBoost u G = J := by
    simpa only [neg_neg, G] using ne_unboost (-u) J
  have hgb (s : ℝ) (hst : s ∈ Set.Icc 0 (t + τ)) :
      ne_GBall U q (2 * B) G s := by
    apply (ne_boost_G (U := U) (u := u) rfl hV0 hμ).mpr
    rw [heG]
    exact hjb s hst
  refine ⟨G, hgm, hgs, ?_, ?_, hgb⟩
  · have htr := ne_translate_pair ((-u) * 0, (-u) • e1)
    filter_upwards [htr.quasiMeasurePreserving.ae hj0] with p hp
    change galileanBoost (-u) (galileanBoost u F) 0 p.1 p.2 =
      G 0 p.1 p.2 at hp
    rw [ne_unboost] at hp
    exact hp
  · intro s hst
    filter_upwards [ae_ae_of_ae_prod (hgb s hst)] with x hx
    have hfm : Measurable (fun v => G s x v - localMaxwellian U v) :=
      (hgm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
        (ne_maxwellian_measurable U)
    obtain ⟨hi, hle⟩ := hLV (show 0 ≤ 2 * B by positivity) _ hfm hx
    exact ⟨hi, hle.trans hBL⟩

private lemma ne_global_upgrade {U : EulerState} (hU : U.IsPhysical)
    {q b : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    (hb : 0 < b) :
    ∃ d > 0, ∃ M > 0, ∀ {ε r : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ r → r ≤ d →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        (∀ T > 0, IsMildSolOn ε 0 T F) →
        (∀ t ≥ 0, ne_HBall (localMaxwellian U) b r F t) →
        ne_GBall U q r F 0 →
        ∀ t ≥ 0, ne_GBall U q (M * r) F t := by
  obtain ⟨η, hη, hu⟩ := lem_V_unique hU
  obtain ⟨L, hL, hV⟩ := ne_V_embedding hU hb
  obtain ⟨Bmax, hBmax, hext⟩ := ne_local_extension hU hq1 hq2 hη
  obtain ⟨M, hM, d, hd, himp⟩ := ne_duhamel_improvement hU hq1 hq2 hb
  have hMp : 0 < M := lt_of_lt_of_le one_pos hM
  refine ⟨min d (min (Bmax / M) (η / L)), by positivity, M, hMp, ?_⟩
  intro ε r hε hε1 hr hr' F hm hs hH hinit
  have hrd := hr'.trans (min_le_left _ _)
  have hr'' := hr'.trans (min_le_right _ _)
  have hMB : M * r ≤ Bmax := by
    rw [mul_comm]
    exact (le_div_iff₀ hMp).mp (hr''.trans (min_le_left _ _))
  have hLr : L * r ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp (hr''.trans (min_le_right _ _))
  have hfV (t : ℝ) (ht : 0 ≤ t) : ne_VBall (localMaxwellian U) η F t := by
    filter_upwards [hH t ht] with x hx
    have hfm : Measurable (fun v => F t x v - localMaxwellian U v) :=
      (hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).sub
        (ne_maxwellian_measurable U)
    obtain ⟨hi, hle⟩ := hV _ hfm hx.1
    exact ⟨hi, hle.trans ((mul_le_mul_of_nonneg_left hx.2 hL.le).trans hLr)⟩
  obtain ⟨τ, hτ, hstep⟩ := hext hε hε1
  have hsol (t : ℝ) (ht : 0 ≤ t) : IsSignedIntegralSolOn ε 0 t F := by
    intro s hst
    exact (hs (t + 1) (by linarith)).2 s ⟨hst.1, by linarith [hst.2]⟩
  have hind (n : ℕ) :
      ∀ t ∈ Set.Icc 0 ((n : ℝ) * τ), ne_GBall U q (M * r) F t := by
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := by
        have := ht.2
        simp only [Nat.cast_zero, zero_mul] at this
        exact le_antisymm this ht.1
      subst t
      filter_upwards [hinit] with p hp
      exact hp.trans (le_mul_of_one_le_left hr hM)
    | succ n ih =>
      let t := (n : ℝ) * τ
      have ht : 0 ≤ t := by unfold t; positivity
      have ht' : 0 < t + τ := by linarith
      obtain ⟨G, hgm, hgs, hg0, hgV, hgB⟩ :=
        hstep ht (mul_nonneg hMp.le hr) hMB hm (hsol t ht) ih
      have he := hu hε hε1 le_rfl ht' hm hgm
        (hs _ ht').2 hgs hg0 (fun s hst => hfV s hst.1) hgV
      have hgH (s : ℝ) (hs' : s ∈ Set.Icc 0 (t + τ)) :
          ne_HBall (localMaxwellian U) b r G s :=
        ne_HBall_congr (he s hs') (hH s hs'.1)
      have hgInit : ne_GBall U q r G 0 := by
        filter_upwards [hg0, hinit] with p hp hp'
        rw [← hp]
        exact hp'
      have hnew := himp hε ht' hr hrd hgm hgs hgInit hgH hgB
      intro s hst
      have hst' : s ∈ Set.Icc 0 (t + τ) := by
        simpa only [Nat.cast_succ, add_mul, one_mul, t] using hst
      filter_upwards [he s hst', hnew s hst'] with p hp hp'
      rw [hp]
      exact hp'
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / τ)
  exact hind n t ⟨ht, ((div_lt_iff₀ hτ).mp hn).le⟩

/-- **Proposition 3.3 (Global pointwise Gaussian bound and mollified initial gradient bound, eqs. 3.15–3.16).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δstar, Cstar` may depend on `ck`).
Part (i) states the outer uniform Gaussian bound of eq. (3.15) (omitting the intermediate
$H_{3\varrho/2}$ middle term and the separate mollified-datum restatement). Part (ii) states the
spatial gradient bound eq. (3.16) for `0 < ℓ ≤ 1` assuming a pointwise Gaussian bound on `F0`. -/
theorem prop_noneq_gauss {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ q : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    ∃ δstar > 0, ∃ Cstar > 0,
      ∀ {F0 : ℝ → Vel → ℝ} {ε δ δq : ℝ},
        0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δstar → 0 ≤ δq → δq ≤ δstar →
        Measurable (Function.uncurry F0) →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        HasSmallKineticData μ (3 * ϱ / 2) F0 δ →
        (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ δq) →
        (∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 * |ck.boltzNonEq ε F0 t p.1 p.2 - μ p.2| ≤
            Cstar * (δq + δ)) ∧
        (∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≤ 1 →
          (∀ x v, weightQ q Ubar.bulkVel v * |F0 x v - μ v| ≤ δq) →
          ∀ x v, DifferentiableAt ℝ (fun y => kineticConv1D φ ℓ F0 y v) x ∧
            weightQ q Ubar.bulkVel v * |deriv (fun y => kineticConv1D φ ℓ F0 y v) x| ≤
              (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * δq) := by
  let μ := localMaxwellian Ubar
  let b := 3 * ϱ / 2
  have hb : 0 < b := by unfold b; positivity
  have hC0 : 0 < ck.C0 := lt_of_lt_of_le one_pos ck.hC0
  obtain ⟨d, hd, M, hM, hupgrade⟩ := ne_global_upgrade hU hq1 hq2 hb
  have hdck := ck.hδCK
  refine ⟨min ck.δCK (d / (2 * ck.C0)), by positivity, M * ck.C0,
    mul_pos hM hC0, ?_⟩
  intro F0 ε δ δq hε hε1 hδ hδ' hq hq' hm he hn hdata hinit
  constructor
  · have hδck := hδ'.trans (min_le_left _ _)
    obtain ⟨hfm, hsol, hzero, _, hbound⟩ :=
      ck.thm2_1_mild hε hε1 hδ hδck hm he hn hdata
    let r := ck.C0 * (δq + δ)
    have hr : 0 ≤ r := by unfold r; positivity
    have hr' : r ≤ d := by
      have h1 := (le_div_iff₀ (show 0 < 2 * ck.C0 by positivity)).mp
        (hδ'.trans (min_le_right _ _))
      have h2 := (le_div_iff₀ (show 0 < 2 * ck.C0 by positivity)).mp
        (hq'.trans (min_le_right _ _))
      unfold r
      nlinarith
    have hH (t : ℝ) (ht : 0 ≤ t) :
        ne_HBall μ b r (ck.boltzNonEq ε F0) t := by
      obtain ⟨hi, hfin, hle⟩ := hbound t ht
      have htm : Measurable (Function.uncurry
          (fun x v => ck.boltzNonEq ε F0 t x v - μ v)) :=
        (hfm.comp (measurable_const.prodMk measurable_id)).sub
          ((ne_maxwellian_measurable Ubar).comp measurable_snd)
      have ha := ne_linf_ae hfin hle
        (ne_hnorm_measurable (b := b) (ne_maxwellian_measurable Ubar) htm)
      filter_upwards [hi, ha] with x hx hx'
      refine ⟨?_, hx'.trans ?_⟩
      · rw [show 2 * b = 3 * ϱ by unfold b; ring]
        exact hx
      · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hq) hC0.le
    have hi : ne_GBall Ubar q r (ck.boltzNonEq ε F0) 0 := by
      filter_upwards [hinit] with p hp
      rw [hzero]
      exact hp.trans ((le_add_of_nonneg_right hδ).trans
        (le_mul_of_one_le_left (add_nonneg hq hδ) ck.hC0))
    intro t ht
    rw [mul_assoc]
    exact hupgrade hε hε1 hr hr' hfm hsol hH hi t ht
  · intro ℓ hℓ _ hpoint x v
    exact ne_gradient hφ hℓ hm hq hpoint x v

private lemma ne_weight_identity (μ : Vel → ℝ) (b : ℝ) (v : Vel) (a : ℝ) :
    Real.exp (2 * b * ‖v‖ ^ 2) * a ^ 2 / μ v =
      (Real.exp (2 * b * ‖v‖ ^ 2) / μ v) * a ^ 2 := by
  ring

private lemma ne_minkowski_aux {W : Vel → ℝ} (hW : Measurable W)
    (hp : ∀ v, 0 < W v) {k : ℝ → ℝ}
    (hkm : Measurable k) (hkn : ∀ y, 0 ≤ k y) (hki : Integrable k)
    (hkmass : (∫ y, k y) = 1)
    {f : ℝ → Vel → ℝ} (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ y, Integrable (fun v => W v * (f y v) ^ 2))
    {B : ℝ}
    (hfb : ∀ y, Real.sqrt (∫ v, W v * (f y v) ^ 2) ≤ B) :
    (∀ᵐ v, Integrable (fun y => k y * f y v)) ∧
    Integrable (fun v => W v * (∫ y, k y * f y v) ^ 2) ∧
    Real.sqrt (∫ v, W v * (∫ y, k y * f y v) ^ 2) ≤
      ∫ y, k y * Real.sqrt (∫ v, W v * (f y v) ^ 2) := by
  let n := fun y => Real.sqrt (∫ v, W v * (f y v) ^ 2)
  let m := fun v => ∫ y, k y * f y v
  have hn (y : ℝ) : 0 ≤ n y := Real.sqrt_nonneg _
  have hnm : Measurable n := by
    apply Measurable.sqrt
    apply ne_param_integral
    exact (hW.comp measurable_snd).mul (hfm.pow_const 2)
  have hmm : Measurable m := by
    apply ne_param_integral
    exact (hkm.comp measurable_snd).mul (hfm.comp measurable_swap)
  have hni : Integrable (fun y => k y * n y) := by
    apply (hki.mul_const B).mono' (hkm.mul hnm).aestronglyMeasurable
    filter_upwards with y
    change ‖k y * n y‖ ≤ k y * B
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkn y) (hn y))]
    exact mul_le_mul_of_nonneg_left (hfb y) (hkn y)
  let N := ∫ y, k y * n y
  have hN : 0 ≤ N := integral_nonneg fun y => mul_nonneg (hkn y) (hn y)
  have hs (e : ℝ) (he : 0 < e) :
      (∀ᵐ v, Integrable (fun y => k y * f y v)) ∧
      Integrable (fun v => W v * (m v) ^ 2) ∧
      Real.sqrt (∫ v, W v * (m v) ^ 2) ≤ N + e := by
    let r := fun y => n y + e
    let A := fun y => k y * r y
    let D := fun y v => (k y / r y) * (W v * (f y v) ^ 2)
    have hr (y : ℝ) : 0 < r y := add_pos_of_nonneg_of_pos (hn y) he
    have hA (y : ℝ) : 0 ≤ A y := mul_nonneg (hkn y) (hr y).le
    have hAi : Integrable A := by
      have hh := hni.add (hki.mul_const e)
      change Integrable (fun y => k y * n y + k y * e) at hh
      simpa only [A, r, mul_add] using hh
    have hAmass : (∫ y, A y) = N + e := by
      unfold A r
      simp_rw [mul_add]
      rw [integral_add hni (hki.mul_const e), integral_mul_const, hkmass, one_mul]
    have hD (y : ℝ) (v : Vel) : 0 ≤ D y v :=
      mul_nonneg (div_nonneg (hkn y) (hr y).le)
        (mul_nonneg (hp v).le (sq_nonneg _))
    have hDm : Measurable (Function.uncurry D) := by
      have hrm : Measurable r := hnm.add measurable_const
      exact ((hkm.div hrm).comp measurable_fst).mul
        ((hW.comp measurable_snd).mul (hfm.pow_const 2))
    have hDi (y : ℝ) : Integrable (D y) :=
      (hfi y).const_mul (k y / r y)
    have hDle (y : ℝ) : (∫ v, D y v) ≤ k y * n y := by
      have hn2 : (∫ v, W v * (f y v) ^ 2) = (n y) ^ 2 :=
        (Real.sq_sqrt (integral_nonneg fun v =>
          mul_nonneg (hp v).le (sq_nonneg _))).symm
      unfold D
      rw [integral_const_mul, hn2, div_mul_eq_mul_div, div_le_iff₀ (hr y)]
      unfold r
      nlinarith [mul_nonneg (mul_nonneg (hkn y) (hn y)) he.le]
    have hDn (y : ℝ) (v : Vel) : ‖D y v‖ = D y v :=
      Real.norm_of_nonneg (hD y v)
    have hDmi : Measurable (fun y => ∫ v, D y v) := ne_param_integral hDm
    have hDii : Integrable (fun y => ∫ v, D y v) := by
      apply hni.mono' hDmi.aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hD y))]
      exact hDle y
    have hprod : Integrable (Function.uncurry D) (volume.prod volume) := by
      apply (integrable_prod_iff hDm.aestronglyMeasurable).2
      constructor
      · exact Eventually.of_forall hDi
      · simpa only [Function.uncurry_apply_pair, hDn] using hDii
    have hswap : (∫ v, ∫ y, D y v) = ∫ y, ∫ v, D y v :=
      (integral_integral_swap hprod).symm
    have hDleft : ∀ᵐ v, Integrable (fun y => D y v) := by
      exact ((integrable_prod_iff' hDm.aestronglyMeasurable).1 hprod).1
    have hDouter : Integrable (fun v => ∫ y, D y v) := by
      have hh := ((integrable_prod_iff' hDm.aestronglyMeasurable).1 hprod).2
      simpa only [Function.uncurry_apply_pair, hDn] using hh
    let a := N + e
    have ha : 0 < a := add_pos_of_nonneg_of_pos hN he
    have hpoint (v : Vel) (hv : Integrable (fun y => D y v)) :
        Integrable (fun y => k y * f y v) ∧
        W v * (m v) ^ 2 ≤ a * (∫ y, D y v) := by
      have hw := hp v
      have hf : Measurable (fun y => f y v) :=
        hfm.comp (measurable_id.prodMk measurable_const)
      have hif : Integrable (fun y => k y * f y v) := by
        apply (hAi.add (hv.const_mul (W v)⁻¹)).mono'
          (hkm.mul hf).aestronglyMeasurable
        filter_upwards with y
        change ‖k y * f y v‖ ≤ A y + (W v)⁻¹ * D y v
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hkn y)]
        have hy := hr y
        have hsq : |f y v| * r y ≤ (r y) ^ 2 + (f y v) ^ 2 := by
          nlinarith [sq_nonneg (r y - |f y v|), sq_abs (f y v),
            sq_nonneg (r y), sq_nonneg (f y v)]
        have haux : |f y v| ≤ r y + (f y v) ^ 2 / r y := by
          rw [← sub_le_iff_le_add', le_div_iff₀ hy]
          nlinarith
        calc
          _ ≤ k y * (r y + (f y v) ^ 2 / r y) :=
            mul_le_mul_of_nonneg_left haux (hkn y)
          _ = A y + (W v)⁻¹ * D y v := by
            unfold A D
            field_simp
            <;> ring
      refine ⟨hif, ?_⟩
      have hquad (y : ℝ) :
          (2 * a * W v * m v) * (k y * f y v) ≤
            (W v * (m v) ^ 2) * A y + a ^ 2 * D y v := by
        have hy := hr y
        have hh := mul_nonneg
          (div_nonneg (mul_nonneg (hkn y) hw.le) hy.le)
          (sq_nonneg (m v * r y - a * f y v))
        apply sub_nonneg.mp
        convert hh using 1
        unfold A D
        field_simp
        <;> ring
      have hq := integral_mono
        (hif.const_mul (2 * a * W v * m v))
        ((hAi.const_mul (W v * (m v) ^ 2)).add (hv.const_mul (a ^ 2))) hquad
      simp only [Pi.add_apply] at hq
      rw [integral_add (hAi.const_mul (W v * (m v) ^ 2)) (hv.const_mul (a ^ 2)),
        integral_const_mul, integral_const_mul, integral_const_mul, hAmass] at hq
      change 2 * a * W v * m v * m v ≤
        W v * (m v) ^ 2 * a + a ^ 2 * (∫ y, D y v) at hq
      apply le_of_mul_le_mul_left _ ha
      nlinarith only [hq]
    have hpt := hDleft.mono fun v hv => hpoint v hv
    have hmi : Integrable (fun v => W v * (m v) ^ 2) := by
      apply (hDouter.const_mul a).mono'
        (hW.mul (hmm.pow_const 2)).aestronglyMeasurable
      filter_upwards [hpt] with v hv
      change ‖W v * (m v) ^ 2‖ ≤ a * (∫ y, D y v)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hp v).le (sq_nonneg _))]
      exact hv.2
    refine ⟨hpt.mono fun v hv => hv.1, hmi, ?_⟩
    have hle := integral_mono_ae hmi (hDouter.const_mul a)
      (hpt.mono fun v hv => hv.2)
    rw [integral_const_mul, hswap] at hle
    have hle' : (∫ y, ∫ v, D y v) ≤ N := integral_mono hDii hni hDle
    have hsq : (∫ v, W v * (m v) ^ 2) ≤ a ^ 2 := by
      calc
        _ ≤ a * (∫ y, ∫ v, D y v) := hle
        _ ≤ a * a := mul_le_mul_of_nonneg_left
          (hle'.trans (le_add_of_nonneg_right he.le)) ha.le
        _ = a ^ 2 := (sq a).symm
    exact (Real.sqrt_le_sqrt hsq).trans (Real.sqrt_sq ha.le).le
  exact ⟨(hs 1 one_pos).1, (hs 1 one_pos).2.1,
    le_of_forall_pos_le_add fun e he => (hs e he).2.2⟩

private lemma ne_minkowski {μ : Vel → ℝ} (hm : Measurable μ)
    (hp : ∀ v, 0 < μ v) {b : ℝ} {k : ℝ → ℝ}
    (hkm : Measurable k) (hkn : ∀ y, 0 ≤ k y) (hkmass : (∫ y, k y) = 1)
    {f : ℝ → Vel → ℝ} (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ y, Integrable (fun v =>
      Real.exp (2 * b * ‖v‖ ^ 2) * (f y v) ^ 2 / μ v))
    {B : ℝ} (hfb : ∀ y, normHbeta μ b (f y) ≤ B) :
    (∀ᵐ v, Integrable (fun y => k y * f y v)) ∧
    Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) *
      (∫ y, k y * f y v) ^ 2 / μ v) ∧
    normHbeta μ b (fun v => ∫ y, k y * f y v) ≤
      ∫ y, k y * normHbeta μ b (f y) := by
  let W := fun v => Real.exp (2 * b * ‖v‖ ^ 2) / μ v
  have hW : Measurable W := by unfold W; fun_prop
  have hWp (v : Vel) : 0 < W v := div_pos (Real.exp_pos _) (hp v)
  have hi (y : ℝ) : Integrable (fun v => W v * (f y v) ^ 2) := by
    simpa only [W, ne_weight_identity] using hfi y
  have hle (y : ℝ) : Real.sqrt (∫ v, W v * (f y v) ^ 2) ≤ B := by
    simpa only [W, normHbeta, ne_weight_identity] using hfb y
  simpa only [W, normHbeta, ne_weight_identity] using
    ne_minkowski_aux hW hWp hkm hkn (ne_integrable_of_mass hkmass) hkmass hfm hi hle

private lemma ne_norm_congr {μ : Vel → ℝ} {b : ℝ} {f g : Vel → ℝ}
    (he : f =ᵐ[volume] g) :
    normHbeta μ b f = normHbeta μ b g := by
  unfold normHbeta
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with v hv
  rw [hv]

private lemma ne_integrable_congr {μ : Vel → ℝ} {b : ℝ} {f g : Vel → ℝ}
    (he : f =ᵐ[volume] g)
    (hi : Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) * (f v) ^ 2 / μ v)) :
    Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) := by
  apply hi.congr
  filter_upwards [he] with v hv
  rw [hv]

private lemma ne_partition_bound {μ : Vel → ℝ} {b : ℝ} {F : ℝ → Vel → ℝ}
    (hfin : kineticTV μ b F Set.univ ≠ ⊤)
    (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
    (∑ i : Fin n, normHbeta μ b
      (fun v => F (p i.succ) v - F (p i.castSucc) v)) ≤
        (kineticTV μ b F Set.univ).toReal := by
  have he : (∑ i : Fin n, ENNReal.ofReal (normHbeta μ b
      (fun v => F (p i.succ) v - F (p i.castSucc) v))) ≤
        kineticTV μ b F Set.univ := by
    unfold kineticTV
    exact le_iSup_of_le n (le_iSup_of_le p (le_iSup_of_le hp
      (le_iSup_of_le (fun i => Set.mem_univ (p i)) le_rfl)))
  have ht := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)] at ht
  simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), normHbeta] using ht

private lemma ne_pair_bound {μ : Vel → ℝ} {b : ℝ} {F : ℝ → Vel → ℝ}
    (hfin : kineticTV μ b F Set.univ ≠ ⊤) (x y : ℝ) :
    normHbeta μ b (fun v => F x v - F y v) ≤
      (kineticTV μ b F Set.univ).toReal := by
  have hordered (a c : ℝ) (hac : a ≤ c) :
      normHbeta μ b (fun v => F c v - F a v) ≤
        (kineticTV μ b F Set.univ).toReal := by
    let p : Fin 2 → ℝ := ![a, c]
    have hmono : Monotone p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [p]
    have h := ne_partition_bound hfin 1 p hmono
    rw [Fin.sum_univ_one] at h
    exact h
  rcases le_total y x with hyx | hxy
  · exact hordered y x hyx
  · have he : normHbeta μ b (fun v => F x v - F y v) =
        normHbeta μ b (fun v => F y v - F x v) := by
      unfold normHbeta
      congr 1
      apply integral_congr_ae
      filter_upwards with v
      rw [sub_sq_comm]
    rw [he]
    exact hordered x y hxy

private lemma ne_conv_change (φ : ℝ → ℝ) (ℓ : ℝ)
    (F : ℝ → Vel → ℝ) (x : ℝ) (v : Vel) :
    kineticConv1D φ ℓ F x v =
      ∫ y, scaledMollifier φ ℓ y * F (x - y) v := by
  let f := fun z => scaledMollifier φ ℓ (x - z) * F z v
  have hh : (∫ z : ℝ, f (x - z)) = ∫ z : ℝ, f z := by
    rw [integral_sub_left_eq_self]
  simpa only [f, sub_sub_cancel, kineticConv1D, conv1D] using hh.symm

private lemma ne_kinetic_data {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ R b d : ℝ}
    (hℓ : 0 < ℓ) (hR : 0 < R)
    {F : ℝ → Vel → ℝ} (hF : Measurable (Function.uncurry F))
    (hfar : ∀ x, R < |x| → ∀ v, F x v = localMaxwellian U v)
    (hdata : HasSmallKineticData (localMaxwellian U) b F d) :
    HasSmallKineticData (localMaxwellian U) b (kineticConv1D φ ℓ F) (2 * d) := by
  let μ := localMaxwellian U
  let k := scaledMollifier φ ℓ
  let G := kineticConv1D φ ℓ F
  let V := (kineticTV μ b F Set.univ).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  have hμ : Measurable μ := ne_maxwellian_measurable U
  have hμp (v : Vel) : 0 < μ v := localMaxwellian_pos hU v
  have hkm : Measurable k := ne_scaled_measurable hφ ℓ
  have hkn : ∀ y, 0 ≤ k y := ne_scaled_nonneg hφ hℓ
  have hmass : (∫ y, k y) = 1 := ne_scaled_mass hφ hℓ
  have hki := ne_integrable_of_mass hmass
  obtain ⟨hi, hij, _, htv, hsize⟩ := hdata
  have hVd : V ≤ d := by
    have hn : 0 ≤ normLinfXHbeta μ b (fun x v => F x v - μ v) :=
      ENNReal.toReal_nonneg
    exact le_trans (le_add_of_nonneg_left hn) hsize
  have hp (x y : ℝ) : normHbeta μ b (fun v => F x v - F y v) ≤ V :=
    ne_pair_bound htv x y
  have hc (x : ℝ) : normHbeta μ b (fun v => F x v - μ v) ≤ V := by
    have he : F (R + 1) = μ := by
      funext v
      exact hfar _ (by rw [abs_of_pos (by linarith : 0 < R + 1)]; linarith) v
    simpa only [he] using hp x (R + 1)
  have hshift (x : ℝ) : Measurable
      (Function.uncurry (fun y v => F (x - y) v)) :=
    hF.comp ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  let f := fun x y v => F (x - y) v - μ v
  have hfm (x : ℝ) : Measurable (Function.uncurry (f x)) :=
    (hshift x).sub (hμ.comp measurable_snd)
  have hcenter (x : ℝ) :
      (∀ᵐ v, Integrable (fun y => k y * f x y v) ∧
        (∫ y, k y * f x y v) = G x v - μ v) ∧
      Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) *
        (G x v - μ v) ^ 2 / μ v) ∧
      normHbeta μ b (fun v => G x v - μ v) ≤ V := by
    obtain ⟨ha, hi', hn⟩ := ne_minkowski hμ hμp hkm hkn hmass (hfm x)
      (fun y => hi (x - y)) (fun y => hc (x - y))
    have he : (fun v => ∫ y, k y * f x y v) =ᵐ[volume]
        (fun v => G x v - μ v) := by
      filter_upwards [ha] with v hv
      change (∫ y, k y * f x y v) = kineticConv1D φ ℓ F x v - μ v
      rw [ne_conv_change]
      exact (ne_average_sub (f := fun y => F (x - y) v)
        (c := μ v) hmass hv).symm
    have hnm : Measurable (fun y => normHbeta μ b (f x y)) :=
      ne_hnorm_measurable hμ (hfm x)
    have hdom (y : ℝ) : k y * normHbeta μ b (f x y) ≤ k y * V :=
      mul_le_mul_of_nonneg_left (hc (x - y)) (hkn y)
    have hint : Integrable (fun y => k y * normHbeta μ b (f x y)) := by
      apply (hki.mul_const V).mono' (hkm.mul hnm).aestronglyMeasurable
      filter_upwards with y
      change ‖k y * normHbeta μ b (f x y)‖ ≤ k y * V
      have hn' : 0 ≤ normHbeta μ b (f x y) := Real.sqrt_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (hkn y) hn')]
      exact hdom y
    refine ⟨ha.and he, ne_integrable_congr he hi', ?_⟩
    rw [← ne_norm_congr he]
    exact hn.trans ((integral_mono hint (hki.mul_const V) hdom).trans
      (by rw [integral_mul_const, hmass, one_mul]))
  let g := fun x z y v => F (x - y) v - F (z - y) v
  have hgm (x z : ℝ) : Measurable (Function.uncurry (g x z)) :=
    (hshift x).sub (hshift z)
  have hpair (x z : ℝ) :
      Integrable (fun v => Real.exp (2 * b * ‖v‖ ^ 2) *
        (G x v - G z v) ^ 2 / μ v) ∧
      normHbeta μ b (fun v => G x v - G z v) ≤
        ∫ y, k y * normHbeta μ b (g x z y) := by
    obtain ⟨_, hi', hn⟩ := ne_minkowski hμ hμp hkm hkn hmass (hgm x z)
      (fun y => hij (x - y) (z - y)) (fun y => hp (x - y) (z - y))
    have he : (fun v => ∫ y, k y * g x z y v) =ᵐ[volume]
        (fun v => G x v - G z v) := by
      filter_upwards [(hcenter x).1, (hcenter z).1] with v hx hz
      have he' : (fun y => k y * g x z y v) =
          (fun y => k y * f x y v) - (fun y => k y * f z y v) := by
        funext y
        simp only [Pi.sub_apply, f, g]
        ring
      rw [he']
      change (∫ y, k y * f x y v - k y * f z y v) = G x v - G z v
      rw [integral_sub hx.1 hz.1, hx.2, hz.2]
      ring
    exact ⟨ne_integrable_congr he hi', (ne_norm_congr he).ge.trans hn⟩
  have hnorm (x : ℝ) : |normHbeta μ b (fun v => G x v - μ v)| ≤ V := by
    have hn : 0 ≤ normHbeta μ b (fun v => G x v - μ v) := Real.sqrt_nonneg _
    rw [abs_of_nonneg hn]
    exact (hcenter x).2.2
  have hGm : Measurable (Function.uncurry (fun x v => G x v - μ v)) :=
    (ne_kinetic_measurable hφ ℓ hF).sub (hμ.comp measurable_snd)
  obtain ⟨hfin, hsup⟩ := ne_linf_bound hV hnorm
    (ne_hnorm_measurable (b := b) hμ hGm)
  have hgi (x z : ℝ) : Integrable (fun y => k y * normHbeta μ b (g x z y)) := by
    have hnm : Measurable (fun y => normHbeta μ b (g x z y)) :=
      ne_hnorm_measurable hμ (hgm x z)
    apply (hki.mul_const V).mono' (hkm.mul hnm).aestronglyMeasurable
    filter_upwards with y
    change ‖k y * normHbeta μ b (g x z y)‖ ≤ k y * V
    have hn : 0 ≤ normHbeta μ b (g x z y) := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (mul_nonneg (hkn y) hn)]
    exact mul_le_mul_of_nonneg_left (hp (x - y) (z - y)) (hkn y)
  have htv' : kineticTV μ b G Set.univ ≤ ENNReal.ofReal V := by
    unfold kineticTV
    refine iSup_le fun n => iSup_le fun p => iSup_le fun hmono => iSup_le fun _ => ?_
    have hsum : (∑ i : Fin n, normHbeta μ b
        (fun v => G (p i.succ) v - G (p i.castSucc) v)) ≤ V := by
      calc
        _ ≤ ∑ i : Fin n, ∫ y, k y *
            normHbeta μ b (g (p i.succ) (p i.castSucc) y) :=
          Finset.sum_le_sum fun i _ => (hpair _ _).2
        _ = ∫ y, ∑ i : Fin n, k y *
            normHbeta μ b (g (p i.succ) (p i.castSucc) y) := by
          rw [integral_finsetSum _ (fun i _ => hgi (p i.succ) (p i.castSucc))]
        _ ≤ ∫ y, k y * V := by
          refine integral_mono ?_ (hki.mul_const V) ?_
          · exact integrable_finsetSum _ (fun i _ => hgi (p i.succ) (p i.castSucc))
          · intro y
            change (∑ i : Fin n, k y *
              normHbeta μ b (g (p i.succ) (p i.castSucc) y)) ≤ k y * V
            rw [← Finset.mul_sum]
            apply mul_le_mul_of_nonneg_left _ (hkn y)
            exact ne_partition_bound htv n (fun i => p i - y)
              (fun i j hij => by linarith [hmono hij])
        _ = V := by rw [integral_mul_const, hmass, one_mul]
    have hn (i : Fin n) (_ : i ∈ Finset.univ) :
        0 ≤ normHbeta μ b (fun v => G (p i.succ) v - G (p i.castSucc) v) :=
      Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg hn]
    exact ENNReal.ofReal_le_ofReal hsum
  have htvfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htv'
  have htvle : (kineticTV μ b G Set.univ).toReal ≤ V :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top htv').trans
      (ENNReal.toReal_ofReal hV).le
  refine ⟨fun x => (hcenter x).2.1, fun x z => (hpair x z).1, hfin, htvfin, ?_⟩
  change (eLpNorm (fun x => normHbeta μ b (fun v => G x v - μ v))
    ⊤ volume).toReal + (kineticTV μ b G Set.univ).toReal ≤ 2 * d
  exact (add_le_add hsup htvle).trans (by linarith)

private lemma ne_sqrt_maxwellian_weight {U : EulerState} (hU : U.IsPhysical)
    (β : ℝ) (v : Vel) :
    Real.sqrt (localMaxwellian U v) *
        weightQ (1 / (4 * U.temp) + β) U.bulkVel v =
      Real.sqrt (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) *
        weightQ β U.bulkVel v := by
  have ht := EulerState.temp_pos hU
  have hr := hU.1
  have ha : 0 ≤ U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) := by
    positivity
  have hexp (a : ℝ) : Real.sqrt (Real.exp a) = Real.exp (a / 2) := by
    have he : Real.exp a = (Real.exp (a / 2)) ^ 2 := by
      rw [pow_two, ← Real.exp_add, add_halves]
    rw [he, Real.sqrt_sq (Real.exp_pos _).le]
  unfold localMaxwellian weightQ
  rw [Real.sqrt_mul ha, hexp, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  <;> ring

private lemma ne_prepared_weight {U : EulerState} (hU : U.IsPhysical)
    {β β₁ : ℝ} (hβ : 0 < β) (hβ₁ : β < β₁) :
    ∃ D > 0, ∀ v : Vel,
      weightQ (1 / (4 * U.temp) + β) U.bulkVel v ≤
        D * (Real.exp (β₁ * ‖v‖ ^ 2) / Real.sqrt (localMaxwellian U v)) := by
  obtain ⟨_, _, C, hC, hc⟩ :=
    weightQ_equiv_unshifted (ubar := U.bulkVel)
      (show 0 < β / 2 by positivity) (show β / 2 < β by linarith) hβ₁
  let a := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have ht := EulerState.temp_pos hU
  have hr := hU.1
  have ha : 0 < a := by unfold a; positivity
  refine ⟨Real.sqrt a * C, by positivity, fun v => ?_⟩
  have hm := Real.sqrt_pos.2 (localMaxwellian_pos hU v)
  rw [← mul_div_assoc, le_div_iff₀ hm, mul_comm _ (Real.sqrt _),
    ne_sqrt_maxwellian_weight hU]
  change Real.sqrt a * weightQ β U.bulkVel v ≤
    Real.sqrt a * C * weightQ0 β₁ v
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc v).2 (Real.sqrt_nonneg _)

private lemma ne_exterior {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ Λmin : ℝ, ∃ Bmax > 0, ∀ {Λ ε R B : ℝ},
      Λmin ≤ Λ → 0 < ε → ε ≤ 1 → 0 < R → 0 ≤ B → B ≤ Bmax →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        (∀ T > 0, IsMildSolOn ε 0 T F) →
        (∀ x, R < |x| → ∀ v, F 0 x v = localMaxwellian U v) →
        (∀ t ≥ 0, ne_GBall U q B F t) →
        ∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
          Real.exp (extConeWeight (nuLowerConst U / 2) R Λ t p.1 / ε) *
            weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ 2 * B := by
  obtain ⟨Λ₀, _, Bmax, hBmax, hdec⟩ := lem_ext_decay hU hq1 hq2
  refine ⟨Λ₀ + |U.bulkVel|, Bmax, hBmax, ?_⟩
  intro Λ ε R B hΛ hε hε1 hR hB hB' F hm hs hfar hgauss
  let A := fun t x v => F t x v - localMaxwellian U v
  have ham : Measurable (fun p : ℝ × ℝ × Vel => A p.1 p.2.1 p.2.2) :=
    hm.sub ((ne_maxwellian_measurable U).comp measurable_snd.snd)
  have he : (fun t x v => localMaxwellian U v + A t x v) = F := by
    funext t x v
    unfold A
    ring
  have has : ∀ T > 0, IsMildSolOn ε 0 T
      (fun t x v => localMaxwellian U v + A t x v) := by
    rw [he]
    exact hs
  have hai : ∀ᵐ p : ℝ × Vel, R < |p.1| → A 0 p.1 p.2 = 0 := by
    filter_upwards with p hp
    exact sub_eq_zero.mpr (hfar p.1 hp p.2)
  have hh := hdec hΛ hε hε1 hR hB hB' ham has hai hgauss
  intro t ht
  filter_upwards [hh t ht] with p hp
  exact hp.1.trans hp.2

private lemma ne_data_mono {μ : Vel → ℝ} {b d d' : ℝ}
    {F : ℝ → Vel → ℝ} (h : HasSmallKineticData μ b F d) (hle : d ≤ d') :
    HasSmallKineticData μ b F d' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hle⟩

private lemma ne_initial_package {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {F : ℝ → Vel → ℝ} {R ℓ q b d : ℝ}
    (hR : 0 < R) (hℓ : 0 ≤ ℓ) (hd : 0 ≤ d)
    (hm : Measurable (Function.uncurry F))
    (he : ∀ x, IsTransverselyEven (F x))
    (hn : ∀ x v, 0 ≤ F x v)
    (hfar : ∀ x, R < |x| → ∀ v, F x v = localMaxwellian U v)
    (hdata : HasSmallKineticData (localMaxwellian U) b F d)
    (hgauss : ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F p.1 p.2 - localMaxwellian U p.2| ≤ d) :
    let G := if ℓ = 0 then F else kineticConv1D φ ℓ F
    Measurable (Function.uncurry G) ∧
    (∀ x, IsTransverselyEven (G x)) ∧
    (∀ x v, 0 ≤ G x v) ∧
    (∀ x, R + ℓ < |x| → ∀ v, G x v = localMaxwellian U v) ∧
    HasSmallKineticData (localMaxwellian U) b G (2 * d) ∧
    (∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |G p.1 p.2 - localMaxwellian U p.2| ≤ d) := by
  by_cases hz : ℓ = 0
  · subst ℓ
    simp only [if_true, add_zero]
    exact ⟨hm, he, hn, hfar, ne_data_mono hdata (by linarith), hgauss⟩
  · have hp := lt_of_le_of_ne hℓ (Ne.symm hz)
    simp only [if_neg hz]
    exact ⟨ne_kinetic_measurable hφ ℓ hm, ne_kinetic_even he,
      ne_kinetic_nonneg hφ hp hn, ne_kinetic_far hφ hp hfar,
      ne_kinetic_data hU hφ hp hR hm hfar hdata,
      ne_kinetic_gauss hφ hp hd hm (ne_maxwellian_measurable U) hgauss⟩

/-- **Theorem 1.5(i) (Exterior decay and non-equilibrium Gaussian upgrade).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δ0, Λ, C` may depend on `ck`).
Covers all three regimes of v2:
(1) Case (a) prepared Maxwellian data (`ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (b) general non-equilibrium data (`ℓ ∈ [0, 1]`), and
(3) Case (a) exact unmollified Maxwellian data (`ℓ = 0`) directly from `HasSmallBV Ubar U0 δ0`. -/
theorem thm_kinetic_bridge_part1 {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp)))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    let κ := nuLowerConst Ubar / 2
    ∃ δ0 > 0, ∃ Λ > |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK, ∃ C > 0,
      (∀ {U0 : ℝ → EulerState} {R ε ℓ T : ℝ},
        0 < R → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 → 0 < T →
        (∀ x, R < |x| → U0 x = Ubar) →
        HasSmallBV Ubar U0 δ0 →
        let F := ck.boltzPrepared ε ℓ U0
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
            weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
      (∀ {F0 : ℝ → Vel → ℝ} {R ε ℓ T : ℝ},
        0 < R → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 → 0 < T →
        Measurable (Function.uncurry F0) →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
        HasSmallKineticData μ (3 * ϱ / 2) F0 δ0 →
        (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ δ0) →
        let F0ℓ := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
        let F := ck.boltzNonEq ε F0ℓ
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
            weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
      (∀ {U0 : ℝ → EulerState} {R ε T : ℝ},
        0 < R → 0 < ε → ε ≤ 1 → 0 < T →
        (∀ x, R < |x| → U0 x = Ubar) →
        HasSmallBV Ubar U0 δ0 →
        let F := ck.boltzNonEq ε (fun x v => localMaxwellian (U0 x) v)
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          Real.exp (extConeWeight κ R Λ t p.1 / ε) *
            weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ C * δ0) := by
  let μ := localMaxwellian Ubar
  let a := 1 / (4 * Ubar.temp)
  let q := a + β
  let κ := nuLowerConst Ubar / 2
  have ht := EulerState.temp_pos hU
  have hβa : β < a := lt_of_lt_of_le hβ2 (min_le_right _ _)
  have hq1 : 1 / (4 * Ubar.temp) < q := lt_add_of_pos_right _ hβ1
  have ha : 1 / (2 * Ubar.temp) = a + a := by
    unfold a
    field_simp
    <;> ring
  have hq2 : q < 1 / (2 * Ubar.temp) := by
    rw [ha]
    unfold q
    linarith
  let β₁ := (β + a) / 2
  have hβ₁ : β < β₁ := by unfold β₁; linarith
  have hβ₁p := hβ1.trans hβ₁
  have hβ₁a : β₁ < 1 / (4 * Ubar.temp) := by
    change β₁ < a
    unfold β₁
    linarith
  obtain ⟨D, hD, hweight⟩ := ne_prepared_weight hU hβ1 hβ₁
  obtain ⟨Λmin, Bmax, hBmax, hext⟩ := ne_exterior hU hq1 hq2
  obtain ⟨dstar, hdstar, Cstar, hCstar, hprop⟩ :=
    prop_noneq_gauss hU hφ hℓ0 hℓ01 hϱ hϱ4 hq1 hq2 ck
  obtain ⟨δM, hδM, CM, hCM, hmaxw⟩ :=
    maxwellian_smallBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  have hprep := (ck.hδCK_prepared hβ₁p hβ₁a).1
  have hCprep := ck.hCβ1_prepared hβ₁p hβ₁a
  have hck := ck.hδCK
  let P := D * ck.Cβ1_prepared β₁
  let Q := 3 * Cstar
  let K := max P Q
  have hP : 0 < P := mul_pos hD hCprep
  have hQ : 0 < Q := by unfold Q; positivity
  have hK : 0 < K := lt_of_lt_of_le hP (le_max_left _ _)
  let CM1 := max 1 CM
  have hCM1 : 1 ≤ CM1 := le_max_left _ _
  have hCM1p : 0 < CM1 := lt_of_lt_of_le zero_lt_one hCM1
  let δ0_base := min (ck.δCK_prepared β₁)
    (min (ck.δCK / 2) (min (dstar / 2) (Bmax / K)))
  have hd0_base : 0 < δ0_base := by unfold δ0_base; positivity
  let δ0 := min δ0_base (min δM (δ0_base / CM1))
  have hd0 : 0 < δ0 := by unfold δ0; positivity
  have hd0_le_base : δ0 ≤ δ0_base := min_le_left _ _
  have hd0_le_δM : δ0 ≤ δM := (min_le_right _ _).trans (min_le_left _ _)
  have hCM_δ0 : CM1 * δ0 ≤ δ0_base := by
    rw [mul_comm]
    exact (le_div_iff₀ hCM1p).mp ((min_le_right _ _).trans (min_le_right _ _))
  have hdprep : δ0 ≤ ck.δCK_prepared β₁ := hd0_le_base.trans (min_le_left _ _)
  have hdrest : δ0_base ≤ min (ck.δCK / 2) (min (dstar / 2) (Bmax / K)) :=
    min_le_right _ _
  have hdck_base : 2 * δ0_base ≤ ck.δCK := by
    linarith [hdrest.trans (min_le_left _ _)]
  have hdrest' := hdrest.trans (min_le_right _ _)
  have hdstar_base : 2 * δ0_base ≤ dstar := by
    linarith [hdrest'.trans (min_le_left _ _)]
  have hdB_base : K * δ0_base ≤ Bmax := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hdrest'.trans (min_le_right _ _))
  let Λe := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
  let Λ := max Λmin Λe + 1
  have hΛ : Λmin ≤ Λ := by
    unfold Λ
    linarith [le_max_left Λmin Λe]
  have hΛe : Λe < Λ := by
    unfold Λ
    linarith [le_max_right Λmin Λe]
  have hcase_b : ∀ {F0 : ℝ → Vel → ℝ} {R ε ℓ T d : ℝ},
      0 < R → 0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 → 0 < T → 0 < d → d ≤ δ0_base →
      Measurable (Function.uncurry F0) →
      (∀ x, IsTransverselyEven (F0 x)) →
      (∀ x v, 0 ≤ F0 x v) →
      (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
      HasSmallKineticData μ (3 * ϱ / 2) F0 d →
      (∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ d) →
      let F0ℓ := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
      let F := ck.boltzNonEq ε F0ℓ
      ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
        Real.exp (extConeWeight κ (R + ℓ) Λ t p.1 / ε) *
          weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ 2 * K * d := by
    intro F0 R ε ℓ T d hR hε hε1 hℓ hℓ1 hT hd hdb hm he hn hfar hdata hg
    let G := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
    let F := ck.boltzNonEq ε G
    obtain ⟨hgm, hge, hgn, hgfar, hgdata, hgb⟩ :=
      ne_initial_package hU hφ hR hℓ hd.le hm he hn hfar hdata hg
    have h2 : 0 ≤ 2 * d := by positivity
    obtain ⟨hfm, hsol, hzero, _, _⟩ :=
      ck.thm2_1_mild hε hε1 h2 (by linarith) hgm hge hgn hgdata
    have hgbound := (hprop hε hε1 h2 (by linarith) hd.le
      (by linarith) hgm hge hgn hgdata hgb).1
    have hfar' (x : ℝ) (hx : R + ℓ < |x|) (v : Vel) : F 0 x v = μ v :=
      (hzero x v).trans (hgfar x hx v)
    have hG (t : ℝ) (htt : 0 ≤ t) : ne_GBall Ubar q (K * d) F t := by
      filter_upwards [hgbound t htt] with p hp
      exact hp.trans (calc
        Cstar * (d + 2 * d) = Q * d := by unfold Q; ring
        _ ≤ K * d := mul_le_mul_of_nonneg_right (le_max_right _ _) hd.le)
    have hh := hext hΛ hε hε1 (add_pos_of_pos_of_nonneg hR hℓ)
      (mul_nonneg hK.le hd.le) ((mul_le_mul_of_nonneg_left hdb hK.le).trans hdB_base)
      hfm hsol hfar' hG
    rw [← mul_assoc (2 : ℝ) K d] at hh
    exact fun t htt => hh t htt.1
  refine ⟨δ0, hd0, Λ, hΛe, 2 * K * CM1, by positivity, ?_, ?_, ?_⟩
  · intro U0 R ε ℓ T hR hε hε1 hℓ hℓ1 hT hfar hdata
    let F := ck.boltzPrepared ε ℓ U0
    have hℓp := lt_of_lt_of_le (mul_pos hℓ0 hε) hℓ
    have hdata' : HasSmallBV Ubar U0 (ck.δCK_prepared β₁) :=
      ⟨hdata.1, hdata.2.1, hdata.2.2.trans hdprep⟩
    obtain ⟨hm, _, hinit, _, hg, _⟩ :=
      ck.thm10_3_prepared hβ₁p hβ₁a hε hε1 hℓ hℓ1 hdata' hT
    have hs (S : ℝ) (hS : 0 < S) : IsMildSolOn ε 0 S F :=
      (ck.thm10_3_prepared hβ₁p hβ₁a hε hε1 hℓ hℓ1 hdata' hS).2.1
    have hfar' (x : ℝ) (hx : R + ℓ < |x|) (v : Vel) : F 0 x v = μ v := by
      unfold F μ
      rw [hinit, ne_euler_far hφ hℓp hfar hx]
    have hG (t : ℝ) (htt : 0 ≤ t) : ne_GBall Ubar q (K * δ0) F t := by
      filter_upwards [hg t htt] with p hp
      calc
        _ ≤ (D * (Real.exp (β₁ * ‖p.2‖ ^ 2) / Real.sqrt (μ p.2))) *
            |F t p.1 p.2 - μ p.2| :=
          mul_le_mul_of_nonneg_right (hweight p.2) (abs_nonneg _)
        _ ≤ D * (ck.Cβ1_prepared β₁ * smallBVNorm Ubar U0) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hp hD.le
        _ = P * smallBVNorm Ubar U0 := (mul_assoc _ _ _).symm
        _ ≤ P * δ0 := mul_le_mul_of_nonneg_left hdata.2.2 hP.le
        _ ≤ K * δ0 := mul_le_mul_of_nonneg_right (le_max_left _ _) hd0.le
    have hh := hext hΛ hε hε1 (add_pos hR hℓp)
      (mul_nonneg hK.le hd0.le) ((mul_le_mul_of_nonneg_left hd0_le_base hK.le).trans hdB_base)
      hm hs hfar' hG
    intro _ t htt
    filter_upwards [hh t htt.1] with p hp
    exact hp.trans (by nlinarith [mul_pos hK hd0, hCM1])
  · intro F0 R ε ℓ T hR hε hε1 hℓ hℓ1 hT hm he hn hfar hdata hg
    have hh := hcase_b hR hε hε1 hℓ hℓ1 hT hd0 hd0_le_base hm he hn hfar hdata hg
    intro _ _ t htt
    filter_upwards [hh t htt] with p hp
    exact hp.trans (by nlinarith [mul_pos hK hd0, hCM1])
  · intro U0 R ε T hR hε hε1 hT hfar hBV
    obtain ⟨hFm, hev, hnn, hKdata, hgauss⟩ := hmaxw hd0.le hd0_le_δM hBV
    have hfarF : ∀ x, R < |x| → ∀ v, localMaxwellian (U0 x) v = μ v := fun x hx v => by
      rw [hfar x hx]
    have hCMle : CM * δ0 ≤ CM1 * δ0 := mul_le_mul_of_nonneg_right (le_max_right _ _) hd0.le
    have hh := hcase_b hR hε hε1 le_rfl zero_le_one hT (mul_pos hCM1p hd0) hCM_δ0
      hFm hev hnn hfarF (ne_data_mono hKdata hCMle)
      (Filter.Eventually.of_forall fun p => (hgauss p.1 p.2).trans hCMle)
    intro _ t htt
    filter_upwards [hh t htt] with p hp
    simpa only [add_zero, if_true, mul_assoc] using hp

end HardSphereEuler
