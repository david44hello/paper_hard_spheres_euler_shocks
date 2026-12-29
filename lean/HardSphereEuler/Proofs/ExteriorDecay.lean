-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Proofs.MildEquivAndVUnique

/-!
# Section 3.1: Pointwise Gaussian Exterior Decay (Lemma 3.1) and Interior-Cone Localization (Corollary 3.2)

- `lem_ext_decay` (Lemma 3.1): Non-circular frozen-$A$ contraction in
  $X_{\Psi, \gamma}([0, T])$ + cone-split closure $\implies$
  $\sup_{t \ge 0} \|e^{\Psi(t, \cdot)/\varepsilon} w_{q,\bar u} A(t)\|_{L^\infty} \le 2 B_0$.
- `cor_int_cone` (Corollary 3.2): Interior-cone exponential localization for the
  difference of two mild solutions whose initial data agree on $[-M_0, M_0]$ $\implies$
  $\sup_{t \in [0, T]} \|e^{\Phi(t, \cdot)/\varepsilon} w_{q,\bar u}(F_1(t) - F_2(t))\|_{L^\infty} \le 4 B_0$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

private abbrev KineticField := ℝ → ℝ → Vel → ℝ

private def JointMeas (f : KineticField) : Prop :=
  Measurable (fun p : ℝ × ℝ × Vel => f p.1 p.2.1 p.2.2)

private noncomputable def collisionSource (μ f : Vel → ℝ) (v : Vel) : ℝ :=
  linearK μ f v + boltzmannQ f f v

private noncomputable def cappedCone (κ L N : ℝ) (φ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  κ * max (min (φ x) N - L * t) 0

private def SliceBound (q ε T M : ℝ) (ψ : ℝ → ℝ → ℝ)
    (f g : KineticField) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
    Real.exp (ψ t p.1 / ε) * (weightQ0 q p.2 * |f t p.1 p.2 - g t p.1 p.2|) ≤ M

private def PairBound (q T B : ℝ) (f g : KineticField) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
    weightQ0 q p.2 * (|f t p.1 p.2| + |g t p.1 p.2|) ≤ B

private lemma weight_zero_pos (q : ℝ) (v : Vel) : 0 < weightQ0 q v :=
  Real.exp_pos _

private lemma weight_shift_pos (q u : ℝ) (v : Vel) : 0 < weightQ q u v :=
  Real.exp_pos _

private lemma weight_zero_one_le {q : ℝ} (hq : 0 ≤ q) (v : Vel) :
    1 ≤ weightQ0 q v := by
  unfold weightQ0
  exact Real.one_le_exp_iff.mpr (mul_nonneg hq (sq_nonneg _))

private lemma abs_diff_bound {w a b B : ℝ} (hw : 0 ≤ w)
    (h : w * (|a| + |b|) ≤ B) : w * |a - b| ≤ B := by
  exact (mul_le_mul_of_nonneg_left (abs_sub a b) hw).trans h

private lemma left_pair_bound {w a b B : ℝ} (hw : 0 ≤ w)
    (h : w * (|a| + |b|) ≤ B) : w * |a| ≤ B := by
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (abs_nonneg b)) hw).trans h

private lemma right_pair_bound {w a b B : ℝ} (hw : 0 ≤ w)
    (h : w * (|a| + |b|) ≤ B) : w * |b| ≤ B := by
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg a)) hw).trans h

private lemma ext_weight_compare {κ R L Λ u t : ℝ} (hκ : 0 ≤ κ)
    (hΛ : L + |u| ≤ Λ) (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ extConeWeight κ R Λ t x ∧
    extConeWeight κ R Λ t x ≤ extConeWeightBoosted κ R L u t x := by
  unfold extConeWeight extConeWeightBoosted
  constructor
  · exact mul_nonneg hκ (le_max_right _ _)
  · apply mul_le_mul_of_nonneg_left _ hκ
    apply max_le_max _ le_rfl
    have hx := abs_add_le (x - u * t) (u * t)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg ht] at hx
    linarith [mul_le_mul_of_nonneg_right hΛ ht]

private lemma int_weight_compare {κ R L Λ u t : ℝ} (hκ : 0 ≤ κ)
    (hΛ : L + |u| ≤ Λ) (ht : 0 ≤ t) (x : ℝ) :
    0 ≤ intConeWeight κ R Λ t x ∧
    intConeWeight κ R Λ t x ≤ intConeWeightBoosted κ R L u t x := by
  unfold intConeWeight intConeWeightBoosted
  constructor
  · exact mul_nonneg hκ (le_max_right _ _)
  · apply mul_le_mul_of_nonneg_left _ hκ
    apply max_le_max _ le_rfl
    have hx := abs_sub x (u * t)
    rw [abs_mul, abs_of_nonneg ht] at hx
    linarith [mul_le_mul_of_nonneg_right hΛ ht]

private lemma exp_weight_compare {a b ε w z : ℝ} (hab : a ≤ b)
    (hε : 0 < ε) (hw : 0 ≤ w) :
    Real.exp (a / ε) * w * |z| ≤ Real.exp (b / ε) * w * |z| := by
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hab hε.le)) hw)
    (abs_nonneg _)

private lemma cap_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (L N : ℝ)
    (φ : ℝ → ℝ) (t x : ℝ) :
    0 ≤ cappedCone κ L N φ t x :=
  mul_nonneg hκ (le_max_right _ _)

private lemma cap_upper {κ L N t : ℝ} (hκ : 0 ≤ κ) (hL : 0 ≤ L)
    (hN : 0 ≤ N) (ht : 0 ≤ t) (φ : ℝ → ℝ) (x : ℝ) :
    cappedCone κ L N φ t x ≤ κ * N := by
  unfold cappedCone
  apply mul_le_mul_of_nonneg_left _ hκ
  exact max_le (by linarith [min_le_right (φ x) N, mul_nonneg hL ht]) hN

private lemma cap_initial_zero {κ L N : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hx : φ x ≤ 0) : cappedCone κ L N φ 0 x = 0 := by
  have h : min (φ x) N ≤ 0 := (min_le_left _ _).trans hx
  simp [cappedCone, max_eq_right h]

private lemma cap_measurable {κ L N : ℝ} {φ : ℝ → ℝ} (hφ : Measurable φ) :
    Measurable (fun p : ℝ × ℝ => cappedCone κ L N φ p.1 p.2) := by
  unfold cappedCone
  exact measurable_const.mul
    ((((hφ.comp measurable_snd).min measurable_const).sub
      (measurable_const.mul measurable_fst)).max measurable_const)

private lemma min_profile_bound {φ : ℝ → ℝ}
    (hφ : ∀ x y, φ x - φ y ≤ |x - y|) (N x y : ℝ) :
    min (φ x) N - min (φ y) N ≤ |x - y| := by
  rcases le_total (φ y) N with h | h
  · rw [min_eq_left h]
    linarith [min_le_left (φ x) N, hφ x y]
  · rw [min_eq_right h]
    linarith [min_le_right (φ x) N, abs_nonneg (x - y)]

private lemma cap_drift {κ L N t s x : ℝ} {φ : ℝ → ℝ}
    (hκ : 0 < κ) (hφ : ∀ x y, φ x - φ y ≤ |x - y|)
    (hst : s ≤ t) (hx : 0 < cappedCone κ L N φ t x) (v : Vel) :
    cappedCone κ L N φ t x -
      cappedCone κ L N φ s (x - (t - s) * v 0) ≤
        κ * (|v 0| - L) * (t - s) := by
  have hp : 0 < max (min (φ x) N - L * t) 0 :=
    pos_of_mul_pos_right hx hκ.le
  have hp' : 0 < min (φ x) N - L * t := by
    by_contra! hn
    rw [max_eq_right hn] at hp
    exact lt_irrefl _ hp
  have h := min_profile_bound hφ N x (x - (t - s) * v 0)
  rw [sub_sub_cancel, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)] at h
  unfold cappedCone
  rw [max_eq_left hp'.le, ← mul_sub, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hκ.le
  linarith [le_max_left (min (φ (x - (t - s) * v 0)) N - L * s) 0]

private lemma br_one_le (v : Vel) : 1 ≤ velBracket v := by
  unfold velBracket
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 by
    linarith [sq_nonneg ‖v‖])
  simpa using h

private lemma nu_positive {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) (v : Vel) :
    0 < collFreq (localMaxwellian U) v := by
  exact lt_of_lt_of_le
    (mul_pos (nuLowerConst_pos hU) (lt_of_lt_of_le zero_lt_one (br_one_le v)))
    (lem_nu_bounds hU h0 v).1

private lemma nu_drift_bound {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) (v : Vel) :
    nuLowerConst U / 2 * |v 0| ≤ collFreq (localMaxwellian U) v / 2 := by
  have h := (lem_nu_bounds_boosted hU v).2.2
  rw [h0, abs_zero, add_zero, mul_one, ← div_eq_inv_mul] at h
  have hh := (le_div_iff₀ (nuLowerConst_pos hU)).mp h
  linarith

private lemma cap_damping {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {L N t s x : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ x y, φ x - φ y ≤ |x - y|) (hst : s ≤ t)
    (hx : 0 < cappedCone (nuLowerConst U / 2) L N φ t x) (v : Vel) :
    let κ := nuLowerConst U / 2
    let ν := collFreq (localMaxwellian U) v
    cappedCone κ L N φ t x - cappedCone κ L N φ s (x - (t - s) * v 0)
      ≤ (ν - (ν / 2 + κ * L)) * (t - s) := by
  dsimp only
  refine (cap_drift (div_pos (nuLowerConst_pos hU) (by norm_num))
    hφ hst hx v).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hst)
  linarith [nu_drift_bound hU h0 v]

private noncomputable def coneRestState (U : EulerState) : EulerState :=
  ⟨U.ρ, 0, 3 / 2 * U.ρ * U.temp⟩

private lemma coneRest_phys {U : EulerState} (hU : U.IsPhysical) :
    (coneRestState U).IsPhysical := by
  refine ⟨hU.1, ?_⟩
  change (0 : ℝ) ^ 2 < 2 * U.ρ * (3 / 2 * U.ρ * U.temp)
  rw [zero_pow (by decide : 2 ≠ 0)]
  have hρ := hU.1
  have hθ := EulerState.temp_pos hU
  positivity

private lemma coneRest_bulk (U : EulerState) : (coneRestState U).bulkVel = 0 := by
  simp [coneRestState, EulerState.bulkVel]

private lemma coneRest_temp {U : EulerState} (hU : U.IsPhysical) :
    (coneRestState U).temp = U.temp := by
  have hρ := hU.1.ne'
  change (2 * U.ρ * (3 / 2 * U.ρ * U.temp) - 0 ^ 2) / (3 * U.ρ ^ 2) = U.temp
  field_simp
  <;> ring

private lemma coneRest_nu {U : EulerState} (hU : U.IsPhysical) :
    nuLowerConst (coneRestState U) = nuLowerConst U := by
  unfold nuLowerConst
  rw [coneRest_temp hU]
  rfl

private lemma coneRest_maxwellian {U : EulerState} (hU : U.IsPhysical) (v : Vel) :
    localMaxwellian (coneRestState U) v =
      localMaxwellian U (v + U.bulkVel • e1) := by
  unfold localMaxwellian
  rw [coneRest_temp hU, coneRest_bulk, zero_smul, sub_zero, add_sub_cancel_right]
  rfl

private lemma measurable_maxwellian (U : EulerState) :
    Measurable (localMaxwellian U) := by
  unfold localMaxwellian
  fun_prop

private lemma measurable_weight_zero (q : ℝ) : Measurable (weightQ0 q) := by
  unfold weightQ0
  fun_prop

private lemma measurable_eval_tx {f : KineticField} (hf : JointMeas f) (t x : ℝ) :
    Measurable (f t x) := by
  have h₁ : Measurable (fun v : Vel => (x, v)) := measurable_prodMk_left
  have h₂ : Measurable (fun p : ℝ × Vel => (t, p)) := measurable_prodMk_left
  exact hf.comp (h₂.comp h₁)

private lemma measurable_fixed_time {f : KineticField} (hf : JointMeas f) (t : ℝ) :
    Measurable (fun p : ℝ × Vel => f t p.1 p.2) := by
  have h : Measurable (fun p : ℝ × Vel => (t, p)) := measurable_prodMk_left
  exact hf.comp h

private lemma joint_boost {f : KineticField} (hf : JointMeas f) (u : ℝ) :
    JointMeas (galileanBoost u f) := by
  unfold JointMeas at *
  have h : Measurable (fun p : ℝ × ℝ × Vel =>
      (p.1, p.2.1 + u * p.1, p.2.2 + u • e1)) := by
    fun_prop
  exact hf.comp h

private lemma joint_sub_maxwellian {f : KineticField} (hf : JointMeas f)
    (U : EulerState) : JointMeas (fun t x v => f t x v - localMaxwellian U v) := by
  unfold JointMeas at *
  exact hf.sub ((measurable_maxwellian U).comp measurable_snd.snd)

private lemma joint_zero : JointMeas (fun _ _ _ => 0) := by
  exact measurable_const

open MeasureTheory.Measure (ae_ae_comm ae_ae_of_ae_prod ae_prod_iff_ae_ae)

private lemma ae_exchange {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α → β → Prop} (hm : MeasurableSet {p : α × β | P p.1 p.2}) :
    (∀ᵐ a ∂μ, ∀ᵐ b ∂ν, P a b) ↔ (∀ᵐ b ∂ν, ∀ᵐ a ∂μ, P a b) := by
  exact ae_ae_comm hm

private lemma ae_shift_xv {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (a : Vel → ℝ) (ha : Measurable a) (b : Vel) :
    ∀ᵐ p : ℝ × Vel, P (p.1 + a p.2, p.2 + b) := by
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hgood : ∀ᵐ p : ℝ × Vel, p ∉ s := by
    rw [ae_iff]
    simpa using hz
  have hxv : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, (x, v) ∉ s :=
    ae_ae_of_ae_prod hgood
  have hvx : ∀ᵐ v : Vel, ∀ᵐ x : ℝ, (x, v) ∉ s :=
    (ae_exchange (P := fun x : ℝ => fun v : Vel => (x, v) ∉ s) hm.compl).mp hxv
  have hvx' : ∀ᵐ v : Vel, ∀ᵐ x : ℝ, (x + a v, v + b) ∉ s := by
    have hb : ∀ᵐ v : Vel, ∀ᵐ x : ℝ, (x, v + b) ∉ s :=
      (measurePreserving_add_right (volume : Measure Vel) b).quasiMeasurePreserving.ae hvx
    filter_upwards [hb] with v hv
    exact (measurePreserving_add_right (volume : Measure ℝ) (a v)).quasiMeasurePreserving.ae hv
  have hm' : MeasurableSet {p : ℝ × Vel | (p.1 + a p.2, p.2 + b) ∉ s} := by
    apply hm.compl.preimage
    exact (measurable_fst.add (ha.comp measurable_snd)).prodMk
      (measurable_snd.add measurable_const)
  have hxv' : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, (x + a v, v + b) ∉ s :=
    (ae_exchange (P := fun x : ℝ => fun v : Vel => (x + a v, v + b) ∉ s) hm').mpr hvx'
  have h' : ∀ᵐ p : ℝ × Vel, (p.1 + a p.2, p.2 + b) ∉ s :=
    (ae_prod_iff_ae_ae hm').mpr hxv'
  filter_upwards [h'] with p hp
  by_contra hn
  exact hp (hs hn)

private lemma ae_characteristic {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (r : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - r * p.2 0, p.2) := by
  have ha : Measurable (fun v : Vel => -(r * v 0)) := by fun_prop
  simpa only [add_zero, sub_eq_add_neg] using
    ae_shift_xv h (fun v => -(r * v 0)) ha 0

private lemma ae_characteristic_time {t : ℝ}
    {P : ℝ → ℝ → Vel → Prop}
    (hm : MeasurableSet {z : (ℝ × Vel) × ℝ |
      P z.2 (z.1.1 - (t - z.2) * z.1.2 0) z.1.2})
    (h : ∀ s ∈ Ioc 0 t, ∀ᵐ p : ℝ × Vel, P s p.1 p.2) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      P s (p.1 - (t - s) * p.2 0) p.2 := by
  apply (ae_exchange (P := fun p : ℝ × Vel => fun s : ℝ =>
    P s (p.1 - (t - s) * p.2 0) p.2) hm).mpr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact ae_characteristic (h s hs) (t - s)

private lemma boost_signed {ε T : ℝ} {F : KineticField}
    (h : IsSignedIntegralSolOn ε 0 T F) (u : ℝ) :
    IsSignedIntegralSolOn ε 0 T (galileanBoost u F) := by
  intro t ht
  have he : e1 0 = 1 := by simp [e1]
  have hs := ae_shift_xv (h t ht) (fun _ => u * t) measurable_const (u • e1)
  filter_upwards [hs] with p hp
  change F t (p.1 + u * t) (p.2 + u • e1) = _
  rw [hp]
  have hv : (p.2 + u • e1) 0 = p.2 0 + u := by
    simp [he]
  have hx (s : ℝ) :
      p.1 + u * t - (t - s) * (p.2 + u • e1) 0 =
        p.1 - (t - s) * p.2 0 + u * s := by
    rw [hv]
    ring
  rw [hx 0]
  congr 1
  congr 1
  apply intervalIntegral.integral_congr
  intro s _
  dsimp only
  rw [hx s]
  exact (boltzmannQ_velShift u
    (F s (p.1 - (t - s) * p.2 0 + u * s))
    (F s (p.1 - (t - s) * p.2 0 + u * s)) p.2).symm

private lemma boost_perturbation_signed {U : EulerState} (hU : U.IsPhysical)
    {ε T : ℝ} {f : KineticField}
    (h : IsSignedIntegralSolOn ε 0 T
      (fun t x v => localMaxwellian U v + f t x v)) :
    IsSignedIntegralSolOn ε 0 T
      (fun t x v => localMaxwellian (coneRestState U) v +
        galileanBoost U.bulkVel f t x v) := by
  have hb := boost_signed h U.bulkVel
  have he :
      (fun t x v => localMaxwellian (coneRestState U) v +
        galileanBoost U.bulkVel f t x v) =
      galileanBoost U.bulkVel (fun t x v => localMaxwellian U v + f t x v) := by
    funext t x v
    rw [coneRest_maxwellian hU]
    rfl
  rw [he]
  exact hb

private lemma boost_pair_bound {q u T B : ℝ} {f g : KineticField}
    (h : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * (|f t p.1 p.2| + |g t p.1 p.2|) ≤ B) :
    PairBound q T B (galileanBoost u f) (galileanBoost u g) := by
  intro t ht
  have h' := ae_shift_xv (h t ht) (fun _ => u * t) measurable_const (u • e1)
  filter_upwards [h'] with p hp
  unfold galileanBoost
  simpa only [weightQ_velShift_eq] using hp

private lemma boost_initial {u : ℝ} {f g : KineticField} {φ : ℝ → ℝ}
    (h : ∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2) :
    ∀ᵐ p : ℝ × Vel, 0 < φ p.1 →
      galileanBoost u f 0 p.1 p.2 = galileanBoost u g 0 p.1 p.2 := by
  have h' := ae_shift_xv h (fun _ => (0 : ℝ)) measurable_const (u • e1)
  simpa [galileanBoost] using h'

private lemma unboost_bound {κ L q u ε t M : ℝ} {f g : KineticField}
    {φ : ℝ → ℝ}
    (h : ∀ᵐ p : ℝ × Vel,
      Real.exp (κ * max (φ p.1 - L * t) 0 / ε) *
        (weightQ0 q p.2 *
          |galileanBoost u f t p.1 p.2 - galileanBoost u g t p.1 p.2|) ≤ M) :
    ∀ᵐ p : ℝ × Vel,
      Real.exp (κ * max (φ (p.1 - u * t) - L * t) 0 / ε) *
        weightQ q u p.2 * |f t p.1 p.2 - g t p.1 p.2| ≤ M := by
  have h' := ae_shift_xv h (fun _ => -(u * t)) measurable_const (-(u • e1))
  filter_upwards [h'] with p hp
  have hw : weightQ0 q (p.2 + -(u • e1)) = weightQ q u p.2 := by
    simp only [weightQ0, weightQ, sub_eq_add_neg]
  simp only [galileanBoost, hw, neg_add_cancel_right, add_neg_cancel_right] at hp
  simpa only [sub_eq_add_neg, mul_assoc] using hp

private lemma pair_exp_mild {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q ε T B : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    (hε : 0 < ε) (hT : 0 < T) (hB : 0 ≤ B)
    {f g : KineticField} (hf : JointMeas f) (hg : JointMeas g)
    (hsf : IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + f t x v))
    (hsg : IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + g t x v))
    (hb : PairBound q T B f g) :
    IsExpMildSolOn (localMaxwellian U) ε 0 T f ∧
    IsExpMildSolOn (localMaxwellian U) ε 0 T g := by
  constructor
  · apply (lem_mild_equiv hU h0 hq1 hq2 hε hT (g := f) hf ?_).mp hsf
    refine ⟨B, hB, ?_⟩
    intro t ht
    filter_upwards [hb t ht] with p hp
    exact left_pair_bound (weight_zero_pos q p.2).le hp
  · apply (lem_mild_equiv hU h0 hq1 hq2 hε hT (g := g) hg ?_).mp hsg
    refine ⟨B, hB, ?_⟩
    intro t ht
    filter_upwards [hb t ht] with p hp
    exact right_pair_bound (weight_zero_pos q p.2).le hp

private lemma measurable_integral_param {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] (m : Measure β) [SFinite m]
    (f : α → β → ℝ) (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ y, f x y ∂m) := by
  have hn : Measurable (fun x => ∫⁻ y, ‖f x y‖ₑ ∂m) := by
    apply Measurable.lintegral_prod_right
    exact hf.enorm
  have hp : Measurable (fun x => ∫⁻ y, ENNReal.ofReal (f x y) ∂m) := by
    apply Measurable.lintegral_prod_right
    exact hf.ennreal_ofReal
  have hneg : Measurable (fun x => ∫⁻ y, ENNReal.ofReal (-f x y) ∂m) := by
    apply Measurable.lintegral_prod_right
    exact hf.neg.ennreal_ofReal
  let s := {x : α | (∫⁻ y, ‖f x y‖ₑ ∂m) < ⊤}
  have hs : MeasurableSet s := measurableSet_lt hn measurable_const
  let G := fun x =>
    (∫⁻ y, ENNReal.ofReal (f x y) ∂m).toReal -
    (∫⁻ y, ENNReal.ofReal (-f x y) ∂m).toReal
  have hG : Measurable G := hp.ennreal_toReal.sub hneg.ennreal_toReal
  have he : (fun x => ∫ y, f x y ∂m) = s.indicator G := by
    funext x
    have hfx : Measurable (f x) :=
      hf.comp (show Measurable (fun y : β => (x, y)) from measurable_prodMk_left)
    by_cases hx : x ∈ s
    · have hi : Integrable (f x) m := ⟨hfx.aestronglyMeasurable, hx⟩
      rw [indicator_of_mem hx]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi
    · have hi : ¬ Integrable (f x) m := fun h => hx h.2
      simp [integral_undef hi, hx]
  rw [he]
  exact hG.indicator hs

private lemma measurable_collFreq_const {μ : Vel → ℝ} (hμ : Measurable μ) :
    Measurable (collFreq μ) := by
  unfold collFreq
  apply measurable_const.mul
  apply measurable_integral_param
  change Measurable (fun p : Vel × Vel => ‖p.1 - p.2‖ * μ p.2)
  exact (measurable_fst.sub measurable_snd).norm.mul (hμ.comp measurable_snd)

private lemma cone_measurable_abs {α : Type*} [MeasurableSpace α]
    {f : α → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) := by
  simpa only [Real.norm_eq_abs] using hf.norm

private lemma cone_measurable_inner {α : Type*} [MeasurableSpace α]
    {v w : α → Vel} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun x => inner ℝ (v x) (w x)) := by
  have hc : Continuous (fun p : Vel × Vel => inner ℝ p.1 p.2) := by
    fun_prop
  exact hc.measurable.comp (hv.prodMk hw)

private lemma measurable_post_param {α : Type*} [MeasurableSpace α]
    {v w σ : α → Vel} (hv : Measurable v) (hw : Measurable w) (hσ : Measurable σ) :
    Measurable (fun x => elasticPostVel (v x) (w x) (σ x)) ∧
    Measurable (fun x => elasticPostVelStar (v x) (w x) (σ x)) := by
  have hi : Measurable (fun x => inner ℝ (v x - w x) (σ x)) :=
    cone_measurable_inner (hv.sub hw) hσ
  have hs : Measurable (fun x => inner ℝ (v x - w x) (σ x) • σ x) :=
    continuous_smul.measurable.comp (hi.prodMk hσ)
  exact ⟨hv.sub hs, hw.add hs⟩

private lemma measurable_eval_param {α : Type*} [MeasurableSpace α]
    {f : KineticField} (hf : JointMeas f)
    {t x : α → ℝ} {v : α → Vel}
    (ht : Measurable t) (hx : Measurable x) (hv : Measurable v) :
    Measurable (fun a => f (t a) (x a) (v a)) := by
  unfold JointMeas at hf
  exact hf.comp (ht.prodMk (hx.prodMk hv))

private lemma measurable_collision_source {μ : Vel → ℝ} (hμ : Measurable μ)
    {f : KineticField} (hf : JointMeas f) :
    JointMeas (fun t x v => collisionSource μ (f t x) v) := by
  unfold JointMeas collisionSource linearK boltzmannQPlus boltzmannQ collFreq
  apply Measurable.add
  · apply Measurable.sub
    · apply measurable_const.mul
      apply measurable_const.mul
      apply measurable_integral_param
      apply measurable_integral_param
      let α := ((ℝ × ℝ × Vel) × Vel) × Vel
      let t : α → ℝ := fun p => p.1.1.1
      let x : α → ℝ := fun p => p.1.1.2.1
      let v : α → Vel := fun p => p.1.1.2.2
      let w : α → Vel := fun p => p.1.2
      let σ : α → Vel := fun p => p.2
      have ht : Measurable t := by unfold t; fun_prop
      have hx : Measurable x := by unfold x; fun_prop
      have hv : Measurable v := by unfold v; fun_prop
      have hw : Measurable w := by unfold w; fun_prop
      have hσ : Measurable σ := measurable_snd
      obtain ⟨hp, hp'⟩ := measurable_post_param hv hw hσ
      exact (cone_measurable_abs (cone_measurable_inner (hv.sub hw) hσ)).mul
        (((hμ.comp hp).mul (measurable_eval_param hf ht hx hp')).add
          ((measurable_eval_param hf ht hx hp).mul (hμ.comp hp')))
    · apply Measurable.mul
      · apply measurable_const.mul
        apply measurable_integral_param
        change Measurable (fun p : (ℝ × ℝ × Vel) × Vel =>
          ‖p.1.2.2 - p.2‖ * f p.1.1 p.1.2.1 p.2)
        exact (measurable_fst.snd.snd.sub measurable_snd).norm.mul
          (measurable_eval_param hf measurable_fst.fst measurable_fst.snd.fst measurable_snd)
      · exact hμ.comp measurable_snd.snd
  · apply measurable_const.mul
    apply measurable_integral_param
    apply measurable_integral_param
    let α := ((ℝ × ℝ × Vel) × Vel) × Vel
    let t : α → ℝ := fun p => p.1.1.1
    let x : α → ℝ := fun p => p.1.1.2.1
    let v : α → Vel := fun p => p.1.1.2.2
    let w : α → Vel := fun p => p.1.2
    let σ : α → Vel := fun p => p.2
    have ht : Measurable t := by unfold t; fun_prop
    have hx : Measurable x := by unfold x; fun_prop
    have hv : Measurable v := by unfold v; fun_prop
    have hw : Measurable w := by unfold w; fun_prop
    have hσ : Measurable σ := measurable_snd
    obtain ⟨hp, hp'⟩ := measurable_post_param hv hw hσ
    have hgain := (measurable_eval_param hf ht hx hp).mul
      (measurable_eval_param hf ht hx hp')
    have hloss := (measurable_eval_param hf ht hx hv).mul
      (measurable_eval_param hf ht hx hw)
    exact (cone_measurable_abs (cone_measurable_inner (hv.sub hw) hσ)).mul
      (((hgain.add hgain).sub hloss).sub hloss)

private lemma source_zero (μ : Vel → ℝ) (v : Vel) :
    collisionSource μ (fun _ => 0) v = 0 := by
  simp [collisionSource, linearK, boltzmannQPlus, boltzmannQ, collFreq]

private lemma ae_post_membership {s : Set Vel} (hm : MeasurableSet s)
    (hs : ∀ᵐ v : Vel, v ∈ s) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂sphereSurfaceMeasure 3,
      elasticPostVel v w σ ∈ s ∧ elasticPostVelStar v w σ ∈ s := by
  have hp : ∀ᵐ p : Vel × Vel, p.1 ∈ s ∧ p.2 ∈ s := by
    have hm' : MeasurableSet {p : Vel × Vel | p.1 ∈ s ∧ p.2 ∈ s} :=
      (hm.preimage measurable_fst).inter (hm.preimage measurable_snd)
    apply (ae_prod_iff_ae_ae hm').mpr
    filter_upwards [hs] with v hv
    filter_upwards [hs] with w hw
    exact ⟨hv, hw⟩
  let P := fun p : Vel × Vel => fun σ : Vel =>
    elasticPostVel p.1 p.2 σ ∈ s ∧ elasticPostVelStar p.1 p.2 σ ∈ s
  have hmP : MeasurableSet {z : (Vel × Vel) × Vel | P z.1 z.2} := by
    obtain ⟨ha, hb⟩ := measurable_post_param
      (show Measurable (fun z : (Vel × Vel) × Vel => z.1.1) from measurable_fst.fst)
      (show Measurable (fun z : (Vel × Vel) × Vel => z.1.2) from measurable_fst.snd)
      (show Measurable (fun z : (Vel × Vel) × Vel => z.2) from measurable_snd)
    exact (hm.preimage ha).inter (hm.preimage hb)
  have hpost : ∀ᵐ p : Vel × Vel, ∀ᵐ σ ∂sphereSurfaceMeasure 3, P p σ := by
    apply (ae_exchange hmP).mpr
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure] with σ hσ
    exact (measurePreserving_elasticCollisionEquiv σ hσ).quasiMeasurePreserving.ae hp
  exact ae_ae_of_ae_prod hpost

private lemma source_congr_ae {μ f g : Vel → ℝ} {s : Set Vel}
    (hm : MeasurableSet s) (hs : ∀ᵐ v : Vel, v ∈ s)
    (he : ∀ v ∈ s, f v = g v) :
    ∀ᵐ v : Vel, collisionSource μ f v = collisionSource μ g v := by
  filter_upwards [hs, ae_post_membership hm hs] with v hv hp
  have hc : collFreq f v = collFreq g v := by
    unfold collFreq
    congr 1
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    rw [he w hw]
  have hk : boltzmannQPlus μ f v = boltzmannQPlus μ g v := by
    unfold boltzmannQPlus
    congr 1
    apply integral_congr_ae
    filter_upwards [hp] with w hw
    apply integral_congr_ae
    filter_upwards [hw] with σ hσ
    rw [he _ hσ.1, he _ hσ.2]
  have hq : boltzmannQ f f v = boltzmannQ g g v := by
    unfold boltzmannQ
    congr 1
    apply integral_congr_ae
    filter_upwards [hp, hs] with w hw hws
    apply integral_congr_ae
    filter_upwards [hw] with σ hσ
    rw [he _ hσ.1, he _ hσ.2, he v hv, he w hws]
  simp only [collisionSource, linearK, hc, hk, hq]

private lemma gaussian_kernel_integrable {q : ℝ} (hq : 0 < q) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * (weightQ0 q w)⁻¹) := by
  let U : EulerState := ⟨1, 0, 3 / (4 * q)⟩
  have hU : U.IsPhysical := by
    constructor
    · exact zero_lt_one
    · change (0 : ℝ) ^ 2 < 2 * 1 * (3 / (4 * q))
      rw [zero_pow (by decide : 2 ≠ 0)]
      positivity
  have h0 : U.bulkVel = 0 := by simp [U, EulerState.bulkVel]
  have ht : U.temp = 1 / (2 * q) := by
    unfold EulerState.temp
    dsimp [U]
    field_simp
    <;> ring
  have hi : Integrable (fun w : Vel => ‖v - w‖ * localMaxwellian U w) := by
    by_contra hn
    have hp := nu_positive hU h0 v
    unfold collFreq at hp
    rw [integral_undef hn, mul_zero] at hp
    exact lt_irrefl _ hp
  let c := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by
    have hρ := hU.1
    have hθ := EulerState.temp_pos hU
    unfold c
    positivity
  have he (w : Vel) : localMaxwellian U w = c * (weightQ0 q w)⁻¹ := by
    unfold localMaxwellian weightQ0
    rw [h0, zero_smul, sub_zero, ← Real.exp_neg]
    have harg : -(‖w‖ ^ 2) / (2 * U.temp) = -(q * ‖w‖ ^ 2) := by
      rw [ht]
      field_simp
      <;> ring
    rw [harg]
  apply (hi.const_mul c⁻¹).congr
  filter_upwards with w
  rw [he]
  field_simp
  <;> ring

private lemma kernel_majorant {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    {f : Vel → ℝ} (hf : Measurable f)
    (hb : ∀ v, weightQ0 q v * |f v| ≤ B) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * f w) := by
  apply ((gaussian_kernel_integrable hq v).const_mul B).mono'
  · exact ((measurable_const.sub measurable_id).norm.mul hf).aestronglyMeasurable
  · filter_upwards with w
    have h := (le_div_iff₀ (weight_zero_pos q w)).mpr
      (show |f w| * weightQ0 q w ≤ B by rw [mul_comm]; exact hb w)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ ‖v - w‖ * (B / weightQ0 q w) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
      _ = _ := by rw [div_eq_mul_inv]; ring

private noncomputable def collisionRaw (gain : Bool) (f g : Vel → ℝ)
    (v w σ : Vel) : ℝ :=
  let a := f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ)
  let b := g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)
  |inner ℝ (v - w) σ| *
    (if gain then a + b else a + b - f v * g w - g v * f w)

private lemma raw_measurable (gain : Bool) {f g : Vel → ℝ}
    (hf : Measurable f) (hg : Measurable g) (v : Vel) :
    Measurable (fun p : Vel × Vel => collisionRaw gain f g v p.1 p.2) := by
  have hv : Measurable (fun _ : Vel × Vel => v) := measurable_const
  have hw : Measurable (fun p : Vel × Vel => p.1) := measurable_fst
  have hσ : Measurable (fun p : Vel × Vel => p.2) := measurable_snd
  obtain ⟨hp, hp'⟩ := measurable_post_param hv hw hσ
  have h₁ := (hf.comp hp).mul (hg.comp hp')
  have h₂ := (hg.comp hp).mul (hf.comp hp')
  have h₃ := (hf.comp hv).mul (hg.comp hw)
  have h₄ := (hg.comp hv).mul (hf.comp hw)
  have hi := cone_measurable_abs (cone_measurable_inner (hv.sub hw) hσ)
  cases gain
  · exact hi.mul (((h₁.add h₂).sub h₃).sub h₄)
  · exact hi.mul (h₁.add h₂)

private lemma weighted_product_bound {q A B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    {f g : Vel → ℝ} (hf : ∀ v, weightQ0 q v * |f v| ≤ A)
    (hg : ∀ v, weightQ0 q v * |g v| ≤ B)
    (v w a b : Vel)
    (he : weightQ0 q a * weightQ0 q b = weightQ0 q v * weightQ0 q w) :
    |f a * g b| ≤ A * B * (weightQ0 q w)⁻¹ := by
  have ha := weight_zero_pos q a
  have hb := weight_zero_pos q b
  have hw := weight_zero_pos q w
  have hv := weight_zero_one_le hq.le v
  have hmul := mul_le_mul (hf a) (hg b)
    (mul_nonneg hb.le (abs_nonneg _))
    (le_trans (mul_nonneg ha.le (abs_nonneg _)) (hf a))
  rw [abs_mul, ← div_eq_mul_inv]
  apply (le_div_iff₀ hw).mpr
  calc
    |f a| * |g b| * weightQ0 q w
      ≤ weightQ0 q v * (|f a| * |g b| * weightQ0 q w) :=
        le_mul_of_one_le_left (by positivity) hv
    _ = weightQ0 q a * |f a| * (weightQ0 q b * |g b|) := by
      calc
        _ = weightQ0 q v * weightQ0 q w * (|f a| * |g b|) := by ring
        _ = _ := by rw [← he]; ring
    _ ≤ A * B := hmul

private lemma raw_bound {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Vel → ℝ} (hf : ∀ v, weightQ0 q v * |f v| ≤ A)
    (hg : ∀ v, weightQ0 q v * |g v| ≤ B)
    (gain : Bool) (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    |collisionRaw gain f g v w σ| ≤
      (4 * (A * B)) * (‖v - w‖ * (weightQ0 q w)⁻¹) := by
  let a := elasticPostVel v w σ
  let b := elasticPostVelStar v w σ
  let D := A * B * (weightQ0 q w)⁻¹
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hA hB)
    (inv_nonneg.mpr (weight_zero_pos q w).le)
  have he : weightQ0 q a * weightQ0 q b = weightQ0 q v * weightQ0 q w := by
    simpa [a, b, weightQ, weightQ0] using
      weightQ_mul_elasticPostVel q 0 v w hσ
  have h₁ : |f a * g b| ≤ D := weighted_product_bound hq hB hf hg v w a b he
  have h₂ : |g a * f b| ≤ D := by
    simpa only [D, mul_comm B A] using weighted_product_bound hq hA hg hf v w a b he
  have h₃ : |f v * g w| ≤ D := weighted_product_bound hq hB hf hg v w v w rfl
  have h₄ : |g v * f w| ≤ D := by
    simpa only [D, mul_comm B A] using weighted_product_bound hq hA hg hf v w v w rfl
  have htotal :
      |if gain then f a * g b + g a * f b
        else f a * g b + g a * f b - f v * g w - g v * f w| ≤ 4 * D := by
    cases gain
    · simp only [Bool.false_eq_true, if_false]
      linarith [abs_add_le (f a * g b) (g a * f b),
        abs_sub (f a * g b + g a * f b) (f v * g w),
        abs_sub (f a * g b + g a * f b - f v * g w) (g v * f w)]
    · simp only [if_true]
      linarith [abs_add_le (f a * g b) (g a * f b)]
  have hi : |inner ℝ (v - w) σ| ≤ ‖v - w‖ := by
    simpa [hσ] using abs_real_inner_le_norm (v - w) σ
  unfold collisionRaw
  dsimp only
  rw [abs_mul, abs_abs]
  refine (mul_le_mul hi htotal (abs_nonneg _) (norm_nonneg _)).trans ?_
  unfold D
  exact le_of_eq (by ring)

private lemma raw_integrable {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {f g : Vel → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ v, weightQ0 q v * |f v| ≤ A)
    (hg : ∀ v, weightQ0 q v * |g v| ≤ B)
    (gain : Bool) (v : Vel) :
    (∀ w, Integrable (collisionRaw gain f g v w) (sphereSurfaceMeasure 3)) ∧
    Integrable (fun w : Vel =>
      ∫ σ, collisionRaw gain f g v w σ ∂sphereSurfaceMeasure 3) := by
  let m := sphereSurfaceMeasure 3
  let D := fun w : Vel => (4 * (A * B)) * (‖v - w‖ * (weightQ0 q w)⁻¹)
  have hm := raw_measurable gain hfm hgm v
  have hbd (w : Vel) : ∀ᵐ σ ∂m, ‖collisionRaw gain f g v w σ‖ ≤ D w := by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure] with σ hσ
    rw [Real.norm_eq_abs]
    exact raw_bound hq hA hB hf hg gain v w σ hσ
  have hi (w : Vel) : Integrable (collisionRaw gain f g v w) m := by
    apply (integrable_const (D w)).mono'
    · have hmk : Measurable (fun σ : Vel => (w, σ)) := measurable_prodMk_left
      exact (hm.comp hmk).aestronglyMeasurable
    · exact hbd w
  refine ⟨hi, ?_⟩
  have hD : Integrable D :=
    (gaussian_kernel_integrable hq v).const_mul (4 * (A * B))
  apply (hD.const_mul (m univ).toReal).mono'
  · exact (measurable_integral_param m (collisionRaw gain f g v) hm).aestronglyMeasurable
  · filter_upwards with w
    have h := norm_integral_le_of_norm_le (integrable_const (D w)) (hbd w)
    rw [integral_const, smul_eq_mul] at h
    exact h

private lemma maxwellian_weight_bound {U : EulerState}
    (hU : U.IsPhysical) (h0 : U.bulkVel = 0) {q : ℝ}
    (hq : q < 1 / (2 * U.temp)) :
    ∃ A ≥ 0, ∀ v, weightQ0 q v * |localMaxwellian U v| ≤ A := by
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hρ := hU.1
  have hθ := EulerState.temp_pos hU
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A, hA, ?_⟩
  intro v
  rw [abs_of_pos (localMaxwellian_pos hU v)]
  unfold weightQ0 localMaxwellian
  rw [h0, zero_smul, sub_zero, mul_left_comm, ← Real.exp_add]
  change A * Real.exp _ ≤ A
  apply mul_le_of_le_one_right hA
  apply Real.exp_le_one_iff.mpr
  have h := mul_le_mul_of_nonneg_right hq.le (sq_nonneg ‖v‖)
  rw [neg_div]
  linarith [show 1 / (2 * U.temp) * ‖v‖ ^ 2 =
      ‖v‖ ^ 2 / (2 * U.temp) by ring]

private lemma linearK_sub_pointwise {U : EulerState}
    (hU : U.IsPhysical) (h0 : U.bulkVel = 0) {q B : ℝ}
    (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp)) (hB : 0 ≤ B)
    {f g : Vel → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ v, weightQ0 q v * |f v| ≤ B)
    (hg : ∀ v, weightQ0 q v * |g v| ≤ B) (v : Vel) :
    linearK (localMaxwellian U) f v - linearK (localMaxwellian U) g v =
      linearK (localMaxwellian U) (fun w => f w - g w) v := by
  obtain ⟨A, hA, hμ⟩ := maxwellian_weight_bound hU h0 hq2
  let μ := localMaxwellian U
  have hfi := raw_integrable hq hA hB (measurable_maxwellian U) hfm hμ hf true v
  have hgi := raw_integrable hq hA hB (measurable_maxwellian U) hgm hμ hg true v
  have he : boltzmannQPlus μ f v - boltzmannQPlus μ g v =
      boltzmannQPlus μ (fun w => f w - g w) v := by
    change (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw true μ f v w σ
      ∂sphereSurfaceMeasure 3) -
      (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw true μ g v w σ
        ∂sphereSurfaceMeasure 3) =
      (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw true μ (fun z => f z - g z) v w σ
        ∂sphereSurfaceMeasure 3)
    rw [← mul_sub, ← integral_sub hfi.2 hgi.2]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    rw [← integral_sub (hfi.1 w) (hgi.1 w)]
    apply integral_congr_ae
    filter_upwards with σ
    simp only [collisionRaw, if_true]
    ring
  have hc : collFreq f v - collFreq g v = collFreq (fun w => f w - g w) v := by
    unfold collFreq
    rw [← mul_sub, ← integral_sub (kernel_majorant hq hB hfm hf v)
      (kernel_majorant hq hB hgm hg v)]
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    ring
  unfold linearK
  change 2 * boltzmannQPlus μ f v - collFreq f v * μ v -
    (2 * boltzmannQPlus μ g v - collFreq g v * μ v) =
    2 * boltzmannQPlus μ (fun w => f w - g w) v -
      collFreq (fun w => f w - g w) v * μ v
  rw [← he, ← hc]
  ring

private lemma quadratic_sub_pointwise {q B : ℝ} (hq : 0 < q) (hB : 0 ≤ B)
    {f g : Vel → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : ∀ v, weightQ0 q v * |f v| ≤ B)
    (hg : ∀ v, weightQ0 q v * |g v| ≤ B) (v : Vel) :
    boltzmannQ f f v - boltzmannQ g g v =
      boltzmannQ (fun w => f w + g w) (fun w => f w - g w) v := by
  have hfi := raw_integrable hq hB hB hfm hfm hf hf false v
  have hgi := raw_integrable hq hB hB hgm hgm hg hg false v
  change (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw false f f v w σ
    ∂sphereSurfaceMeasure 3) -
    (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw false g g v w σ
      ∂sphereSurfaceMeasure 3) =
    (1 / 4 : ℝ) * (∫ w : Vel, ∫ σ, collisionRaw false (fun z => f z + g z)
      (fun z => f z - g z) v w σ ∂sphereSurfaceMeasure 3)
  rw [← mul_sub, ← integral_sub hfi.2 hgi.2]
  congr 1
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_sub (hfi.1 w) (hgi.1 w)]
  apply integral_congr_ae
  filter_upwards with σ
  simp only [collisionRaw, Bool.false_eq_true, if_false]
  ring

private def SourceBound (μ : Vel → ℝ) (q K C : ℝ) : Prop :=
  ∀ (f g : Vel → ℝ) (B M : ℝ), 0 ≤ B → 0 ≤ M →
    Measurable f → Measurable g →
    (∀ᵐ v : Vel, weightQ0 q v * (|f v| + |g v|) ≤ B) →
    (∀ᵐ v : Vel, weightQ0 q v * |f v - g v| ≤ M) →
    ∀ᵐ v : Vel, weightQ0 q v * |collisionSource μ f v - collisionSource μ g v| ≤
      (K + C * collFreq μ v * B) * M

private lemma source_constants {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ K > 0, ∃ C > 0, SourceBound (localMaxwellian U) q K C := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity : 0 < 1 / (4 * U.temp)) hq1
  obtain ⟨K, hK, _, _, _, hKii, _, _⟩ :=
    lem_carleman_K hU h0 hq1 hq2 (show (0 : ℝ) < 1 by norm_num)
  obtain ⟨C, hC, _, _, hQ, _, _⟩ := lem_Q_bounds hU h0 hq1 hq2
  refine ⟨K, hK, C, hC, ?_⟩
  intro f g B M hB hM hfm hgm hb hd
  let s := {v : Vel | weightQ0 q v * (|f v| + |g v|) ≤ B ∧
    weightQ0 q v * |f v - g v| ≤ M}
  have hm : MeasurableSet s := by
    exact (measurableSet_le
      ((measurable_weight_zero q).mul
        ((cone_measurable_abs hfm).add (cone_measurable_abs hgm))) measurable_const).inter
        (measurableSet_le ((measurable_weight_zero q).mul
          (cone_measurable_abs (hfm.sub hgm))) measurable_const)
  have hs : ∀ᵐ v : Vel, v ∈ s := by
    filter_upwards [hb, hd] with v hv hv'
    exact ⟨hv, hv'⟩
  let F := s.indicator f
  let G := s.indicator g
  have hF : Measurable F := hfm.indicator hm
  have hG : Measurable G := hgm.indicator hm
  have hpair (v : Vel) : weightQ0 q v * (|F v| + |G v|) ≤ B := by
    by_cases hv : v ∈ s
    · simpa only [F, G, indicator_of_mem hv] using hv.1
    · simp [F, G, hv, hB]
  have hdiff (v : Vel) : weightQ0 q v * |F v - G v| ≤ M := by
    by_cases hv : v ∈ s
    · simpa only [F, G, indicator_of_mem hv] using hv.2
    · simp [F, G, hv, hM]
  have hsum (v : Vel) : weightQ0 q v * |F v + G v| ≤ B :=
    (mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_zero_pos q v).le).trans (hpair v)
  have hFb (v : Vel) := left_pair_bound (weight_zero_pos q v).le (hpair v)
  have hGb (v : Vel) := right_pair_bound (weight_zero_pos q v).le (hpair v)
  have hFc := source_congr_ae (μ := localMaxwellian U) (f := f) (g := F) hm hs
    (fun v hv => (indicator_of_mem hv f).symm)
  have hGc := source_congr_ae (μ := localMaxwellian U) (f := g) (g := G) hm hs
    (fun v hv => (indicator_of_mem hv g).symm)
  have hqfg := hQ (fun w => F w + G w) (fun w => F w - G w) B M
    hB hM (hF.add hG) (hF.sub hG)
    (Filter.Eventually.of_forall hsum) (Filter.Eventually.of_forall hdiff)
  filter_upwards [hFc, hGc, hqfg] with v hvf hvg hvq
  rw [hvf, hvg]
  let μ := localMaxwellian U
  have hk : weightQ0 q v * |linearK μ (fun w => F w - G w) v| ≤ K * (velBracket v)⁻¹ * M :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
      (weight_zero_pos q v).le).trans (hKii (fun w => F w - G w) M hM (hF.sub hG) hdiff v)
  have hinv : (velBracket v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (br_one_le v)
  have hk' : weightQ0 q v * |linearK μ (fun w => F w - G w) v| ≤ K * M := by
    refine hk.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK.le hinv) hM
  have he : collisionSource μ F v - collisionSource μ G v =
      linearK μ (fun w => F w - G w) v +
      boltzmannQ (fun w => F w + G w) (fun w => F w - G w) v := by
    unfold collisionSource
    rw [add_sub_add_comm, linearK_sub_pointwise hU h0 hq hq2 hB hF hG hFb hGb,
      quadratic_sub_pointwise hq hB hF hG hFb hGb]
  rw [he]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (weight_zero_pos q v).le).trans ?_
  rw [mul_add]
  exact (add_le_add hk' hvq.2.2).trans (le_of_eq (by ring))

private lemma coefficient_bound {K C B κ L ν : ℝ} (hK : 0 < K)
    (hC : 0 < C) (hν : 0 ≤ ν) (hκ : 0 < κ)
    (hL : 4 * K / κ ≤ L) (hB : B ≤ (8 * C)⁻¹) :
    K + C * ν * B ≤ (ν / 2 + κ * L) / 2 := by
  have h₁ := (div_le_iff₀ hκ).mp hL
  have h₂ : C * B ≤ 1 / 8 := by
    have h := mul_le_mul_of_nonneg_left hB hC.le
    refine h.trans (le_of_eq ?_)
    field_simp
    <;> ring
  linarith [mul_le_mul_of_nonneg_left h₂ hν]

private lemma source_slice {μ : Vel → ℝ} {q K C B M ε T : ℝ}
    {f g : KineticField} {ψ : ℝ → ℝ → ℝ}
    (hs : SourceBound μ q K C)
    (hμ : Measurable μ) (hf : JointMeas f) (hg : JointMeas g)
    (hψ : Measurable (fun p : ℝ × ℝ => ψ p.1 p.2))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : PairBound q T B f g) (hd : SliceBound q ε T M ψ f g)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Vel,
      Real.exp (ψ t p.1 / ε) *
        (weightQ0 q p.2 *
          |collisionSource μ (f t p.1) p.2 - collisionSource μ (g t p.1) p.2|) ≤
      (K + C * collFreq μ p.2 * B) * M := by
  have hbf : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      weightQ0 q v * (|f t x v| + |g t x v|) ≤ B :=
    ae_ae_of_ae_prod (hb t ht)
  have hdf : ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      Real.exp (ψ t x / ε) * (weightQ0 q v * |f t x v - g t x v|) ≤ M :=
    ae_ae_of_ae_prod (hd t ht)
  have hr₁ := measurable_fixed_time (measurable_collision_source hμ hf) t
  have hr₂ := measurable_fixed_time (measurable_collision_source hμ hg) t
  have hψt : Measurable (fun p : ℝ × Vel => ψ t p.1) :=
    hψ.comp (measurable_const.prodMk measurable_fst)
  have hm : MeasurableSet {p : ℝ × Vel |
      Real.exp (ψ t p.1 / ε) *
        (weightQ0 q p.2 *
          |collisionSource μ (f t p.1) p.2 - collisionSource μ (g t p.1) p.2|) ≤
      (K + C * collFreq μ p.2 * B) * M} := by
    exact measurableSet_le
      ((hψt.div_const ε).exp.mul
        (((measurable_weight_zero q).comp measurable_snd).mul
          (cone_measurable_abs (hr₁.sub hr₂))))
      ((measurable_const.add
        ((measurable_const.mul ((measurable_collFreq_const hμ).comp measurable_snd)).mul
          measurable_const)).mul measurable_const)
  apply (ae_prod_iff_ae_ae hm).mpr
  filter_upwards [hbf, hdf] with x hbx hdx
  let E := Real.exp (ψ t x / ε)
  have hE : 0 < E := Real.exp_pos _
  have hdx' : ∀ᵐ v : Vel, weightQ0 q v * |f t x v - g t x v| ≤ M / E := by
    filter_upwards [hdx] with v hv
    apply (le_div_iff₀ hE).mpr
    rw [mul_comm]
    exact hv
  have hr := hs (f t x) (g t x) B (M / E) hB (div_nonneg hM hE.le)
    (measurable_eval_tx hf t x) (measurable_eval_tx hg t x) hbx hdx'
  filter_upwards [hr] with v hv
  refine (mul_le_mul_of_nonneg_left hv hE.le).trans (le_of_eq ?_)
  field_simp
  <;> ring

private lemma source_along {μ : Vel → ℝ} {q K C B M ε T t : ℝ}
    {f g : KineticField} {ψ : ℝ → ℝ → ℝ}
    (hs : SourceBound μ q K C)
    (hμ : Measurable μ) (hf : JointMeas f) (hg : JointMeas g)
    (hψ : Measurable (fun p : ℝ × ℝ => ψ p.1 p.2))
    (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hb : PairBound q T B f g) (hd : SliceBound q ε T M ψ f g)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Real.exp (ψ s (p.1 - (t - s) * p.2 0) / ε) *
        (weightQ0 q p.2 *
          |collisionSource μ (f s (p.1 - (t - s) * p.2 0)) p.2 -
           collisionSource μ (g s (p.1 - (t - s) * p.2 0)) p.2|) ≤
      (K + C * collFreq μ p.2 * B) * M := by
  let P := fun s x v =>
    Real.exp (ψ s x / ε) *
      (weightQ0 q v * |collisionSource μ (f s x) v - collisionSource μ (g s x) v|) ≤
    (K + C * collFreq μ v * B) * M
  apply ae_characteristic_time (P := P)
  · let α := (ℝ × Vel) × ℝ
    let y : α → ℝ := fun p => p.1.1 - (t - p.2) * p.1.2 0
    have hy : Measurable y := by unfold y; fun_prop
    have hv : Measurable (fun p : α => p.1.2) := measurable_fst.snd
    have htime : Measurable (fun p : α => p.2) := measurable_snd
    have h₁ := measurable_eval_param (measurable_collision_source hμ hf) htime hy hv
    have h₂ := measurable_eval_param (measurable_collision_source hμ hg) htime hy hv
    have h₃ := hψ.comp (htime.prodMk hy)
    exact measurableSet_le
      ((h₃.div_const ε).exp.mul
        (((measurable_weight_zero q).comp hv).mul
          (cone_measurable_abs (h₁.sub h₂))))
      ((measurable_const.add
        ((measurable_const.mul ((measurable_collFreq_const hμ).comp hv)).mul
          measurable_const)).mul measurable_const)
  · intro s hs'
    exact source_slice hs hμ hf hg hψ hB hM hb hd s
      ⟨hs'.1.le, hs'.2.trans ht.2⟩

private lemma duhamel_integrable {μ : Vel → ℝ} {q K C B ε T t : ℝ}
    {f : KineticField} (hs : SourceBound μ q K C)
    (hμ : Measurable μ) (hf : JointMeas f)
    (hν : ∀ v, 0 < collFreq μ v)
    (hq : 0 < q) (hε : 0 < ε) (hB : 0 ≤ B)
    (hb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |f s p.1 p.2| ≤ B)
    (ht : t ∈ Icc 0 T) :
    ∀ᵐ p : ℝ × Vel, IntervalIntegrable
      (fun s => Real.exp (-(collFreq μ p.2 * (t - s) / ε)) *
        collisionSource μ (f s (p.1 - (t - s) * p.2 0)) p.2) volume 0 t := by
  let z : KineticField := fun _ _ _ => 0
  let ψ : ℝ → ℝ → ℝ := fun _ _ => 0
  have hpair : PairBound q T B f z := by
    intro s hs'
    simpa [z] using hb s hs'
  have hslice : SliceBound q ε T B ψ f z := by
    intro s hs'
    simpa [z, ψ] using hb s hs'
  have ha := source_along hs hμ hf joint_zero
    (show Measurable (fun p : ℝ × ℝ => ψ p.1 p.2) from measurable_const)
    hB hB hpair hslice ht
  filter_upwards [ha] with p hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1]
  let D := (K + C * collFreq μ p.2 * B) * B
  have hconst : IntegrableOn (fun _ : ℝ => D) (Ioc 0 t) :=
    integrableOn_const (measure_Ioc_lt_top.ne)
  apply hconst.mono'
  · have hy : Measurable (fun s : ℝ => p.1 - (t - s) * p.2 0) := by fun_prop
    have hr := measurable_eval_param (measurable_collision_source hμ hf)
      measurable_id hy (show Measurable (fun _ : ℝ => p.2) from measurable_const)
    have he : Measurable (fun s : ℝ => Real.exp (-(collFreq μ p.2 * (t - s) / ε))) := by
      fun_prop
    exact (he.mul hr).aestronglyMeasurable
  · filter_upwards [hp, ae_restrict_mem measurableSet_Ioc] with s hsp hs'
    simp only [ψ, z, source_zero, zero_div, Real.exp_zero, one_mul, sub_zero] at hsp
    have he : Real.exp (-(collFreq μ p.2 * (t - s) / ε)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact neg_nonpos.mpr (div_nonneg
        (mul_nonneg (hν _).le (sub_nonneg.mpr hs'.2)) hε.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul_of_nonneg_right
      (he.trans (weight_zero_one_le hq.le _)) (abs_nonneg _)).trans hsp

private lemma exponential_kernel_integral {d ε t M : ℝ}
    (hd : 0 < d) (hε : 0 < ε) (ht : 0 ≤ t) (hM : 0 ≤ M) :
    (∫ s in Ioc 0 t, Real.exp (-(d * (t - s) / ε)) * (ε⁻¹ * (d / 2 * M))) ≤ M / 2 := by
  let F := fun s : ℝ => Real.exp (-(d * (t - s) / ε)) * (M / 2)
  let H := fun s : ℝ => Real.exp (-(d * (t - s) / ε)) * (ε⁻¹ * (d / 2 * M))
  have hcont : Continuous H := by unfold H; fun_prop
  have hF (s : ℝ) : 0 ≤ F s := by unfold F; positivity
  have hH (s : ℝ) : 0 ≤ H s := by unfold H; positivity
  have hFt : F t = M / 2 := by simp [F]
  have hmono : Monotone H := by
    intro a b hab
    unfold H
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hab t) hd.le) hε.le)
  have hlower (a b : ℝ) : (b - a) * H a ≤ F b - F a := by
    have he : Real.exp (d * (b - a) / ε) * F a = F b := by
      unfold F
      rw [← mul_assoc, ← Real.exp_add]
      rw [show d * (b - a) / ε + -(d * (t - a) / ε) =
        -(d * (t - b) / ε) by ring]
    have h := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (d * (b - a) / ε)) (hF a)
    rw [he] at h
    calc
      _ = (d * (b - a) / ε + 1) * F a - F a := by
        unfold H F
        ring
      _ ≤ _ := sub_le_sub_right h _
  have hupper (a b : ℝ) (hab : a ≤ b) :
      (∫ s in a..b, H s) ≤ (b - a) * H b := by
    calc
      _ ≤ ∫ _s in a..b, H b := by
        rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
        have hc : Continuous (fun _ : ℝ => H b) := continuous_const
        apply integral_mono_ae (hcont.intervalIntegrable a b).1
          (hc.intervalIntegrable a b).1
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hmono hs.2
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have happrox (δ : ℝ) (hδ : 0 < δ) :
      (∫ s in (0 : ℝ)..t, H s) ≤ M / 2 + δ * H t := by
    have hlocal (a b : ℝ) (hab : a ≤ b) (hmesh : b - a ≤ δ) :
        (∫ s in a..b, H s) ≤ F b - F a + δ * (H b - H a) := by
      have h := mul_le_mul_of_nonneg_right hmesh (sub_nonneg.mpr (hmono hab))
      linarith only [hupper a b hab, hlower a b, h]
    have hpart (n : ℕ) (b : ℝ) (hb : 0 ≤ b) (hn : b ≤ (n : ℝ) * δ) :
        (∫ s in (0 : ℝ)..b, H s) ≤ F b - F 0 + δ * (H b - H 0) := by
      induction n generalizing b with
      | zero =>
        simp only [Nat.cast_zero, zero_mul] at hn
        rw [le_antisymm hn hb]
        simp
      | succ n ih =>
        let a := min b ((n : ℝ) * δ)
        have ha : 0 ≤ a := le_min hb (by positivity)
        have hab : a ≤ b := min_le_left _ _
        have han : a ≤ (n : ℝ) * δ := min_le_right _ _
        have hba : b - δ ≤ a := by
          rw [Nat.cast_succ] at hn
          exact le_min (by linarith) (by linarith)
        have hmesh : b - a ≤ δ := by linarith
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)]
        linarith only [ih a ha han, hlocal a b hab hmesh]
    obtain ⟨n, hn⟩ := exists_nat_gt (t / δ)
    have h := hpart n t ht ((div_lt_iff₀ hδ).mp hn).le
    rw [hFt] at h
    linarith only [h, hF 0, mul_nonneg hδ.le (hH 0)]
  change (∫ s in Ioc 0 t, H s) ≤ M / 2
  rw [← intervalIntegral.integral_of_le ht]
  by_contra! hbad
  let r := (∫ s in (0 : ℝ)..t, H s) - M / 2
  have hr : 0 < r := sub_pos.mpr hbad
  have hpos : 0 < H t + 1 := by linarith [hH t]
  have hδ := div_pos hr hpos
  have h := happrox (r / (H t + 1)) hδ
  have hlt : r / (H t + 1) * H t < r := by
    calc
      _ < r / (H t + 1) * (H t + 1) :=
        mul_lt_mul_of_pos_left (by linarith) hδ
      _ = _ := div_mul_cancel₀ _ hpos.ne'
  unfold r at h hlt
  linarith only [h, hlt]

private lemma exponential_transport {ν d ε a b r : ℝ}
    (hε : 0 < ε) (h : a - b ≤ (ν - d) * r) :
    Real.exp (a / ε) * Real.exp (-(ν * r / ε)) ≤
      Real.exp (-(d * r / ε)) * Real.exp (b / ε) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  rw [← neg_div, ← neg_div, ← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ hε.le
  linarith

private lemma duhamel_bound {ν d ε t w M a : ℝ}
    {b S : ℝ → ℝ}
    (hε : 0 < ε) (hd : 0 < d) (ht : 0 ≤ t)
    (hw : 0 ≤ w) (hM : 0 ≤ M)
    (htrans : ∀ s ∈ Ioc 0 t, a - b s ≤ (ν - d) * (t - s))
    (hs : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      Real.exp (b s / ε) * (w * |S s|) ≤ d / 2 * M) :
    Real.exp (a / ε) *
      (w * |ε⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(ν * (t - s) / ε)) * S s|)
      ≤ M / 2 := by
  let D := Real.exp (a / ε) * w
  let H := fun s : ℝ => Real.exp (-(d * (t - s) / ε)) * (ε⁻¹ * (d / 2 * M))
  have hD : 0 ≤ D := mul_nonneg (Real.exp_pos _).le hw
  have hH : IntegrableOn H (Ioc 0 t) := by
    have hc : Continuous H := by unfold H; fun_prop
    exact (hc.intervalIntegrable 0 t).1
  rw [intervalIntegral.integral_of_le ht, ← mul_assoc]
  change D * |ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (-(ν * (t - s) / ε)) * S s| ≤ M / 2
  rw [← abs_of_nonneg hD, ← abs_mul, ← integral_const_mul, ← integral_const_mul,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hH ?_).trans
    (exponential_kernel_integral hd hε ht hM)
  filter_upwards [hs, ae_restrict_mem measurableSet_Ioc] with s hss hst
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hD, abs_mul,
    abs_of_pos (inv_pos.mpr hε), abs_mul, abs_of_pos (Real.exp_pos _)]
  have htr := exponential_transport hε (htrans s hst)
  calc
    _ = (Real.exp (a / ε) * Real.exp (-(ν * (t - s) / ε))) *
        (ε⁻¹ * (w * |S s|)) := by unfold D; ring
    _ ≤ (Real.exp (-(d * (t - s) / ε)) * Real.exp (b s / ε)) *
        (ε⁻¹ * (w * |S s|)) :=
      mul_le_mul_of_nonneg_right htr (by positivity)
    _ = Real.exp (-(d * (t - s) / ε)) *
        (ε⁻¹ * (Real.exp (b s / ε) * (w * |S s|))) := by ring
    _ ≤ H s :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hss (inv_pos.mpr hε).le) (Real.exp_pos _).le

private lemma initial_transport_bound {ν d ε t w B a b z : ℝ}
    (hε : 0 < ε) (hd : 0 < d) (ht : 0 ≤ t) (hw : 0 ≤ w)
    (htr : a - b ≤ (ν - d) * (t - 0))
    (hi : Real.exp (b / ε) * (w * |z|) ≤ B) :
    Real.exp (a / ε) * (w * |Real.exp (-(ν * (t - 0) / ε)) * z|) ≤ B := by
  have h := exponential_transport hε htr
  have he : Real.exp (-(d * (t - 0) / ε)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    rw [sub_zero]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hd.le ht) hε.le)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ = (Real.exp (a / ε) * Real.exp (-(ν * (t - 0) / ε))) *
        (w * |z|) := by ring
    _ ≤ (Real.exp (-(d * (t - 0) / ε)) * Real.exp (b / ε)) *
        (w * |z|) := mul_le_mul_of_nonneg_right h (by positivity)
    _ ≤ Real.exp (b / ε) * (w * |z|) :=
      mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_left (Real.exp_pos _).le he) (by positivity)
    _ ≤ B := hi

private lemma mild_difference {μ : Vel → ℝ} {ε T t : ℝ}
    {f g : KineticField} (hf : IsExpMildSolOn μ ε 0 T f)
    (hg : IsExpMildSolOn μ ε 0 T g) (ht : t ∈ Icc 0 T)
    (hif : ∀ᵐ p : ℝ × Vel, IntervalIntegrable
      (fun s => Real.exp (-(collFreq μ p.2 * (t - s) / ε)) *
        collisionSource μ (f s (p.1 - (t - s) * p.2 0)) p.2) volume 0 t)
    (hig : ∀ᵐ p : ℝ × Vel, IntervalIntegrable
      (fun s => Real.exp (-(collFreq μ p.2 * (t - s) / ε)) *
        collisionSource μ (g s (p.1 - (t - s) * p.2 0)) p.2) volume 0 t) :
    ∀ᵐ p : ℝ × Vel,
      f t p.1 p.2 - g t p.1 p.2 =
        Real.exp (-(collFreq μ p.2 * (t - 0) / ε)) *
          (f 0 (p.1 - (t - 0) * p.2 0) p.2 - g 0 (p.1 - (t - 0) * p.2 0) p.2) +
        ε⁻¹ * ∫ s in (0 : ℝ)..t, Real.exp (-(collFreq μ p.2 * (t - s) / ε)) *
          (collisionSource μ (f s (p.1 - (t - s) * p.2 0)) p.2 -
           collisionSource μ (g s (p.1 - (t - s) * p.2 0)) p.2) := by
  filter_upwards [hf t ht, hg t ht, hif, hig] with p hfp hgp hfi hgi
  rw [hfp, hgp, add_sub_add_comm, ← mul_sub, ← mul_sub]
  congr 1
  congr 1
  refine (intervalIntegral.integral_sub hfi hgi).symm.trans ?_
  apply intervalIntegral.integral_congr
  intro s _
  exact (mul_sub _ _ _).symm

private lemma cap_initial_bound {κ L N q ε T B : ℝ}
    {φ : ℝ → ℝ} {f g : KineticField}
    (hT : 0 < T)
    (hb : PairBound q T B f g)
    (hi : ∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2)
    (hB : 0 ≤ B) :
    ∀ᵐ p : ℝ × Vel,
      Real.exp (cappedCone κ L N φ 0 p.1 / ε) *
        (weightQ0 q p.2 * |f 0 p.1 p.2 - g 0 p.1 p.2|) ≤ B := by
  filter_upwards [hb 0 ⟨le_rfl, hT.le⟩, hi] with p hp he
  by_cases hx : 0 < φ p.1
  · rw [he hx]
    simpa using hB
  · rw [cap_initial_zero (le_of_not_gt hx)]
    simpa using abs_diff_bound (weight_zero_pos q p.2).le hp

private lemma cap_finite {κ L N q ε T B : ℝ}
    {φ : ℝ → ℝ} {f g : KineticField}
    (hκ : 0 ≤ κ) (hL : 0 ≤ L) (hN : 0 ≤ N) (hε : 0 < ε)
    (hB : 0 ≤ B) (hb : PairBound q T B f g) :
    SliceBound q ε T (Real.exp (κ * N / ε) * B) (cappedCone κ L N φ) f g := by
  intro t ht
  filter_upwards [hb t ht] with p hp
  have hw := (weight_zero_pos q p.2).le
  exact mul_le_mul
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (cap_upper hκ hL hN ht.1 φ p.1) hε.le))
    (abs_diff_bound hw hp) (mul_nonneg hw (abs_nonneg _)) (Real.exp_pos _).le

private lemma cap_step {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q K C ε T B L N M : ℝ}
    (hq : 0 < q) (hK : 0 < K) (hC : 0 < C)
    (hs : SourceBound (localMaxwellian U) q K C)
    (hε : 0 < ε) (hT : 0 < T) (hB : 0 ≤ B)
    (hsmall : B ≤ (8 * C)⁻¹) (hL : 0 < L)
    (hspeed : 4 * K / (nuLowerConst U / 2) ≤ L)
    {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : ∀ x y, φ x - φ y ≤ |x - y|)
    {f g : KineticField} (hf : JointMeas f) (hg : JointMeas g)
    (hef : IsExpMildSolOn (localMaxwellian U) ε 0 T f)
    (heg : IsExpMildSolOn (localMaxwellian U) ε 0 T g)
    (hb : PairBound q T B f g)
    (hi : ∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2)
    (hM : 0 ≤ M)
    (hm : SliceBound q ε T M (cappedCone (nuLowerConst U / 2) L N φ) f g) :
    SliceBound q ε T (B + M / 2) (cappedCone (nuLowerConst U / 2) L N φ) f g := by
  let μ := localMaxwellian U
  let κ := nuLowerConst U / 2
  let ψ := cappedCone κ L N φ
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  have hμ := measurable_maxwellian U
  have hν := nu_positive hU h0
  have hbf : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ0 q p.2 * |f s p.1 p.2| ≤ B := by
    intro s hst
    filter_upwards [hb s hst] with p hp
    exact left_pair_bound (weight_zero_pos q p.2).le hp
  have hbg : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ0 q p.2 * |g s p.1 p.2| ≤ B := by
    intro s hst
    filter_upwards [hb s hst] with p hp
    exact right_pair_bound (weight_zero_pos q p.2).le hp
  intro t ht
  have hfi := duhamel_integrable hs hμ hf hν hq hε hB hbf ht
  have hgi := duhamel_integrable hs hμ hg hν hq hε hB hbg ht
  have he := mild_difference hef heg ht hfi hgi
  have hinit := ae_characteristic
    (cap_initial_bound (κ := κ) (L := L) (N := N) (ε := ε) hT hb hi hB) (t - 0)
  have ha := source_along hs hμ hf hg (cap_measurable hφm) hB hM hb hm ht
  filter_upwards [he, hinit, ha, hb t ht] with p hep hip hap hbp
  let x := p.1
  let v := p.2
  let ν := collFreq μ v
  let d := ν / 2 + κ * L
  have hνv : 0 < ν := hν v
  have hd : 0 < d := by unfold d; positivity
  have hw := (weight_zero_pos q v).le
  by_cases hx : 0 < ψ t x
  · have htrans (s : ℝ) (hst : s ≤ t) :
        ψ t x - ψ s (x - (t - s) * v 0) ≤ (ν - d) * (t - s) :=
      cap_damping hU h0 hφ hst hx v
    let S := fun s : ℝ =>
      collisionSource μ (f s (x - (t - s) * v 0)) v -
      collisionSource μ (g s (x - (t - s) * v 0)) v
    have hcoef : K + C * ν * B ≤ d / 2 :=
      coefficient_bound hK hC hνv.le hκ hspeed hsmall
    have hsp : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
        Real.exp (ψ s (x - (t - s) * v 0) / ε) * (weightQ0 q v * |S s|) ≤ d / 2 * M := by
      filter_upwards [hap] with s hss
      exact hss.trans (mul_le_mul_of_nonneg_right hcoef hM)
    have hi' := initial_transport_bound hε hd ht.1 hw (htrans 0 ht.1) hip
    have hd' := duhamel_bound (ν := ν) (a := ψ t x)
      (b := fun s => ψ s (x - (t - s) * v 0)) (S := S)
      hε hd ht.1 hw hM (fun s hst => htrans s hst.2) hsp
    rw [hep]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw)
      (Real.exp_pos _).le).trans ?_
    rw [mul_add, mul_add]
    exact add_le_add hi' hd'
  · have hz : ψ t x = 0 :=
      le_antisymm (le_of_not_gt hx) (cap_nonneg hκ.le L N φ t x)
    change Real.exp (ψ t x / ε) * (weightQ0 q v * |f t x v - g t x v|) ≤ B + M / 2
    rw [hz, zero_div, Real.exp_zero, one_mul]
    exact (abs_diff_bound hw hbp).trans (le_add_of_nonneg_right (by positivity))

private lemma close_slice_bound {q ε T B H : ℝ} {ψ : ℝ → ℝ → ℝ}
    {f g : KineticField} (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hinit : SliceBound q ε T H ψ f g)
    (hstep : ∀ M ≥ 0, SliceBound q ε T M ψ f g →
      SliceBound q ε T (B + M / 2) ψ f g) :
    SliceBound q ε T (2 * B) ψ f g := by
  have hiter (n : ℕ) : SliceBound q ε T (2 * B + (1 / 2 : ℝ) ^ n * H) ψ f g := by
    induction n with
    | zero =>
      intro t ht
      filter_upwards [hinit t ht] with p hp
      rw [pow_zero, one_mul]
      linarith
    | succ n ih =>
      have h := hstep _ (by positivity) ih
      have he : B + (2 * B + (1 / 2 : ℝ) ^ n * H) / 2 =
          2 * B + (1 / 2 : ℝ) ^ (n + 1) * H := by
        rw [pow_succ]
        ring
      rw [← he]
      exact h
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      Real.exp (ψ t p.1 / ε) * (weightQ0 q p.2 * |f t p.1 p.2 - g t p.1 p.2|) ≤
        2 * B + (1 / 2 : ℝ) ^ n * H :=
    ae_all_iff.mpr (fun n => hiter n t ht)
  have hlim : Filter.Tendsto (fun n : ℕ => 2 * B + (1 / 2 : ℝ) ^ n * H)
      Filter.atTop (nhds (2 * B)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    simpa using (Filter.Tendsto.const_add (2 * B) (hp.mul_const H))
  filter_upwards [hall] with p hp
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall hp)

private lemma rest_cone_comparison {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let κ := nuLowerConst U / 2
    ∃ L > 0, ∃ b > 0, ∀ {ε T B : ℝ}, 0 < ε → 0 < T → 0 ≤ B → B ≤ b →
      ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ x y, φ x - φ y ≤ |x - y|) →
      ∀ {f g : KineticField}, JointMeas f → JointMeas g →
      IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + f t x v) →
      IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + g t x v) →
      PairBound q T B f g →
      (∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2) →
      ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        Real.exp (κ * max (φ p.1 - L * t) 0 / ε) *
          (weightQ0 q p.2 * |f t p.1 p.2 - g t p.1 p.2|) ≤ 2 * B := by
  dsimp only
  let κ := nuLowerConst U / 2
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity : 0 < 1 / (4 * U.temp)) hq1
  obtain ⟨K, hK, C, hC, hs⟩ := source_constants hU h0 hq1 hq2
  let L := max 1 (4 * K / κ)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hspeed : 4 * K / κ ≤ L := le_max_right _ _
  refine ⟨L, hL, (8 * C)⁻¹, by positivity, ?_⟩
  intro ε T B hε hT hB hsmall φ hφm hφ f g hf hg hsf hsg hb hi
  obtain ⟨hef, heg⟩ := pair_exp_mild hU h0 hq1 hq2 hε hT hB hf hg hsf hsg hb
  have hc (n : ℕ) : SliceBound q ε T (2 * B) (cappedCone κ L n φ) f g := by
    have hfin := cap_finite (φ := φ) hκ.le hL.le
      (show (0 : ℝ) ≤ n by positivity) hε hB hb
    apply close_slice_bound hB (by positivity) hfin
    intro M hM hm
    exact cap_step hU h0 hq hK hC hs hε hT hB hsmall hL hspeed
      hφm hφ hf hg hef heg hb hi hM hm
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      Real.exp (cappedCone κ L n φ t p.1 / ε) *
        (weightQ0 q p.2 * |f t p.1 p.2 - g t p.1 p.2|) ≤ 2 * B :=
    ae_all_iff.mpr (fun n => hc n t ht)
  filter_upwards [hall] with p hp
  obtain ⟨n, hn⟩ := exists_nat_gt (φ p.1)
  have h := hp n
  unfold cappedCone at h
  rw [min_eq_left hn.le] at h
  exact h

private lemma lab_cone_comparison {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let κ := nuLowerConst U / 2
    ∃ L > 0, ∃ b > 0, ∀ {ε T B : ℝ}, 0 < ε → 0 < T → 0 ≤ B → B ≤ b →
      ∀ {φ : ℝ → ℝ}, Measurable φ → (∀ x y, φ x - φ y ≤ |x - y|) →
      ∀ {f g : KineticField}, JointMeas f → JointMeas g →
      IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + f t x v) →
      IsSignedIntegralSolOn ε 0 T (fun t x v => localMaxwellian U v + g t x v) →
      (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        weightQ q U.bulkVel p.2 * (|f t p.1 p.2| + |g t p.1 p.2|) ≤ B) →
      (∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2) →
      ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        Real.exp (κ * max (φ (p.1 - U.bulkVel * t) - L * t) 0 / ε) *
          weightQ q U.bulkVel p.2 * |f t p.1 p.2 - g t p.1 p.2| ≤ 2 * B := by
  dsimp only
  have hq1' : 1 / (4 * (coneRestState U).temp) < q := by
    rw [coneRest_temp hU]
    exact hq1
  have hq2' : q < 1 / (2 * (coneRestState U).temp) := by
    rw [coneRest_temp hU]
    exact hq2
  obtain ⟨L, hL, b, hb, hrest⟩ :=
    rest_cone_comparison (coneRest_phys hU) (coneRest_bulk U) hq1' hq2'
  refine ⟨L, hL, b, hb, ?_⟩
  intro ε T B hε hT hB hsmall φ hφm hφ f g hf hg hsf hsg hpair hi t ht
  have h := hrest hε hT hB hsmall hφm hφ
    (joint_boost hf U.bulkVel) (joint_boost hg U.bulkVel)
    (boost_perturbation_signed hU hsf) (boost_perturbation_signed hU hsg)
    (boost_pair_bound hpair) (boost_initial hi) t ht
  rw [coneRest_nu hU] at h
  exact unboost_bound h

private lemma exterior_profile (R x y : ℝ) :
    (|x| - R) - (|y| - R) ≤ |x - y| := by
  have h := abs_add_le (x - y) y
  rw [sub_add_cancel] at h
  linarith

private lemma interior_profile (R x y : ℝ) :
    (R - |x|) - (R - |y|) ≤ |x - y| := by
  have h := abs_add_le (y - x) x
  rw [sub_add_cancel, abs_sub_comm y x] at h
  linarith

private lemma perturbation_signed {U : EulerState} {ε T : ℝ} {F : KineticField}
    (h : IsMildSolOn ε 0 T F) :
    IsSignedIntegralSolOn ε 0 T
      (fun t x v => localMaxwellian U v + (F t x v - localMaxwellian U v)) := by
  have he : (fun t x v => localMaxwellian U v + (F t x v - localMaxwellian U v)) = F := by
    funext t x v
    ring
  rw [he]
  exact h.2

/-- **Lemma 3.1 (Pointwise Gaussian exponential exterior decay outside $|x_1| > R_0 + \Lambda t$, eq. 3.4).**
Holds for arbitrary background velocity $\bar u \in \mathbb{R}$, uniformly in $t \ge 0$ and $\varepsilon \in (0, 1]$. -/
theorem lem_ext_decay {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let κ := nuLowerConst Ubar / 2
    ∃ Λ0 > 0, ∃ Bmax > 0, ∀ {Λ : ℝ}, Λ0 + |Ubar.bulkVel| ≤ Λ →
      ∀ {ε R0 B0 : ℝ}, 0 < ε → ε ≤ 1 → 0 < R0 → 0 ≤ B0 → B0 ≤ Bmax →
      ∀ {A : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => A p.1 p.2.1 p.2.2) →
        (∀ T > 0, IsMildSolOn ε 0 T (fun t x v => localMaxwellian Ubar v + A t x v)) →
        (∀ᵐ p : ℝ × Vel, R0 < |p.1| → A 0 p.1 p.2 = 0) →
        (∀ t ≥ 0, ∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |A t p.1 p.2| ≤ B0) →
        ∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
          Real.exp (extConeWeight κ R0 Λ t p.1 / ε) * weightQ q Ubar.bulkVel p.2 * |A t p.1 p.2| ≤
            Real.exp (extConeWeightBoosted κ R0 Λ0 Ubar.bulkVel t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |A t p.1 p.2| ∧
          Real.exp (extConeWeightBoosted κ R0 Λ0 Ubar.bulkVel t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |A t p.1 p.2| ≤ 2 * B0 := by
  dsimp only
  obtain ⟨L, hL, b, hb, hcomp⟩ := lab_cone_comparison hU hq1 hq2
  refine ⟨L, hL, b, hb, ?_⟩
  intro Λ hΛ ε R0 B0 hε _ _ hB hsmall A hA hsol hi hbound t ht
  let T := t + 1
  have hT : 0 < T := by unfold T; linarith
  have htT : t ∈ Icc 0 T := ⟨ht, by unfold T; linarith⟩
  let φ := fun x : ℝ => |x| - R0
  have hφm : Measurable φ := by unfold φ; fun_prop
  have hφ : ∀ x y, φ x - φ y ≤ |x - y| := exterior_profile R0
  let z : KineticField := fun _ _ _ => 0
  have hz : IsSignedIntegralSolOn ε 0 T
      (fun s x v => localMaxwellian Ubar v + z s x v) := by
    simpa [z] using
      (isMildSolOn_const_localMaxwellian Ubar hU (ε := ε) (t0 := 0) (t1 := T)).2
  have hpair : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * (|A s p.1 p.2| + |z s p.1 p.2|) ≤ B0 := by
    intro s hs
    simpa [z] using hbound s hs.1
  have hi' : ∀ᵐ p : ℝ × Vel, 0 < φ p.1 → A 0 p.1 p.2 = z 0 p.1 p.2 := by
    filter_upwards [hi] with p hp
    intro hx
    exact hp (sub_pos.mp hx)
  have hc := hcomp hε hT hB hsmall hφm hφ (f := A) (g := z)
    hA joint_zero (hsol T hT).2 hz hpair hi' t htT
  have hκ : 0 ≤ nuLowerConst Ubar / 2 :=
    div_nonneg (nuLowerConst_pos hU).le (by norm_num)
  filter_upwards [hc] with p hp
  constructor
  · exact exp_weight_compare (ext_weight_compare hκ hΛ ht p.1).2 hε
      (weight_shift_pos q Ubar.bulkVel p.2).le
  · simpa only [extConeWeightBoosted, φ, z, sub_zero] using hp

/-- **Corollary 3.2 (Interior-cone exponential localization for differences of mild solutions, eq. 3.13).**
Unconditional (uses no external preprint structure). Holds for arbitrary background velocity
$\bar u \in \mathbb{R}$, uniformly in $t \in [0, T]$ and $\varepsilon \in (0, 1]$. -/
theorem cor_int_cone {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let κ := nuLowerConst Ubar / 2
    ∃ Λ0 > 0, ∃ Bmax > 0, ∀ {Λ : ℝ}, Λ0 + |Ubar.bulkVel| ≤ Λ →
      ∀ {T M0 ε B0 : ℝ}, 0 < T → 0 < M0 → 0 < ε → ε ≤ 1 → 0 ≤ B0 → B0 ≤ Bmax →
      ∀ {F1 F2 : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F1 p.1 p.2.1 p.2.2) →
        Measurable (fun p : ℝ × ℝ × Vel => F2 p.1 p.2.1 p.2.2) →
        IsMildSolOn ε 0 T F1 →
        IsMildSolOn ε 0 T F2 →
        (∀ᵐ p : ℝ × Vel, |p.1| ≤ M0 → F1 0 p.1 p.2 = F2 0 p.1 p.2) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 * |F1 t p.1 p.2 - localMaxwellian Ubar p.2| ≤ B0) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 * |F2 t p.1 p.2 - localMaxwellian Ubar p.2| ≤ B0) →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
          Real.exp (intConeWeight κ M0 Λ t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |F1 t p.1 p.2 - F2 t p.1 p.2| ≤
            Real.exp (intConeWeightBoosted κ M0 Λ0 Ubar.bulkVel t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |F1 t p.1 p.2 - F2 t p.1 p.2| ∧
          Real.exp (intConeWeightBoosted κ M0 Λ0 Ubar.bulkVel t p.1 / ε) *
              weightQ q Ubar.bulkVel p.2 * |F1 t p.1 p.2 - F2 t p.1 p.2| ≤ 4 * B0 := by
  dsimp only
  obtain ⟨L, hL, b, hb, hcomp⟩ := lab_cone_comparison hU hq1 hq2
  refine ⟨L, hL, b / 2, by positivity, ?_⟩
  intro Λ hΛ T M0 ε B0 hT _ hε _ hB hsmall F1 F2 hm1 hm2 hs1 hs2 hi hb1 hb2 t ht
  let φ := fun x : ℝ => M0 - |x|
  let f := fun s x v => F1 s x v - localMaxwellian Ubar v
  let g := fun s x v => F2 s x v - localMaxwellian Ubar v
  have hφm : Measurable φ := by unfold φ; fun_prop
  have hφ : ∀ x y, φ x - φ y ≤ |x - y| := interior_profile M0
  have hf : JointMeas f := joint_sub_maxwellian (f := F1) hm1 Ubar
  have hg : JointMeas g := joint_sub_maxwellian (f := F2) hm2 Ubar
  have hpair : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * (|f s p.1 p.2| + |g s p.1 p.2|) ≤ 2 * B0 := by
    intro s hst
    filter_upwards [hb1 s hst, hb2 s hst] with p hp₁ hp₂
    unfold f g
    rw [mul_add, two_mul]
    exact add_le_add hp₁ hp₂
  have hi' : ∀ᵐ p : ℝ × Vel, 0 < φ p.1 → f 0 p.1 p.2 = g 0 p.1 p.2 := by
    filter_upwards [hi] with p hp
    intro hx
    unfold f g
    rw [hp (sub_pos.mp hx).le]
  have hc := hcomp hε hT (show 0 ≤ 2 * B0 by positivity)
    (show 2 * B0 ≤ b by linarith) hφm hφ hf hg
    (perturbation_signed (U := Ubar) hs1) (perturbation_signed (U := Ubar) hs2)
    hpair hi' t ht
  have hκ : 0 ≤ nuLowerConst Ubar / 2 :=
    div_nonneg (nuLowerConst_pos hU).le (by norm_num)
  filter_upwards [hc] with p hp
  constructor
  · exact exp_weight_compare (int_weight_compare hκ hΛ ht.1 p.1).2 hε
      (weight_shift_pos q Ubar.bulkVel p.2).le
  · have he : f t p.1 p.2 - g t p.1 p.2 = F1 t p.1 p.2 - F2 t p.1 p.2 := by
      unfold f g
      ring
    have hx : φ (p.1 - Ubar.bulkVel * t) - L * t =
        M0 - L * t - |p.1 - Ubar.bulkVel * t| := by
      unfold φ
      ring
    rw [he, hx, show 2 * (2 * B0) = 4 * B0 by ring] at hp
    exact hp

end HardSphereEuler
