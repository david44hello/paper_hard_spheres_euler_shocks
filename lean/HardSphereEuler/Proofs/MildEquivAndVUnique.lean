-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Proofs.CarlemanK
import Mathlib

/-!
# Lemmas 2.5 & 2.6: Exponential Integral Equivalence, Restart, and $L^\infty_{t,x} V$ Signed Uniqueness

- `lem_mild_equiv` (Lemma 2.5): Equivalence between standard mild form and
  exponential Duhamel integral form for signed integral solutions with bounded $w_q g$, plus
  restart on any subinterval $[t_0, t_1] \subset [0, T]$.
- `lem_V_unique` (Lemma 2.6): Finite-horizon uniqueness of signed integral solutions in
  $L^\infty([t_0, t_1] \times \mathbb{R}; V)$ with threshold $\eta_0(\bar U) > 0$ independent of
  $\varepsilon \in (0, 1]$ and $T > 0$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-! ### Almost-everywhere tools on products -/

private lemma ae_prod_of {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} [SFinite m] [SFinite n] {P : α × β → Prop}
    (hP : MeasurableSet {z | P z}) (h : ∀ᵐ x ∂m, ∀ᵐ y ∂n, P (x, y)) :
    ∀ᵐ z ∂(m.prod n), P z := by
  first
    | exact (Measure.ae_prod_iff_ae_ae hP).2 h
    | (rw [ae_iff]
       refine (Measure.measure_prod_null hP.compl).2 ?_
       filter_upwards [h] with x hx
       exact ae_iff.1 hx)

private lemma ae_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} [SFinite m] [SFinite n] {P : α × β → Prop}
    (hP : MeasurableSet {z | P z}) (h : ∀ᵐ x ∂m, ∀ᵐ y ∂n, P (x, y)) :
    ∀ᵐ y ∂n, ∀ᵐ x ∂m, P (x, y) := by
  have h1 : ∀ᵐ z ∂(m.prod n), P z := ae_prod_of hP h
  have h2 : ∀ᵐ z ∂(n.prod m), P z.swap :=
    (Measure.measurePreserving_swap (μ := n) (ν := m)).quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  exact h3

private lemma meas_coord0 : Measurable (fun v : Vel => v 0) := by
  have h : Continuous (fun v : Vel => v 0) := by
    first
      | fun_prop
      | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  exact h.measurable

private lemma shear_mp (a : ℝ) :
    MeasurePreserving (fun p : ℝ × Vel => ((p.1 + a * p.2 0, p.2) : ℝ × Vel)) volume volume := by
  have hm : Measurable (Function.uncurry (fun (v : Vel) (x : ℝ) => x + a * v 0)) := by
    have h : Measurable (fun q : Vel × ℝ => q.2 + a * q.1 0) :=
      measurable_snd.add ((meas_coord0.comp measurable_fst).const_mul a)
    exact h
  have h1 : MeasurePreserving (fun q : Vel × ℝ => ((q.1, q.2 + a * q.1 0) : Vel × ℝ))
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure Vel).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure Vel)).skew_product
      (g := fun (v : Vel) (x : ℝ) => x + a * v 0) hm
      (Filter.Eventually.of_forall fun v =>
        (measurePreserving_add_right (volume : Measure ℝ) (a * v 0)).map_eq)
  have h2 : MeasurePreserving (Prod.swap : ℝ × Vel → Vel × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure Vel))
      ((volume : Measure Vel).prod (volume : Measure ℝ)) := Measure.measurePreserving_swap
  have h3 : MeasurePreserving (Prod.swap : Vel × ℝ → ℝ × Vel)
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) := Measure.measurePreserving_swap
  exact h3.comp (h1.comp h2)

private lemma shear_iff (a : ℝ) {P : ℝ × Vel → Prop} :
    (∀ᵐ p : ℝ × Vel, P p) ↔ ∀ᵐ p : ℝ × Vel, P (p.1 + a * p.2 0, p.2) := by
  constructor
  · intro h
    exact (shear_mp a).quasiMeasurePreserving.ae h
  · intro h
    have h1 := (shear_mp (-a)).quasiMeasurePreserving.ae h
    filter_upwards [h1] with p hp
    have hp' : P (p.1 + -a * p.2 0 + a * p.2 0, p.2) := hp
    have e : ((p.1 + -a * p.2 0 + a * p.2 0, p.2) : ℝ × Vel) = p := by
      refine Prod.ext ?_ rfl
      show p.1 + -a * p.2 0 + a * p.2 0 = p.1
      ring
    rw [e] at hp'
    exact hp'

/-! ### Fubini on the triangle and the scalar Duhamel identity -/

private noncomputable def triK (φ k : ℝ → ℝ) (τ s : ℝ) : ℝ :=
  (Set.Iic τ).indicator (fun r => φ τ * k r) s

private lemma tri {t0 t : ℝ} (h : t0 ≤ t) {φ k : ℝ → ℝ} (hφ : Continuous φ)
    (hk : IntegrableOn k (Set.Ioc t0 t) volume) :
    ∫ τ in t0..t, φ τ * (∫ s in t0..τ, k s) = ∫ s in t0..t, k s * (∫ τ in s..t, φ τ) := by
  have hφi : Integrable φ (volume.restrict (Set.Ioc t0 t)) :=
    (hφ.integrableOn_Icc : IntegrableOn φ (Set.Icc t0 t) volume).mono_set Set.Ioc_subset_Icc_self
  have hk' : Integrable k (volume.restrict (Set.Ioc t0 t)) := hk
  have hΨ : Integrable (Function.uncurry (triK φ k))
      ((volume.restrict (Set.Ioc t0 t)).prod (volume.restrict (Set.Ioc t0 t))) := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
      measurableSet_le measurable_snd measurable_fst
    have h1 : Integrable (fun z : ℝ × ℝ => φ z.1 * k z.2)
        ((volume.restrict (Set.Ioc t0 t)).prod (volume.restrict (Set.Ioc t0 t))) :=
      hφi.mul_prod hk'
    refine (h1.indicator hm).congr (Filter.Eventually.of_forall fun p => ?_)
    rcases p with ⟨τ, s⟩
    by_cases hp : s ≤ τ <;> simp [triK, Set.indicator, hp]
  have e1 : ∀ τ ∈ Set.Ioc t0 t, φ τ * (∫ s in t0..τ, k s) =
      ∫ s in Set.Ioc t0 t, triK φ k τ s := by
    intro τ hτ
    have h1 : (∫ s in Set.Ioc t0 t, triK φ k τ s) =
        ∫ s in Set.Ioc t0 t ∩ Set.Iic τ, φ τ * k s := setIntegral_indicator measurableSet_Iic
    have hset : Set.Ioc t0 t ∩ Set.Iic τ = Set.Ioc t0 τ := by
      ext s
      constructor
      · rintro ⟨⟨ha, _⟩, hc⟩
        exact ⟨ha, hc⟩
      · rintro ⟨ha, hc⟩
        exact ⟨⟨ha, le_trans hc hτ.2⟩, hc⟩
    rw [h1, hset, integral_const_mul, intervalIntegral.integral_of_le hτ.1.le]
  have e2 : ∀ s ∈ Set.Ioc t0 t, (∫ τ in Set.Ioc t0 t, triK φ k τ s) =
      k s * ∫ τ in s..t, φ τ := by
    intro s hs
    have h0 : ∀ τ, triK φ k τ s = (Set.Ici s).indicator (fun r => k s * φ r) τ := by
      intro τ
      by_cases hτ : s ≤ τ <;> simp [triK, Set.indicator, hτ, mul_comm]
    have h1 : (∫ τ in Set.Ioc t0 t, triK φ k τ s) =
        ∫ τ in Set.Ioc t0 t, (Set.Ici s).indicator (fun r => k s * φ r) τ :=
      integral_congr_ae (Filter.Eventually.of_forall h0)
    have hset : Set.Ioc t0 t ∩ Set.Ici s = Set.Icc s t := by
      ext r
      constructor
      · rintro ⟨⟨_, hb⟩, hc⟩
        exact ⟨hc, hb⟩
      · rintro ⟨hc, hb⟩
        exact ⟨⟨lt_of_lt_of_le hs.1 hc, hb⟩, hc⟩
    rw [h1, setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      integral_const_mul, intervalIntegral.integral_of_le hs.2]
  calc ∫ τ in t0..t, φ τ * (∫ s in t0..τ, k s)
      = ∫ τ in Set.Ioc t0 t, φ τ * (∫ s in t0..τ, k s) := intervalIntegral.integral_of_le h
    _ = ∫ τ in Set.Ioc t0 t, ∫ s in Set.Ioc t0 t, triK φ k τ s :=
        setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => e1 τ hτ)
    _ = ∫ s in Set.Ioc t0 t, ∫ τ in Set.Ioc t0 t, triK φ k τ s := integral_integral_swap hΨ
    _ = ∫ s in Set.Ioc t0 t, k s * (∫ τ in s..t, φ τ) :=
        setIntegral_congr_fun measurableSet_Ioc (fun s hs => e2 s hs)
    _ = ∫ s in t0..t, k s * (∫ τ in s..t, φ τ) := (intervalIntegral.integral_of_le h).symm

private lemma exp_int1 (a s t : ℝ) :
    ∫ τ in s..t, a * Real.exp (-(a * (t - τ))) = 1 - Real.exp (-(a * (t - s))) := by
  have hd : ∀ τ ∈ Set.uIcc s t, HasDerivAt (fun r : ℝ => Real.exp (-(a * (t - r))))
      (a * Real.exp (-(a * (t - τ)))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun r : ℝ => -(a * (t - r))) a τ := by
      have h := (((hasDerivAt_id τ).const_sub t).const_mul a).neg
      exact h.congr_deriv (by ring)
    exact h1.exp.congr_deriv (by ring)
  have hc : Continuous (fun τ : ℝ => a * Real.exp (-(a * (t - τ)))) := by fun_prop
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable s t)).trans ?_
  show Real.exp (-(a * (t - t))) - Real.exp (-(a * (t - s))) = 1 - Real.exp (-(a * (t - s)))
  have e : -(a * (t - t)) = 0 := by ring
  rw [e, Real.exp_zero]

private lemma exp_int2 (a s t : ℝ) :
    ∫ τ in s..t, a * Real.exp (-(a * τ)) = Real.exp (-(a * s)) - Real.exp (-(a * t)) := by
  have hd : ∀ τ ∈ Set.uIcc s t, HasDerivAt (fun r : ℝ => -Real.exp (-(a * r)))
      (a * Real.exp (-(a * τ))) τ := by
    intro τ _
    have h1 : HasDerivAt (fun r : ℝ => -(a * r)) (-a) τ := by
      have h := ((hasDerivAt_id τ).const_mul a).neg
      exact h.congr_deriv (by ring)
    exact h1.exp.neg.congr_deriv (by ring)
  have hc : Continuous (fun τ : ℝ => a * Real.exp (-(a * τ))) := by fun_prop
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable s t)).trans ?_
  show -Real.exp (-(a * t)) - -Real.exp (-(a * s)) = Real.exp (-(a * s)) - Real.exp (-(a * t))
  ring

/-- The two right-hand sides (standard and exponential) agree at every time as soon as one of the
two integral equations holds for almost every time. -/
private lemma duh {a U0 t0 t1 : ℝ} {U h : ℝ → ℝ}
    (hU : IntegrableOn U (Set.Ioc t0 t1) volume) (hh : IntegrableOn h (Set.Ioc t0 t1) volume)
    (hae : (∀ᵐ τ ∂(volume.restrict (Set.Ioc t0 t1)),
          U τ = U0 + ∫ s in t0..τ, (-(a * U s) + h s)) ∨
        (∀ᵐ τ ∂(volume.restrict (Set.Ioc t0 t1)),
          U τ = Real.exp (-(a * (τ - t0))) * U0 +
            ∫ s in t0..τ, Real.exp (-(a * (τ - s))) * h s))
    {t : ℝ} (ht : t ∈ Set.Icc t0 t1) :
    U0 + ∫ s in t0..t, (-(a * U s) + h s) =
      Real.exp (-(a * (t - t0))) * U0 + ∫ s in t0..t, Real.exp (-(a * (t - s))) * h s := by
  obtain ⟨h1, h2⟩ := ht
  have hU' : IntervalIntegrable U volume t0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).2
      (hU.mono_set (Set.Ioc_subset_Ioc_right h2))
  have hh' : IntervalIntegrable h volume t0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1).2
      (hh.mono_set (Set.Ioc_subset_Ioc_right h2))
  have haU : IntervalIntegrable (fun s => a * U s) volume t0 t := hU'.const_mul a
  have hn : IntervalIntegrable (fun s => -(a * U s)) volume t0 t := haU.neg
  have hk : IntervalIntegrable (fun s => -(a * U s) + h s) volume t0 t := hn.add hh'
  have hce : Continuous (fun s : ℝ => Real.exp (-(a * (t - s)))) := by fun_prop
  have hZ : IntervalIntegrable (fun s => Real.exp (-(a * (t - s))) * h s) volume t0 t :=
    hh'.continuousOn_mul hce.continuousOn
  rcases hae with hae | hae
  · have hφ : Continuous (fun τ : ℝ => a * Real.exp (-(a * (t - τ)))) := by fun_prop
    have hφU : IntervalIntegrable (fun τ => a * Real.exp (-(a * (t - τ))) * U τ) volume t0 t :=
      hU'.continuousOn_mul hφ.continuousOn
    have hφ0 : IntervalIntegrable (fun τ => a * Real.exp (-(a * (t - τ))) * U0) volume t0 t :=
      (hφ.mul continuous_const).intervalIntegrable t0 t
    have T : (∫ τ in t0..t, a * Real.exp (-(a * (t - τ))) *
          (∫ s in t0..τ, (-(a * U s) + h s))) =
        ∫ s in t0..t, (-(a * U s) + h s) * (∫ τ in s..t, a * Real.exp (-(a * (t - τ)))) :=
      tri h1 hφ ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hk)
    have hA : (∫ τ in t0..t, a * Real.exp (-(a * (t - τ))) *
          (∫ s in t0..τ, (-(a * U s) + h s))) =
        (∫ τ in t0..t, a * Real.exp (-(a * (t - τ))) * U τ) -
          ∫ τ in t0..t, a * Real.exp (-(a * (t - τ))) * U0 := by
      rw [← intervalIntegral.integral_sub hφU hφ0]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hae] with τ hτ hτ'
      rw [Set.uIoc_of_le h1] at hτ'
      have h3 := hτ ⟨hτ'.1, le_trans hτ'.2 h2⟩
      have h4 : a * Real.exp (-(a * (t - τ))) * (∫ s in t0..τ, (-(a * U s) + h s)) =
          a * Real.exp (-(a * (t - τ))) * U τ - a * Real.exp (-(a * (t - τ))) * U0 := by
        linear_combination (-(a * Real.exp (-(a * (t - τ))))) * h3
      exact h4
    have hB0 : (∫ τ in t0..t, a * Real.exp (-(a * (t - τ))) * U0) =
        (1 - Real.exp (-(a * (t - t0)))) * U0 := by
      rw [intervalIntegral.integral_mul_const, exp_int1]
    have hB : (∫ s in t0..t, (-(a * U s) + h s) *
          (∫ τ in s..t, a * Real.exp (-(a * (t - τ))))) =
        (∫ s in t0..t, (-(a * U s) + h s)) -
          ((∫ s in t0..t, Real.exp (-(a * (t - s))) * h s) -
            ∫ s in t0..t, a * Real.exp (-(a * (t - s))) * U s) := by
      have hd : IntervalIntegrable (fun s => Real.exp (-(a * (t - s))) * h s -
          a * Real.exp (-(a * (t - s))) * U s) volume t0 t := hZ.sub hφU
      rw [← intervalIntegral.integral_sub hZ hφU, ← intervalIntegral.integral_sub hk hd]
      apply intervalIntegral.integral_congr
      intro s _
      have h4 : (-(a * U s) + h s) * (∫ τ in s..t, a * Real.exp (-(a * (t - τ)))) =
          (-(a * U s) + h s) - (Real.exp (-(a * (t - s))) * h s -
            a * Real.exp (-(a * (t - s))) * U s) := by
        rw [exp_int1]
        ring
      exact h4
    rw [hA, hB0, hB] at T
    linear_combination (-1 : ℝ) * T
  · have hE : ∀ τ s : ℝ, Real.exp (-(a * (τ - s))) = Real.exp (-(a * τ)) * Real.exp (a * s) := by
      intro τ s
      rw [← Real.exp_add]
      congr 1
      ring
    have hφ : Continuous (fun τ : ℝ => a * Real.exp (-(a * τ))) := by fun_prop
    have hcs : Continuous (fun s : ℝ => Real.exp (a * s)) := by fun_prop
    have hk2 : IntervalIntegrable (fun s => Real.exp (a * s) * h s) volume t0 t :=
      hh'.continuousOn_mul hcs.continuousOn
    have hφ0 : IntervalIntegrable
        (fun τ => a * Real.exp (-(a * τ)) * (Real.exp (a * t0) * U0)) volume t0 t :=
      (hφ.mul continuous_const).intervalIntegrable t0 t
    have T : (∫ τ in t0..t, a * Real.exp (-(a * τ)) *
          (∫ s in t0..τ, Real.exp (a * s) * h s)) =
        ∫ s in t0..t, Real.exp (a * s) * h s * (∫ τ in s..t, a * Real.exp (-(a * τ))) :=
      tri h1 hφ ((intervalIntegrable_iff_integrableOn_Ioc_of_le h1).1 hk2)
    have hA : (∫ τ in t0..t, a * Real.exp (-(a * τ)) *
          (∫ s in t0..τ, Real.exp (a * s) * h s)) =
        (∫ τ in t0..t, a * U τ) -
          ∫ τ in t0..t, a * Real.exp (-(a * τ)) * (Real.exp (a * t0) * U0) := by
      rw [← intervalIntegral.integral_sub haU hφ0]
      apply intervalIntegral.integral_congr_ae
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hae] with τ hτ hτ'
      rw [Set.uIoc_of_le h1] at hτ'
      have h3 := hτ ⟨hτ'.1, le_trans hτ'.2 h2⟩
      have h5 : (∫ s in t0..τ, Real.exp (-(a * (τ - s))) * h s) =
          Real.exp (-(a * τ)) * ∫ s in t0..τ, Real.exp (a * s) * h s := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        have h6 : Real.exp (-(a * (τ - s))) * h s =
            Real.exp (-(a * τ)) * (Real.exp (a * s) * h s) := by
          rw [hE]
          ring
        exact h6
      rw [h5, hE τ t0] at h3
      have h4 : a * Real.exp (-(a * τ)) * (∫ s in t0..τ, Real.exp (a * s) * h s) =
          a * U τ - a * Real.exp (-(a * τ)) * (Real.exp (a * t0) * U0) := by
        linear_combination (-a) * h3
      exact h4
    have hB0 : (∫ τ in t0..t, a * Real.exp (-(a * τ)) * (Real.exp (a * t0) * U0)) =
        (Real.exp (-(a * t0)) - Real.exp (-(a * t))) * (Real.exp (a * t0) * U0) := by
      rw [intervalIntegral.integral_mul_const, exp_int2]
    have hone : ∀ s : ℝ, Real.exp (a * s) * Real.exp (-(a * s)) = 1 := by
      intro s
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hB : (∫ s in t0..t, Real.exp (a * s) * h s *
          (∫ τ in s..t, a * Real.exp (-(a * τ)))) =
        (∫ s in t0..t, h s) - ∫ s in t0..t, Real.exp (-(a * (t - s))) * h s := by
      rw [← intervalIntegral.integral_sub hh' hZ]
      apply intervalIntegral.integral_congr
      intro s _
      have h4 : Real.exp (a * s) * h s * (∫ τ in s..t, a * Real.exp (-(a * τ))) =
          h s - Real.exp (-(a * (t - s))) * h s := by
        rw [exp_int2, hE t s]
        linear_combination (h s) * hone s
      exact h4
    have hX : (∫ s in t0..t, (-(a * U s) + h s)) =
        -(∫ s in t0..t, a * U s) + ∫ s in t0..t, h s := by
      rw [intervalIntegral.integral_add hn hh', intervalIntegral.integral_neg]
    rw [hA, hB0, hB] at T
    rw [hX, hE t t0]
    linear_combination (-1 : ℝ) * T - U0 * hone t0

private lemma meas_ii {β : Type*} [MeasurableSpace β] {Φ : (ℝ × β) × ℝ → ℝ}
    (hΦ : Measurable Φ) (t0 : ℝ) :
    Measurable (fun z : ℝ × β => ∫ s in t0..z.1, Φ (z, s)) := by
  have key : ∀ A : Set ((ℝ × β) × ℝ), MeasurableSet A →
      Measurable (fun z : ℝ × β => ∫ s : ℝ, A.indicator Φ (z, s)) := by
    intro A hA
    have h : StronglyMeasurable (fun z : ℝ × β => ∫ s : ℝ, A.indicator Φ (z, s)) :=
      (hΦ.indicator hA).stronglyMeasurable.integral_prod_right'
    exact h.measurable
  have hA1 : MeasurableSet {q : (ℝ × β) × ℝ | t0 < q.2 ∧ q.2 ≤ q.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hA2 : MeasurableSet {q : (ℝ × β) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ t0} :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have e : (fun z : ℝ × β => ∫ s in t0..z.1, Φ (z, s)) = fun z =>
      (∫ s : ℝ, {q : (ℝ × β) × ℝ | t0 < q.2 ∧ q.2 ≤ q.1.1}.indicator Φ (z, s)) -
        ∫ s : ℝ, {q : (ℝ × β) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ t0}.indicator Φ (z, s) := by
    funext z
    have i1 : (∫ s in Set.Ioc t0 z.1, Φ (z, s)) =
        ∫ s : ℝ, {q : (ℝ × β) × ℝ | t0 < q.2 ∧ q.2 ≤ q.1.1}.indicator Φ (z, s) :=
      (integral_indicator (f := fun s => Φ (z, s)) measurableSet_Ioc).symm
    have i2 : (∫ s in Set.Ioc z.1 t0, Φ (z, s)) =
        ∫ s : ℝ, {q : (ℝ × β) × ℝ | q.1.1 < q.2 ∧ q.2 ≤ t0}.indicator Φ (z, s) :=
      (integral_indicator (f := fun s => Φ (z, s)) measurableSet_Ioc).symm
    rw [← i1, ← i2]
    rfl
  rw [e]
  exact (key _ hA1).sub (key _ hA2)

/-- Abstract version of the equivalence along characteristics. -/
private lemma abstract_equiv {β : Type*} [MeasurableSpace β] {ρ : Measure β} [SFinite ρ]
    {t0 t1 : ℝ} {u h : ℝ → β → ℝ} {a : β → ℝ}
    (hu : Measurable (fun z : ℝ × β => u z.1 z.2))
    (hh : Measurable (fun z : ℝ × β => h z.1 z.2)) (ha : Measurable a)
    (hbd : ∀ᵐ p ∂ρ, ∃ C1 C2 : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioc t0 t1)),
      |u s p| ≤ C1 ∧ |h s p| ≤ C2) :
    (∀ t ∈ Set.Icc t0 t1, ∀ᵐ p ∂ρ,
        u t p = u t0 p + ∫ s in t0..t, (-(a p * u s p) + h s p)) ↔
      (∀ t ∈ Set.Icc t0 t1, ∀ᵐ p ∂ρ,
        u t p = Real.exp (-(a p * (t - t0))) * u t0 p +
          ∫ s in t0..t, Real.exp (-(a p * (t - s))) * h s p) := by
  have hsec : ∀ p : β, Measurable (fun s : ℝ => ((s, p) : ℝ × β)) := fun p =>
    measurable_id.prodMk measurable_const
  have hint : ∀ᵐ p ∂ρ, IntegrableOn (fun s => u s p) (Set.Ioc t0 t1) volume ∧
      IntegrableOn (fun s => h s p) (Set.Ioc t0 t1) volume := by
    filter_upwards [hbd] with p hp
    obtain ⟨C1, C2, hC⟩ := hp
    have mu : Measurable (fun s => u s p) := hu.comp (hsec p)
    have mh : Measurable (fun s => h s p) := hh.comp (hsec p)
    constructor
    · exact Integrable.mono' (integrable_const C1) mu.aestronglyMeasurable
        (hC.mono fun s hs => hs.1)
    · exact Integrable.mono' (integrable_const C2) mh.aestronglyMeasurable
        (hC.mono fun s hs => hs.2)
  -- coordinates on `(ℝ × β) × ℝ`
  have c1 : Measurable (fun r : (ℝ × β) × ℝ => ((r.2, r.1.2) : ℝ × β)) :=
    measurable_snd.prodMk (measurable_snd.comp measurable_fst)
  have ca : Measurable (fun r : (ℝ × β) × ℝ => a r.1.2) :=
    ha.comp (measurable_snd.comp measurable_fst)
  have cu : Measurable (fun r : (ℝ × β) × ℝ => u r.2 r.1.2) := hu.comp c1
  have ch : Measurable (fun r : (ℝ × β) × ℝ => h r.2 r.1.2) := hh.comp c1
  have cτ : Measurable (fun r : (ℝ × β) × ℝ => r.1.1 - r.2) :=
    (measurable_fst.comp measurable_fst).sub measurable_snd
  have m0 : Measurable (fun z : ℝ × β => u t0 z.2) :=
    hu.comp (measurable_const.prodMk measurable_snd :
      Measurable (fun z : ℝ × β => ((t0, z.2) : ℝ × β)))
  have mS : MeasurableSet {z : ℝ × β |
      u z.1 z.2 = u t0 z.2 + ∫ s in t0..z.1, (-(a z.2 * u s z.2) + h s z.2)} := by
    have i1 : Measurable (fun r : (ℝ × β) × ℝ => -(a r.1.2 * u r.2 r.1.2) + h r.2 r.1.2) :=
      ((ca.mul cu).neg).add ch
    exact measurableSet_eq_fun hu (m0.add (meas_ii i1 t0))
  have mE : MeasurableSet {z : ℝ × β |
      u z.1 z.2 = Real.exp (-(a z.2 * (z.1 - t0))) * u t0 z.2 +
        ∫ s in t0..z.1, Real.exp (-(a z.2 * (z.1 - s))) * h s z.2} := by
    have i1 : Measurable (fun r : (ℝ × β) × ℝ =>
        Real.exp (-(a r.1.2 * (r.1.1 - r.2))) * h r.2 r.1.2) :=
      (Real.measurable_exp.comp ((ca.mul cτ).neg)).mul ch
    have i2 : Measurable (fun z : ℝ × β => Real.exp (-(a z.2 * (z.1 - t0))) * u t0 z.2) :=
      (Real.measurable_exp.comp
        (((ha.comp measurable_snd).mul (measurable_fst.sub measurable_const)).neg)).mul m0
    exact measurableSet_eq_fun hu (i2.add (meas_ii i1 t0))
  constructor
  · intro H
    have hs : ∀ᵐ p ∂ρ, ∀ᵐ τ ∂(volume.restrict (Set.Ioc t0 t1)),
        u τ p = u t0 p + ∫ s in t0..τ, (-(a p * u s p) + h s p) :=
      ae_swap (P := fun z : ℝ × β =>
          u z.1 z.2 = u t0 z.2 + ∫ s in t0..z.1, (-(a z.2 * u s z.2) + h s z.2)) mS
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => H τ ⟨hτ.1.le, hτ.2⟩)
    intro t ht
    filter_upwards [H t ht, hs, hint] with p h1 h2 h3
    exact h1.trans (duh h3.1 h3.2 (Or.inl h2) ht)
  · intro H
    have hs : ∀ᵐ p ∂ρ, ∀ᵐ τ ∂(volume.restrict (Set.Ioc t0 t1)),
        u τ p = Real.exp (-(a p * (τ - t0))) * u t0 p +
          ∫ s in t0..τ, Real.exp (-(a p * (τ - s))) * h s p :=
      ae_swap (P := fun z : ℝ × β =>
          u z.1 z.2 = Real.exp (-(a z.2 * (z.1 - t0))) * u t0 z.2 +
            ∫ s in t0..z.1, Real.exp (-(a z.2 * (z.1 - s))) * h s z.2) mE
        (ae_restrict_of_forall_mem measurableSet_Ioc fun τ hτ => H τ ⟨hτ.1.le, hτ.2⟩)
    intro t ht
    filter_upwards [H t ht, hs, hint] with p h1 h2 h3
    exact h1.trans (duh h3.1 h3.2 (Or.inr h2) ht).symm

/-! ### Joint measurability of the collision operators -/

private lemma cont_inn :
    Continuous (fun z : (Vel × Vel) × Vel => (inner ℝ (z.1.1 - z.1.2) z.2 : ℝ)) := by
  first
    | fun_prop
    | exact Continuous.inner (by fun_prop) (by fun_prop)

private lemma cont_post :
    Continuous (fun z : (Vel × Vel) × Vel => elasticPostVel z.1.1 z.1.2 z.2) := by
  have c1 : Continuous (fun z : (Vel × Vel) × Vel => z.1.1) := continuous_fst.comp continuous_fst
  have c3 : Continuous (fun z : (Vel × Vel) × Vel => z.2) := continuous_snd
  exact c1.sub (cont_inn.smul c3)

private lemma cont_postStar :
    Continuous (fun z : (Vel × Vel) × Vel => elasticPostVelStar z.1.1 z.1.2 z.2) := by
  have c2 : Continuous (fun z : (Vel × Vel) × Vel => z.1.2) := continuous_snd.comp continuous_fst
  have c3 : Continuous (fun z : (Vel × Vel) × Vel => z.2) := continuous_snd
  exact c2.add (cont_inn.smul c3)

section Meas

variable {α : Type*} [MeasurableSpace α]

private lemma meas_two {Ψ : ((α × Vel) × Vel) × Vel → ℝ} (h : Measurable Ψ) :
    Measurable (fun p : α × Vel =>
      (1 / 4 : ℝ) * ∫ w : Vel, (∫ σ : Vel, Ψ ((p, w), σ) ∂(sphereSurfaceMeasure 3))) := by
  have h2 : StronglyMeasurable (fun r : (α × Vel) × Vel =>
      ∫ σ : Vel, Ψ (r, σ) ∂(sphereSurfaceMeasure 3)) :=
    h.stronglyMeasurable.integral_prod_right'
  have h3 : StronglyMeasurable (fun p : α × Vel =>
      ∫ w : Vel, (∫ σ : Vel, Ψ ((p, w), σ) ∂(sphereSurfaceMeasure 3))) :=
    h2.integral_prod_right'
  exact h3.measurable.const_mul _

private lemma meas_triple :
    Measurable (fun r : ((α × Vel) × Vel) × Vel => (((r.1.1.2, r.1.2), r.2) : (Vel × Vel) × Vel)) :=
  ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk
    (measurable_snd.comp measurable_fst)).prodMk measurable_snd

private lemma meas_par : Measurable (fun r : ((α × Vel) × Vel) × Vel => r.1.1.1) :=
  measurable_fst.comp (measurable_fst.comp measurable_fst)

private lemma meas_absinn :
    Measurable (fun r : ((α × Vel) × Vel) × Vel => |(inner ℝ (r.1.1.2 - r.1.2) r.2 : ℝ)|) :=
  continuous_abs.measurable.comp (cont_inn.measurable.comp meas_triple)

variable {G H : α → Vel → ℝ}

private lemma meas_atPost (hG : Measurable (fun p : α × Vel => G p.1 p.2)) :
    Measurable (fun r : ((α × Vel) × Vel) × Vel =>
      G r.1.1.1 (elasticPostVel r.1.1.2 r.1.2 r.2)) :=
  hG.comp (meas_par.prodMk (cont_post.measurable.comp meas_triple))

private lemma meas_atPostStar (hG : Measurable (fun p : α × Vel => G p.1 p.2)) :
    Measurable (fun r : ((α × Vel) × Vel) × Vel =>
      G r.1.1.1 (elasticPostVelStar r.1.1.2 r.1.2 r.2)) :=
  hG.comp (meas_par.prodMk (cont_postStar.measurable.comp meas_triple))

private lemma meas_atV (hG : Measurable (fun p : α × Vel => G p.1 p.2)) :
    Measurable (fun r : ((α × Vel) × Vel) × Vel => G r.1.1.1 r.1.1.2) :=
  hG.comp (measurable_fst.comp measurable_fst)

private lemma meas_atW (hG : Measurable (fun p : α × Vel => G p.1 p.2)) :
    Measurable (fun r : ((α × Vel) × Vel) × Vel => G r.1.1.1 r.1.2) :=
  hG.comp (meas_par.prodMk (measurable_snd.comp measurable_fst))

private lemma meas_QP (hG : Measurable (fun p : α × Vel => G p.1 p.2))
    (hH : Measurable (fun p : α × Vel => H p.1 p.2)) :
    Measurable (fun p : α × Vel => boltzmannQPlus (G p.1) (H p.1) p.2) :=
  meas_two (Ψ := fun r : ((α × Vel) × Vel) × Vel =>
    |(inner ℝ (r.1.1.2 - r.1.2) r.2 : ℝ)| *
      (G r.1.1.1 (elasticPostVel r.1.1.2 r.1.2 r.2) *
          H r.1.1.1 (elasticPostVelStar r.1.1.2 r.1.2 r.2) +
        H r.1.1.1 (elasticPostVel r.1.1.2 r.1.2 r.2) *
          G r.1.1.1 (elasticPostVelStar r.1.1.2 r.1.2 r.2)))
    (meas_absinn.mul (((meas_atPost hG).mul (meas_atPostStar hH)).add
      ((meas_atPost hH).mul (meas_atPostStar hG))))
private lemma meas_Q (hG : Measurable (fun p : α × Vel => G p.1 p.2))
    (hH : Measurable (fun p : α × Vel => H p.1 p.2)) :
    Measurable (fun p : α × Vel => boltzmannQ (G p.1) (H p.1) p.2) :=
  meas_two (Ψ := fun r : ((α × Vel) × Vel) × Vel =>
    |(inner ℝ (r.1.1.2 - r.1.2) r.2 : ℝ)| *
      (G r.1.1.1 (elasticPostVel r.1.1.2 r.1.2 r.2) *
          H r.1.1.1 (elasticPostVelStar r.1.1.2 r.1.2 r.2) +
        H r.1.1.1 (elasticPostVel r.1.1.2 r.1.2 r.2) *
          G r.1.1.1 (elasticPostVelStar r.1.1.2 r.1.2 r.2) -
        G r.1.1.1 r.1.1.2 * H r.1.1.1 r.1.2 - H r.1.1.1 r.1.1.2 * G r.1.1.1 r.1.2))
    (meas_absinn.mul (((((meas_atPost hG).mul (meas_atPostStar hH)).add
      ((meas_atPost hH).mul (meas_atPostStar hG))).sub
        ((meas_atV hG).mul (meas_atW hH))).sub ((meas_atV hH).mul (meas_atW hG))))

private lemma meas_cf (hG : Measurable (fun p : α × Vel => G p.1 p.2)) :
    Measurable (fun p : α × Vel => collFreq (G p.1) p.2) := by
  have h1 : Measurable (fun r : (α × Vel) × Vel => ‖r.1.2 - r.2‖ * G r.1.1 r.2) :=
    (((measurable_snd.comp measurable_fst).sub measurable_snd).norm).mul
      (hG.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
  have h2 : StronglyMeasurable (fun p : α × Vel => ∫ w : Vel, ‖p.2 - w‖ * G p.1 w) :=
    h1.stronglyMeasurable.integral_prod_right'
  exact h2.measurable.const_mul Real.pi

end Meas

/-! ### Gaussian-dominated functions and the collision integrals -/

private lemma rad1 : (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) = 1 / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (1 : ℝ))
    (by norm_num) (by norm_num)
  have e : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [e, Real.Gamma_one] at h
  have k : (∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (1 : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    show r * Real.exp (-r ^ 2) = r ^ (1 : ℝ) * Real.exp (-r ^ (2 : ℝ))
    rw [Real.rpow_one, Real.rpow_two]
  rw [k, h]
  norm_num

private lemma rad3 : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r * Real.exp (-r ^ 2))) = 1 / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (3 : ℝ))
    (by norm_num) (by norm_num)
  have e : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
  have g2 : Real.Gamma 2 = 1 := by
    have h2 := Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [one_add_one_eq_two, Real.Gamma_one, one_mul] at h2
    exact h2
  rw [e, g2] at h
  have k : (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (r * Real.exp (-r ^ 2))) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ (3 : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    show r ^ 2 * (r * Real.exp (-r ^ 2)) = r ^ (3 : ℝ) * Real.exp (-r ^ (2 : ℝ))
    have h3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
    rw [h3, Real.rpow_two]
    ring
  rw [k, h]
  norm_num

private lemma rad_ball :
    (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (if r < 1 then (1 : ℝ) else 0)) = 1 / 3 := by
  have e : ∀ r : ℝ, r ^ 2 * (if r < 1 then (1 : ℝ) else 0) =
      (Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2) r := by
    intro r
    by_cases h : r < 1 <;> simp [Set.indicator, h]
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (r ^ 2) r := by
    intro r _
    refine ((hasDerivAt_pow 3 r).div_const 3).congr_deriv ?_
    first
      | (norm_num; done)
      | (push_cast; ring)
      | (simp; ring)
  have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
  have h4 : (∫ r in (0 : ℝ)..1, r ^ 2) = (1 : ℝ) ^ 3 / 3 - (0 : ℝ) ^ 3 / 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  calc (∫ r in Set.Ioi (0 : ℝ), r ^ 2 * (if r < 1 then (1 : ℝ) else 0))
      = ∫ r in Set.Ioi (0 : ℝ), (Set.Iio (1 : ℝ)).indicator (fun r => r ^ 2) r :=
        integral_congr_ae (Filter.Eventually.of_forall e)
    _ = ∫ r in Set.Ioi (0 : ℝ) ∩ Set.Iio 1, r ^ 2 := setIntegral_indicator measurableSet_Iio
    _ = ∫ r in Set.Ioo (0 : ℝ) 1, r ^ 2 := by rw [Set.Ioi_inter_Iio]
    _ = ∫ r in Set.Ioc (0 : ℝ) 1, r ^ 2 := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ r in (0 : ℝ)..1, r ^ 2 := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = 1 / 3 := by
        rw [h4]
        norm_num

private noncomputable def gf (i : Fin 3) (t : ℝ) : ℝ :=
  (if i = 0 then |t| else 1) * Real.exp (-t ^ 2)

private lemma gf0 (t : ℝ) : gf 0 t = |t| * Real.exp (-t ^ 2) := by simp [gf]

private lemma gf1 (t : ℝ) : gf 1 t = Real.exp (-t ^ 2) := by simp [gf]

private lemma gf2 (t : ℝ) : gf 2 t = Real.exp (-t ^ 2) := by simp [gf]

private lemma gf0_int : ∫ t : ℝ, gf 0 t = 1 := by
  have h1 : ∀ t : ℝ, gf 0 t = |t| * Real.exp (-|t| ^ 2) := by
    intro t
    rw [gf0, sq_abs]
  calc ∫ t : ℝ, gf 0 t = ∫ t : ℝ, |t| * Real.exp (-|t| ^ 2) :=
        integral_congr_ae (Filter.Eventually.of_forall h1)
    _ = 2 * ∫ r in Set.Ioi (0 : ℝ), r * Real.exp (-r ^ 2) :=
        integral_comp_abs (f := fun r : ℝ => r * Real.exp (-r ^ 2))
    _ = 1 := by
        rw [rad1]
        norm_num

private lemma gauss_one : ∫ t : ℝ, Real.exp (-t ^ 2) = Real.sqrt Real.pi := by
  have h := integral_gaussian 1
  rw [div_one] at h
  have k : (∫ t : ℝ, Real.exp (-t ^ 2)) = ∫ t : ℝ, Real.exp (-1 * t ^ 2) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    show Real.exp (-t ^ 2) = Real.exp (-1 * t ^ 2)
    rw [neg_one_mul]
  rw [k, h]

private lemma meas_absGauss :
    Measurable (fun x : Vel => |x 0| * Real.exp (-‖x‖ ^ 2)) := by
  have hE : Continuous (fun x : Vel => Real.exp (-‖x‖ ^ 2)) := by fun_prop
  exact (continuous_abs.measurable.comp meas_coord0).mul hE.measurable

private lemma gauss_abs0 : ∫ x : Vel, |x 0| * Real.exp (-‖x‖ ^ 2) = Real.pi := by
  have mp := PiLp.volume_preserving_toLp (Fin 3)
  have hm : (∫ x : Vel, |x 0| * Real.exp (-‖x‖ ^ 2)) =
      ∫ y : Fin 3 → ℝ,
        |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) := by
    first
      | exact (mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
          (fun x : Vel => |x 0| * Real.exp (-‖x‖ ^ 2))).symm
      | (have h := integral_map (μ := (volume : Measure (Fin 3 → ℝ)))
          mp.measurable.aemeasurable meas_absGauss.aestronglyMeasurable
         rw [mp.map_eq] at h
         exact h)
  have e : ∀ y : Fin 3 → ℝ,
      |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) =
        ∏ i, gf i (y i) := by
    intro y
    have n : ‖(WithLp.toLp 2 y : Vel)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y : Vel)
      rw [Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact h
    have x : Real.exp (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =
        Real.exp (-y 0 ^ 2) * Real.exp (-y 1 ^ 2) * Real.exp (-y 2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    show |y 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) = ∏ i, gf i (y i)
    rw [n, x, Fin.prod_univ_three, gf0, gf1, gf2]
    ring
  have hP : (∫ y : Fin 3 → ℝ, ∏ i, gf i (y i)) = ∏ i, ∫ t : ℝ, gf i t := by
    first
      | exact integral_fintype_prod_volume_eq_prod gf
      | exact integral_fintype_prod_volume_eq_prod (Fin 3) gf
      | exact integral_fintype_prod_volume_eq_prod _ _
  have i1 : ∫ t : ℝ, gf 1 t = Real.sqrt Real.pi :=
    (integral_congr_ae (Filter.Eventually.of_forall gf1)).trans gauss_one
  have i2 : ∫ t : ℝ, gf 2 t = Real.sqrt Real.pi :=
    (integral_congr_ae (Filter.Eventually.of_forall gf2)).trans gauss_one
  have hE : (∫ y : Fin 3 → ℝ,
      |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2)) =
      ∫ y : Fin 3 → ℝ, ∏ i, gf i (y i) :=
    integral_congr_ae (Filter.Eventually.of_forall e)
  rw [hm, hE, hP, Fin.prod_univ_three, gf0_int, i1, i2, one_mul, Real.mul_self_sqrt Real.pi_pos.le]

/-- Polar coordinates for products of an angular and a radial function. -/
private lemma polar (G : Vel → ℝ) (k : ℝ → ℝ) :
    ∫ x : Vel, G (‖x‖⁻¹ • x) * k ‖x‖ =
      (∫ s : Metric.sphere (0 : Vel) 1, G s.1 ∂((volume : Measure Vel).toSphere)) *
        ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * k r := by
  have hd : Module.finrank ℝ Vel - 1 = 2 := by
    have h : Module.finrank ℝ Vel = 3 := by
      first
        | exact finrank_euclideanSpace_fin
        | simp
    omega
  have MP : MeasurePreserving (homeomorphUnitSphereProd Vel)
      (Measure.comap Subtype.val (volume : Measure Vel))
      ((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
    first
      | (rw [hd] at h; exact h)
      | simpa [hd] using h
  have hs : MeasurableSet ({(0 : Vel)}ᶜ : Set Vel) := (measurableSet_singleton (0 : Vel)).compl
  have h0 : (volume : Measure Vel).restrict ({(0 : Vel)}ᶜ : Set Vel) = volume := by
    first
      | exact restrict_compl_singleton _
      | exact Measure.restrict_compl_singleton _
      | exact Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (measure_singleton _))
  have A : (∫ x : ({(0 : Vel)}ᶜ : Set Vel), G (‖x.1‖⁻¹ • x.1) * k ‖x.1‖
        ∂(Measure.comap Subtype.val (volume : Measure Vel))) =
      ∫ x in ({(0 : Vel)}ᶜ : Set Vel), G (‖x‖⁻¹ • x) * k ‖x‖ :=
    integral_subtype_comap hs (fun x : Vel => G (‖x‖⁻¹ • x) * k ‖x‖)
  have B : (∫ x : ({(0 : Vel)}ᶜ : Set Vel), G (‖x.1‖⁻¹ • x.1) * k ‖x.1‖
        ∂(Measure.comap Subtype.val (volume : Measure Vel))) =
      ∫ p : Metric.sphere (0 : Vel) 1 × Set.Ioi (0 : ℝ), G p.1.1 * k p.2.1
        ∂((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := MP.integral_comp (homeomorphUnitSphereProd Vel).measurableEmbedding
      (fun p : Metric.sphere (0 : Vel) 1 × Set.Ioi (0 : ℝ) => G p.1.1 * k p.2.1)
    refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)) h
    first
      | rfl
      | simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
      | simp
  have C : (∫ p : Metric.sphere (0 : Vel) 1 × Set.Ioi (0 : ℝ), G p.1.1 * k p.2.1
        ∂((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2))) =
      (∫ s : Metric.sphere (0 : Vel) 1, G s.1 ∂((volume : Measure Vel).toSphere)) *
        ∫ r : Set.Ioi (0 : ℝ), k r.1 ∂(Measure.volumeIoiPow 2) :=
    integral_prod_mul (fun s : Metric.sphere (0 : Vel) 1 => G s.1)
      (fun r : Set.Ioi (0 : ℝ) => k r.1)
  have hm : Measurable (fun r : Set.Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ 2)) :=
    measurable_real_toNNReal.comp (measurable_subtype_coe.pow_const 2)
  have X : (∫ r : Set.Ioi (0 : ℝ), k r.1
        ∂((Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
          (fun r : Set.Ioi (0 : ℝ) => ((Real.toNNReal (r.1 ^ 2) : NNReal) : ℝ≥0∞)))) =
      ∫ r : Set.Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ)) :=
    integral_withDensity_eq_integral_smul hm _
  have Y : (∫ r : Set.Ioi (0 : ℝ), k r.1 ∂(Measure.volumeIoiPow 2)) =
      ∫ r : Set.Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ)) := by
    first
      | exact X
      | (simp only [Measure.volumeIoiPow, ENNReal.ofReal]; exact X)
      | (unfold Measure.volumeIoiPow; exact X)
  have Z : (∫ r : Set.Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ))) =
      ∫ r in Set.Ioi (0 : ℝ), Real.toNNReal (r ^ 2) • k r :=
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ 2) • k r)
  have W : (∫ r in Set.Ioi (0 : ℝ), Real.toNNReal (r ^ 2) • k r) =
      ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * k r := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    show Real.toNNReal (r ^ 2) • k r = r ^ 2 * k r
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
  rw [h0] at A
  rw [← A, B, C, Y, Z, W]

private lemma sph_int {G : Vel → ℝ} (hG : Measurable G) :
    ∫ σ : Vel, G σ ∂(sphereSurfaceMeasure 3) =
      3 * ∫ x : Vel, G (‖x‖⁻¹ • x) * (if ‖x‖ < 1 then (1 : ℝ) else 0) := by
  have hπ : Measurable (fun x : Vel => ‖x‖⁻¹ • x) := measurable_norm.inv.smul measurable_id
  have h3 : (ENNReal.ofReal ((3 : ℕ) : ℝ)).toReal = 3 :=
    (ENNReal.toReal_ofReal (by norm_num)).trans (by norm_num)
  have hms : MeasurableSet (puncturedUnitBall 3) := by
    rw [puncturedUnitBall_def]
    exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton (0 : Vel)).compl
  have key : (∫ x in puncturedUnitBall 3, G (‖x‖⁻¹ • x)) =
      ∫ x : Vel, G (‖x‖⁻¹ • x) * (if ‖x‖ < 1 then (1 : ℝ) else 0) := by
    rw [← integral_indicator hms]
    apply integral_congr_ae
    have hne : ∀ᵐ x : Vel, x ∈ ({(0 : Vel)}ᶜ : Set Vel) :=
      compl_mem_ae_iff.2 (measure_singleton (0 : Vel))
    filter_upwards [hne] with x hx
    have hx0 : x ≠ 0 := hx
    by_cases h : ‖x‖ < 1
    · have hmem : x ∈ puncturedUnitBall 3 := mem_puncturedUnitBall.2 ⟨h, hx0⟩
      rw [Set.indicator_of_mem hmem, if_pos h, mul_one]
    · have hmem : x ∉ puncturedUnitBall 3 := fun hm => h (mem_puncturedUnitBall.1 hm).1
      rw [if_neg h, mul_zero]
      simp [Set.indicator, hmem, h]
  rw [sphereSurfaceMeasure_def, integral_smul_measure,
    integral_map hπ.aemeasurable hG.aestronglyMeasurable, h3, smul_eq_mul, key]

private lemma gauss_inner (z : Vel) :
    ∫ x : Vel, |(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2) = ‖z‖ * Real.pi := by
  have hnorm : ‖z‖ = ‖‖z‖ • e1‖ := by
    rw [norm_smul, norm_e1, norm_norm, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R z = ‖z‖ • e1 :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  have hin : ∀ y : Vel, (inner ℝ (‖z‖ • e1) y : ℝ) = ‖z‖ * y 0 := by
    intro y
    have h : (inner ℝ e1 y : ℝ) = y 0 := by
      unfold e1
      simp [EuclideanSpace.inner_single_left]
    rw [real_inner_smul_left, h]
  have mp := R.measurePreserving
  have hm : (∫ x : Vel, ‖z‖ * (|(R x) 0| * Real.exp (-‖R x‖ ^ 2))) =
      ∫ x : Vel, ‖z‖ * (|x 0| * Real.exp (-‖x‖ ^ 2)) := by
    first
      | exact mp.integral_comp R.toHomeomorph.measurableEmbedding
          (fun x : Vel => ‖z‖ * (|x 0| * Real.exp (-‖x‖ ^ 2)))
      | (have h := integral_map (μ := (volume : Measure Vel)) mp.measurable.aemeasurable
          (meas_absGauss.const_mul ‖z‖).aestronglyMeasurable
         rw [mp.map_eq] at h
         exact h.symm)
  have pt : ∀ x : Vel, |(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2) =
      ‖z‖ * (|(R x) 0| * Real.exp (-‖R x‖ ^ 2)) := by
    intro x
    have h1 : (inner ℝ (R z) (R x) : ℝ) = inner ℝ z x := R.inner_map_map z x
    rw [hR, hin] at h1
    rw [R.norm_map, ← h1, abs_mul, abs_of_nonneg (norm_nonneg z)]
    ring
  refine (integral_congr_ae (Filter.Eventually.of_forall pt)).trans (hm.trans ?_)
  rw [integral_const_mul, gauss_abs0]

/-- The hard-sphere angular integral: `∫_{S²} |z·σ| dσ = 2π|z|`. -/
lemma integral_abs_inner_sphere (z : Vel) :
    ∫ σ : Vel, |(inner ℝ z σ : ℝ)| ∂(sphereSurfaceMeasure 3) = 2 * Real.pi * ‖z‖ := by
  have hc : Continuous (fun x : Vel => (inner ℝ z x : ℝ)) := by
    first
      | fun_prop
      | exact (innerSL ℝ z).continuous
  have hG : Measurable (fun x : Vel => |(inner ℝ z x : ℝ)|) :=
    continuous_abs.measurable.comp hc.measurable
  have hS := sph_int hG
  have P1 := polar (fun x : Vel => |(inner ℝ z x : ℝ)|) (fun r => if r < 1 then (1 : ℝ) else 0)
  have P2 := polar (fun x : Vel => |(inner ℝ z x : ℝ)|) (fun r => r * Real.exp (-r ^ 2))
  have pt : ∀ x : Vel, |(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2) =
      |(inner ℝ z (‖x‖⁻¹ • x) : ℝ)| * (‖x‖ * Real.exp (-‖x‖ ^ 2)) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      rw [real_inner_smul_right, abs_mul, abs_of_nonneg (inv_nonneg.2 (norm_nonneg x))]
      calc |(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2)
          = 1 * (|(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2)) := (one_mul _).symm
        _ = (‖x‖⁻¹ * ‖x‖) * (|(inner ℝ z x : ℝ)| * Real.exp (-‖x‖ ^ 2)) := by
            rw [inv_mul_cancel₀ hn]
        _ = ‖x‖⁻¹ * |(inner ℝ z x : ℝ)| * (‖x‖ * Real.exp (-‖x‖ ^ 2)) := by ring
  have Q1 := (gauss_inner z).symm.trans
    ((integral_congr_ae (Filter.Eventually.of_forall pt)).trans P2)
  have Q2 := hS.trans (congrArg (fun t : ℝ => 3 * t) P1)
  simp only [rad3] at Q1
  simp only [rad_ball] at Q2
  linear_combination Q2 - 2 * Q1

private lemma maxw_eq {U : EulerState} (h0 : U.bulkVel = 0) (v : Vel) :
    localMaxwellian U v = U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
      Real.exp (-(1 / (2 * U.temp) * ‖v‖ ^ 2)) := by
  have e : -(‖v‖ ^ 2) / (2 * U.temp) = -(1 / (2 * U.temp) * ‖v‖ ^ 2) := by ring
  unfold localMaxwellian
  rw [h0, zero_smul, sub_zero, e]

private lemma gauss_int {q : ℝ} (hq : 0 < q) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := by
  have hqi : 0 < q⁻¹ := inv_pos.2 hq
  obtain ⟨U, hUdef⟩ : ∃ U : EulerState, U = ⟨1, 0, (3 / 4) * q⁻¹⟩ := ⟨_, rfl⟩
  have hT : U.temp = (1 / 2) * q⁻¹ := by
    rw [hUdef]
    show (2 * 1 * ((3 / 4) * q⁻¹) - (0 : ℝ) ^ 2) / (3 * 1 ^ 2) = (1 / 2) * q⁻¹
    ring
  have hρ : U.ρ = 1 := by rw [hUdef]
  have hU : U.IsPhysical := by
    rw [hUdef]
    refine ⟨?_, ?_⟩
    · show (0 : ℝ) < 1
      norm_num
    · show (0 : ℝ) ^ 2 < 2 * 1 * ((3 / 4) * q⁻¹)
      have e : (0 : ℝ) ^ 2 = 0 := by norm_num
      rw [e]
      linarith
  have h0 : U.bulkVel = 0 := by
    rw [hUdef]
    show (0 : ℝ) / 1 = 0
    norm_num
  have hbr : 0 < velBracket v := Real.sqrt_pos.2 (by positivity)
  have hpos : 0 < collFreq (localMaxwellian U) v :=
    lt_of_lt_of_le (mul_pos (nuLowerConst_pos hU) hbr) (lem_nu_bounds hU h0 v).1
  have hi : Integrable (fun w : Vel => ‖v - w‖ * localMaxwellian U w) := by
    by_contra hn
    have h1 : collFreq (localMaxwellian U) v = 0 := by
      unfold collFreq
      rw [integral_undef hn, mul_zero]
    linarith
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc, hρ, hT]
    positivity
  have hcoef : 1 / (2 * U.temp) = q := by
    rw [hT]
    have e : 2 * ((1 / 2) * q⁻¹) = q⁻¹ := by ring
    rw [e, one_div, inv_inv]
  refine (hi.const_mul c⁻¹).congr (Filter.Eventually.of_forall fun w => ?_)
  show c⁻¹ * (‖v - w‖ * localMaxwellian U w) = ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))
  rw [maxw_eq h0 w, ← hc, hcoef]
  calc c⁻¹ * (‖v - w‖ * (c * Real.exp (-(q * ‖w‖ ^ 2))))
      = (c⁻¹ * c) * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := by ring
    _ = ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2)) := by
        rw [inv_mul_cancel₀ hcpos.ne', one_mul]

private noncomputable def gL (q : ℝ) (v : Vel) : ℝ :=
  ∫ w : Vel, ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))

private noncomputable def sphK : ℝ := (sphereSurfaceMeasure 3).real Set.univ

private lemma meas_gL (q : ℝ) : Measurable (gL q) := by
  have h1 : Continuous (fun z : Vel × Vel => ‖z.1 - z.2‖ * Real.exp (-(q * ‖z.2‖ ^ 2))) := by
    fun_prop
  have h2 : StronglyMeasurable (fun v : Vel =>
      ∫ w : Vel, ‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) :=
    h1.measurable.stronglyMeasurable.integral_prod_right'
  exact h2.measurable

private lemma int_two {q : ℝ} (hq : 0 < q) (v : Vel) {Φ : Vel → Vel → ℝ}
    (hΦ : Measurable (fun z : Vel × Vel => Φ z.1 z.2)) {C : ℝ}
    (hb : ∀ w σ : Vel, ‖σ‖ = 1 → |Φ w σ| ≤ C * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2)))) :
    ((∀ w, Integrable (Φ w) (sphereSurfaceMeasure 3)) ∧
      Integrable (fun w : Vel => ∫ σ : Vel, Φ w σ ∂(sphereSurfaceMeasure 3))) ∧
      |∫ w : Vel, (∫ σ : Vel, Φ w σ ∂(sphereSurfaceMeasure 3))| ≤ C * sphK * gL q v := by
  have hin : ∀ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
      ‖Φ w σ‖ ≤ C * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := fun w =>
    (ae_norm_eq_one_sphereSurfaceMeasure (d := 3)).mono fun σ hσ => by
      rw [Real.norm_eq_abs]
      exact hb w σ hσ
  have h2 : ∀ w : Vel, ‖∫ σ : Vel, Φ w σ ∂(sphereSurfaceMeasure 3)‖ ≤
      C * sphK * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := fun w =>
    (norm_integral_le_of_norm_le_const (hin w)).trans (le_of_eq (by unfold sphK; ring))
  have hbi : Integrable (fun w : Vel => C * sphK * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2)))) :=
    (gauss_int hq v).const_mul (C * sphK)
  have hsm : StronglyMeasurable (fun w : Vel => ∫ σ : Vel, Φ w σ ∂(sphereSurfaceMeasure 3)) :=
    hΦ.stronglyMeasurable.integral_prod_right'
  refine ⟨⟨fun w => ?_, ?_⟩, ?_⟩
  · have hm : Measurable (fun σ : Vel => Φ w σ) :=
      hΦ.comp (measurable_const.prodMk measurable_id :
        Measurable (fun σ : Vel => ((w, σ) : Vel × Vel)))
    exact Integrable.mono' (integrable_const _) hm.aestronglyMeasurable (hin w)
  · exact Integrable.mono' hbi hsm.aestronglyMeasurable (Filter.Eventually.of_forall h2)
  · have h3 := norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall h2)
    rw [integral_const_mul, Real.norm_eq_abs] at h3
    exact h3

private def Dec (q A : ℝ) (f : Vel → ℝ) : Prop :=
  Measurable f ∧ ∀ v, |f v| ≤ A * Real.exp (-(q * ‖v‖ ^ 2))

private lemma abs_add2 (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

private lemma two_bd {q A B x y a b m n : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : |x| ≤ A * Real.exp (-(q * a ^ 2))) (hy : |y| ≤ B * Real.exp (-(q * b ^ 2)))
    (hab : a ^ 2 + b ^ 2 = m ^ 2 + n ^ 2) :
    |x * y| ≤ A * B * Real.exp (-(q * n ^ 2)) := by
  have e : Real.exp (-(q * (a ^ 2 + b ^ 2))) =
      Real.exp (-(q * a ^ 2)) * Real.exp (-(q * b ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [abs_mul]
  calc |x| * |y| ≤ (A * Real.exp (-(q * a ^ 2))) * (B * Real.exp (-(q * b ^ 2))) :=
        mul_le_mul hx hy (abs_nonneg _) (mul_nonneg hA (Real.exp_pos _).le)
    _ = A * B * Real.exp (-(q * (a ^ 2 + b ^ 2))) := by
        rw [e]
        ring
    _ ≤ A * B * Real.exp (-(q * n ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (mul_nonneg hA hB)
        rw [hab]
        nlinarith [mul_nonneg hq.le (sq_nonneg m)]

private lemma ker_bd {v w σ : Vel} (hσ : ‖σ‖ = 1) {c E S : ℝ} (hS : |S| ≤ c * E) :
    |(|(inner ℝ (v - w) σ : ℝ)| * S)| ≤ c * (‖v - w‖ * E) := by
  have h1 : |(inner ℝ (v - w) σ : ℝ)| ≤ ‖v - w‖ := by
    have h := abs_real_inner_le_norm (v - w) σ
    rw [hσ, mul_one] at h
    exact h
  rw [abs_mul, abs_abs]
  calc |(inner ℝ (v - w) σ : ℝ)| * |S| ≤ ‖v - w‖ * (c * E) :=
        mul_le_mul h1 hS (abs_nonneg _) (norm_nonneg _)
    _ = c * (‖v - w‖ * E) := by ring

private noncomputable def kP (f g : Vel → ℝ) (v w σ : Vel) : ℝ :=
  |(inner ℝ (v - w) σ : ℝ)| *
    (f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ) +
      g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ))

private noncomputable def kM (f g : Vel → ℝ) (v w σ : Vel) : ℝ :=
  |(inner ℝ (v - w) σ : ℝ)| * (f v * g w + g v * f w)

private lemma meas_fix (v : Vel) :
    Measurable (fun z : Vel × Vel => (((v, z.1), z.2) : (Vel × Vel) × Vel)) :=
  (measurable_const.prodMk measurable_fst).prodMk measurable_snd

private lemma kP_int {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    ((∀ w, Integrable (kP f g v w) (sphereSurfaceMeasure 3)) ∧
      Integrable (fun w : Vel => ∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3))) ∧
      |∫ w : Vel, (∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3))| ≤
        2 * (A * B) * sphK * gL q v := by
  refine int_two hq v ?_ ?_
  · have p1 : Measurable (fun z : Vel × Vel => elasticPostVel v z.1 z.2) :=
      cont_post.measurable.comp (meas_fix v)
    have p2 : Measurable (fun z : Vel × Vel => elasticPostVelStar v z.1 z.2) :=
      cont_postStar.measurable.comp (meas_fix v)
    have p3 : Measurable (fun z : Vel × Vel => |(inner ℝ (v - z.1) z.2 : ℝ)|) :=
      continuous_abs.measurable.comp (cont_inn.measurable.comp (meas_fix v))
    exact p3.mul (((hf.1.comp p1).mul (hg.1.comp p2)).add ((hg.1.comp p1).mul (hf.1.comp p2)))
  · intro w σ hσ
    have hE := norm_sq_elasticPostVel_add_norm_sq v w hσ
    have h1 := two_bd hq hA hB (hf.2 (elasticPostVel v w σ)) (hg.2 (elasticPostVelStar v w σ)) hE
    have h2 := two_bd hq hB hA (hg.2 (elasticPostVel v w σ)) (hf.2 (elasticPostVelStar v w σ)) hE
    refine ker_bd hσ ((abs_add2 _ _).trans ?_)
    linarith

private lemma kM_int {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    ((∀ w, Integrable (kM f g v w) (sphereSurfaceMeasure 3)) ∧
      Integrable (fun w : Vel => ∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3))) ∧
      |∫ w : Vel, (∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3))| ≤
        2 * (A * B) * sphK * gL q v := by
  refine int_two hq v ?_ ?_
  · have p3 : Measurable (fun z : Vel × Vel => |(inner ℝ (v - z.1) z.2 : ℝ)|) :=
      continuous_abs.measurable.comp (cont_inn.measurable.comp (meas_fix v))
    exact p3.mul (((hg.1.comp measurable_fst).const_mul (f v)).add
      ((hf.1.comp measurable_fst).const_mul (g v)))
  · intro w σ hσ
    have h1 := two_bd hq hA hB (hf.2 v) (hg.2 w) rfl
    have h2 := two_bd hq hB hA (hg.2 v) (hf.2 w) rfl
    refine ker_bd hσ ((abs_add2 _ _).trans ?_)
    linarith

private lemma lin3 {γ : Type*} [MeasurableSpace γ] {m : Measure γ} {f f1 f2 f3 : γ → ℝ}
    (h1 : Integrable f1 m) (h2 : Integrable f2 m) (h3 : Integrable f3 m)
    (h : ∀ x, f x = f1 x + 2 * f2 x + f3 x) :
    ∫ x, f x ∂m = (∫ x, f1 x ∂m) + 2 * (∫ x, f2 x ∂m) + ∫ x, f3 x ∂m := by
  have a2 : Integrable (fun x => 2 * f2 x) m := h2.const_mul 2
  have a1 : Integrable (fun x => f1 x + 2 * f2 x) m := h1.add a2
  calc ∫ x, f x ∂m = ∫ x, ((f1 x + 2 * f2 x) + f3 x) ∂m :=
        integral_congr_ae (Filter.Eventually.of_forall h)
    _ = (∫ x, (f1 x + 2 * f2 x) ∂m) + ∫ x, f3 x ∂m := integral_add a1 h3
    _ = ((∫ x, f1 x ∂m) + ∫ x, 2 * f2 x ∂m) + ∫ x, f3 x ∂m := by rw [integral_add h1 a2]
    _ = (∫ x, f1 x ∂m) + 2 * (∫ x, f2 x ∂m) + ∫ x, f3 x ∂m := by rw [integral_const_mul]

private lemma Q_eq_sub {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    boltzmannQ f g v = boltzmannQPlus f g v - boltzmannQMinus f g v := by
  obtain ⟨⟨P1, P2⟩, _⟩ := kP_int hq hA hB hf hg v
  obtain ⟨⟨M1, M2⟩, _⟩ := kM_int hq hA hB hf hg v
  have e : ∀ w : Vel, (∫ σ : Vel, |(inner ℝ (v - w) σ : ℝ)| *
      (f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ) +
        g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) -
        f v * g w - g v * f w) ∂(sphereSurfaceMeasure 3)) =
      (∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3)) -
        ∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3) := by
    intro w
    rw [← integral_sub (P1 w) (M1 w)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun σ => ?_)
    simp only [kP, kM]
    ring
  have e2 : (∫ w : Vel, (∫ σ : Vel, |(inner ℝ (v - w) σ : ℝ)| *
      (f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ) +
        g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) -
        f v * g w - g v * f w) ∂(sphereSurfaceMeasure 3))) =
      (∫ w : Vel, (∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3))) -
        ∫ w : Vel, (∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3)) :=
    (integral_congr_ae (Filter.Eventually.of_forall e)).trans (integral_sub P2 M2)
  have hQ : boltzmannQ f g v = (1 / 4 : ℝ) * (∫ w : Vel, (∫ σ : Vel, |(inner ℝ (v - w) σ : ℝ)| *
      (f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ) +
        g (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) -
        f v * g w - g v * f w) ∂(sphereSurfaceMeasure 3))) := rfl
  have hP : boltzmannQPlus f g v =
      (1 / 4 : ℝ) * (∫ w : Vel, (∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3))) := rfl
  have hM : boltzmannQMinus f g v =
      (1 / 4 : ℝ) * (∫ w : Vel, (∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3))) := rfl
  rw [hQ, hP, hM, e2]
  ring

private lemma dec_add {q A B : ℝ} {f g : Vel → ℝ} (hf : Dec q A f) (hg : Dec q B g) :
    Dec q (A + B) (fun v => f v + g v) := by
  refine ⟨hf.1.add hg.1, fun v => (abs_add2 _ _).trans ?_⟩
  have h1 := hf.2 v
  have h2 := hg.2 v
  linarith

private lemma QP_add {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    boltzmannQPlus (fun v => f v + g v) (fun v => f v + g v) v =
      boltzmannQPlus f f v + 2 * boltzmannQPlus f g v + boltzmannQPlus g g v := by
  obtain ⟨⟨a1, a2⟩, _⟩ := kP_int hq hA hA hf hf v
  obtain ⟨⟨b1, b2⟩, _⟩ := kP_int hq hA hB hf hg v
  obtain ⟨⟨c1, c2⟩, _⟩ := kP_int hq hB hB hg hg v
  have e : (∫ w : Vel, (∫ σ : Vel, kP (fun v => f v + g v) (fun v => f v + g v) v w σ
      ∂(sphereSurfaceMeasure 3))) =
      (∫ w : Vel, (∫ σ : Vel, kP f f v w σ ∂(sphereSurfaceMeasure 3))) +
        2 * (∫ w : Vel, (∫ σ : Vel, kP f g v w σ ∂(sphereSurfaceMeasure 3))) +
        ∫ w : Vel, (∫ σ : Vel, kP g g v w σ ∂(sphereSurfaceMeasure 3)) := by
    refine lin3 a2 b2 c2 (fun w => ?_)
    refine lin3 (a1 w) (b1 w) (c1 w) (fun σ => ?_)
    simp only [kP]
    ring
  have h0 : ∀ F G : Vel → ℝ, boltzmannQPlus F G v =
      (1 / 4 : ℝ) * (∫ w : Vel, (∫ σ : Vel, kP F G v w σ ∂(sphereSurfaceMeasure 3))) :=
    fun F G => rfl
  rw [h0, h0, h0, h0, e]
  ring

private lemma QM_add {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hB : 0 ≤ B) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    boltzmannQMinus (fun v => f v + g v) (fun v => f v + g v) v =
      boltzmannQMinus f f v + 2 * boltzmannQMinus f g v + boltzmannQMinus g g v := by
  obtain ⟨⟨a1, a2⟩, _⟩ := kM_int hq hA hA hf hf v
  obtain ⟨⟨b1, b2⟩, _⟩ := kM_int hq hA hB hf hg v
  obtain ⟨⟨c1, c2⟩, _⟩ := kM_int hq hB hB hg hg v
  have e : (∫ w : Vel, (∫ σ : Vel, kM (fun v => f v + g v) (fun v => f v + g v) v w σ
      ∂(sphereSurfaceMeasure 3))) =
      (∫ w : Vel, (∫ σ : Vel, kM f f v w σ ∂(sphereSurfaceMeasure 3))) +
        2 * (∫ w : Vel, (∫ σ : Vel, kM f g v w σ ∂(sphereSurfaceMeasure 3))) +
        ∫ w : Vel, (∫ σ : Vel, kM g g v w σ ∂(sphereSurfaceMeasure 3)) := by
    refine lin3 a2 b2 c2 (fun w => ?_)
    refine lin3 (a1 w) (b1 w) (c1 w) (fun σ => ?_)
    simp only [kM]
    ring
  have h0 : ∀ F G : Vel → ℝ, boltzmannQMinus F G v =
      (1 / 4 : ℝ) * (∫ w : Vel, (∫ σ : Vel, kM F G v w σ ∂(sphereSurfaceMeasure 3))) :=
    fun F G => rfl
  rw [h0, h0, h0, h0, e]
  ring

private lemma cf_int {q A : ℝ} (hq : 0 < q) {f : Vel → ℝ} (hf : Dec q A f) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * f w) ∧ |collFreq f v| ≤ Real.pi * (A * gL q v) := by
  have hbi : Integrable (fun w : Vel => A * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2)))) :=
    (gauss_int hq v).const_mul A
  have hb : ∀ w : Vel, ‖‖v - w‖ * f w‖ ≤ A * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := by
    intro w
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc ‖v - w‖ * |f w| ≤ ‖v - w‖ * (A * Real.exp (-(q * ‖w‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (hf.2 w) (norm_nonneg _)
      _ = A * (‖v - w‖ * Real.exp (-(q * ‖w‖ ^ 2))) := by ring
  have hm : Measurable (fun w : Vel => ‖v - w‖ * f w) :=
    ((measurable_const.sub measurable_id).norm).mul hf.1
  refine ⟨Integrable.mono' hbi hm.aestronglyMeasurable (Filter.Eventually.of_forall hb), ?_⟩
  have h3 := norm_integral_le_of_norm_le hbi (Filter.Eventually.of_forall hb)
  rw [integral_const_mul, Real.norm_eq_abs] at h3
  have h4 : |∫ w : Vel, ‖v - w‖ * f w| ≤ A * gL q v := h3
  unfold collFreq
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact mul_le_mul_of_nonneg_left h4 Real.pi_pos.le

private lemma QM_formula {q A B : ℝ} (hq : 0 < q) {f g : Vel → ℝ}
    (hf : Dec q A f) (hg : Dec q B g) (v : Vel) :
    boltzmannQMinus f g v = (1 / 2 : ℝ) * (f v * collFreq g v + g v * collFreq f v) := by
  have If := (cf_int hq hf v).1
  have Ig := (cf_int hq hg v).1
  have e : ∀ w : Vel, (∫ σ : Vel, |(inner ℝ (v - w) σ : ℝ)| * (f v * g w + g v * f w)
      ∂(sphereSurfaceMeasure 3)) =
      2 * Real.pi * f v * (‖v - w‖ * g w) + 2 * Real.pi * g v * (‖v - w‖ * f w) := by
    intro w
    rw [integral_mul_const, integral_abs_inner_sphere]
    ring
  have J1 : Integrable (fun w : Vel => 2 * Real.pi * f v * (‖v - w‖ * g w)) := Ig.const_mul _
  have J2 : Integrable (fun w : Vel => 2 * Real.pi * g v * (‖v - w‖ * f w)) := If.const_mul _
  have e2 : (∫ w : Vel, (∫ σ : Vel, |(inner ℝ (v - w) σ : ℝ)| * (f v * g w + g v * f w)
      ∂(sphereSurfaceMeasure 3))) =
      2 * Real.pi * f v * (∫ w : Vel, ‖v - w‖ * g w) +
        2 * Real.pi * g v * (∫ w : Vel, ‖v - w‖ * f w) := by
    refine (integral_congr_ae (Filter.Eventually.of_forall e)).trans ?_
    refine (integral_add J1 J2).trans ?_
    rw [integral_const_mul, integral_const_mul]
  unfold boltzmannQMinus collFreq
  rw [e2]
  ring

private lemma abs4 (a b c d : ℝ) : |2 * a - b + (c - d)| ≤ 2 * |a| + |b| + |c| + |d| := by
  rw [abs_le]
  constructor <;>
    linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b, le_abs_self c,
      neg_abs_le c, le_abs_self d, neg_abs_le d]

private lemma dec_le {q A : ℝ} (hq : 0 < q) (hA : 0 ≤ A) {f : Vel → ℝ} (hf : Dec q A f)
    (v : Vel) : |f v| ≤ A := by
  have h1 : Real.exp (-(q * ‖v‖ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hq.le (sq_nonneg _)))
  calc |f v| ≤ A * Real.exp (-(q * ‖v‖ ^ 2)) := hf.2 v
    _ ≤ A * 1 := mul_le_mul_of_nonneg_left h1 hA
    _ = A := mul_one A

/-- Expansion and size of the collision term for a Gaussian-dominated perturbation. -/
private lemma expand_dec {q m M : ℝ} (hq : 0 < q) (hm : 0 ≤ m) (hM : 0 ≤ M) {μ g : Vel → ℝ}
    (hμ : Dec q m μ) (hg : Dec q M g) (hself : ∀ v, boltzmannQ μ μ v = 0) (v : Vel) :
    boltzmannQ (fun v => μ v + g v) (fun v => μ v + g v) v =
        -(collFreq μ v * g v) + (linearK μ g v + boltzmannQ g g v) ∧
      |linearK μ g v + boltzmannQ g g v| ≤
        (m * M * sphK + Real.pi * M * m + M * M * sphK) * gL q v := by
  have s0 := Q_eq_sub hq (add_nonneg hm hM) (add_nonneg hm hM) (dec_add hμ hg) (dec_add hμ hg) v
  have s1 := Q_eq_sub hq hm hm hμ hμ v
  have s2 := Q_eq_sub hq hM hM hg hg v
  have p := QP_add hq hm hM hμ hg v
  have n := QM_add hq hm hM hμ hg v
  have f := QM_formula hq hμ hg v
  have z := hself v
  have hK : linearK μ g v = 2 * boltzmannQPlus μ g v - collFreq g v * μ v := rfl
  constructor
  · rw [s0, p, n, hK, s2, f]
    rw [s1] at z
    linear_combination z
  · have b1 : |boltzmannQPlus μ g v| ≤ (1 / 4 : ℝ) * (2 * (m * M) * sphK * gL q v) := by
      have h0 : boltzmannQPlus μ g v = (1 / 4 : ℝ) *
          (∫ w : Vel, (∫ σ : Vel, kP μ g v w σ ∂(sphereSurfaceMeasure 3))) := rfl
      rw [h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (kP_int hq hm hM hμ hg v).2 (by norm_num)
    have b2 : |boltzmannQPlus g g v| ≤ (1 / 4 : ℝ) * (2 * (M * M) * sphK * gL q v) := by
      have h0 : boltzmannQPlus g g v = (1 / 4 : ℝ) *
          (∫ w : Vel, (∫ σ : Vel, kP g g v w σ ∂(sphereSurfaceMeasure 3))) := rfl
      rw [h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (kP_int hq hM hM hg hg v).2 (by norm_num)
    have b3 : |boltzmannQMinus g g v| ≤ (1 / 4 : ℝ) * (2 * (M * M) * sphK * gL q v) := by
      have h0 : boltzmannQMinus g g v = (1 / 4 : ℝ) *
          (∫ w : Vel, (∫ σ : Vel, kM g g v w σ ∂(sphereSurfaceMeasure 3))) := rfl
      rw [h0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_mul_of_nonneg_left (kM_int hq hM hM hg hg v).2 (by norm_num)
    have b4 : |collFreq g v * μ v| ≤ Real.pi * (M * gL q v) * m := by
      have c1 := (cf_int hq hg v).2
      rw [abs_mul]
      exact mul_le_mul c1 (dec_le hq hm hμ v) (abs_nonneg _) (le_trans (abs_nonneg _) c1)
    rw [hK, s2]
    refine (abs4 _ _ _ _).trans ?_
    calc 2 * |boltzmannQPlus μ g v| + |collFreq g v * μ v| + |boltzmannQPlus g g v| +
          |boltzmannQMinus g g v|
        ≤ 2 * ((1 / 4 : ℝ) * (2 * (m * M) * sphK * gL q v)) + Real.pi * (M * gL q v) * m +
          (1 / 4 : ℝ) * (2 * (M * M) * sphK * gL q v) +
          (1 / 4 : ℝ) * (2 * (M * M) * sphK * gL q v) := by linarith
      _ = (m * M * sphK + Real.pi * M * m + M * M * sphK) * gL q v := by ring

/-! ### Collision operators only see almost-everywhere classes -/

private lemma coll_ae {P : Vel → Prop} (hm : MeasurableSet {v | P v}) (h : ∀ᵐ v : Vel, P v) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
      P (elasticPostVel v w σ) ∧ P (elasticPostVelStar v w σ) := by
  have h1 : ∀ᵐ σ ∂(sphereSurfaceMeasure 3), ∀ᵐ z : Vel × Vel,
      P (elasticPostVel z.1 z.2 σ) ∧ P (elasticPostVelStar z.1 z.2 σ) := by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
    have mp := measurePreserving_elasticCollisionEquiv (d := 3) σ hσ
    have hf : ∀ᵐ z ∂((volume : Measure Vel).prod (volume : Measure Vel)), P z.1 :=
      Measure.quasiMeasurePreserving_fst.ae h
    have hs : ∀ᵐ z ∂((volume : Measure Vel).prod (volume : Measure Vel)), P z.2 :=
      Measure.quasiMeasurePreserving_snd.ae h
    have h2 : ∀ᵐ z : Vel × Vel, P z.1 ∧ P z.2 := hf.and hs
    have h3 := mp.quasiMeasurePreserving.ae h2
    filter_upwards [h3] with z hz
    have hz' : P (elasticCollisionEquiv σ hσ z).1 ∧ P (elasticCollisionEquiv σ hσ z).2 := hz
    rw [elasticCollisionEquiv_apply σ hσ z] at hz'
    exact hz'
  have mt : Measurable (fun x : Vel × (Vel × Vel) => ((x.2, x.1) : (Vel × Vel) × Vel)) :=
    measurable_snd.prodMk measurable_fst
  have m1 : Measurable (fun x : Vel × (Vel × Vel) => elasticPostVel x.2.1 x.2.2 x.1) :=
    cont_post.measurable.comp mt
  have m2 : Measurable (fun x : Vel × (Vel × Vel) => elasticPostVelStar x.2.1 x.2.2 x.1) :=
    cont_postStar.measurable.comp mt
  have hms : MeasurableSet {x : Vel × (Vel × Vel) |
      P (elasticPostVel x.2.1 x.2.2 x.1) ∧ P (elasticPostVelStar x.2.1 x.2.2 x.1)} :=
    (m1 hm).inter (m2 hm)
  have h4 : ∀ᵐ z ∂((volume : Measure Vel).prod (volume : Measure Vel)),
      ∀ᵐ σ ∂(sphereSurfaceMeasure 3),
        P (elasticPostVel z.1 z.2 σ) ∧ P (elasticPostVelStar z.1 z.2 σ) :=
    ae_swap (P := fun x : Vel × (Vel × Vel) =>
      P (elasticPostVel x.2.1 x.2.2 x.1) ∧ P (elasticPostVelStar x.2.1 x.2.2 x.1)) hms h1
  have h5 := Measure.ae_ae_of_ae_prod h4
  exact h5

private lemma Q_congr {f1 f2 g1 g2 : Vel → ℝ} (mf1 : Measurable f1) (mf2 : Measurable f2)
    (mg1 : Measurable g1) (mg2 : Measurable g2)
    (hf : ∀ᵐ v : Vel, f1 v = f2 v) (hg : ∀ᵐ v : Vel, g1 v = g2 v) :
    ∀ᵐ v : Vel, boltzmannQ f1 g1 v = boltzmannQ f2 g2 v ∧
      boltzmannQPlus f1 g1 v = boltzmannQPlus f2 g2 v := by
  have hP : ∀ᵐ v : Vel, f1 v = f2 v ∧ g1 v = g2 v := hf.and hg
  have hm : MeasurableSet {v : Vel | f1 v = f2 v ∧ g1 v = g2 v} :=
    (measurableSet_eq_fun mf1 mf2).inter (measurableSet_eq_fun mg1 mg2)
  filter_upwards [coll_ae (P := fun v => f1 v = f2 v ∧ g1 v = g2 v) hm hP, hP] with v h1 h2
  constructor
  · unfold boltzmannQ
    congr 1
    apply integral_congr_ae
    filter_upwards [h1, hP] with w h3 h4
    apply integral_congr_ae
    filter_upwards [h3] with σ h5
    simp only [h5.1.1, h5.1.2, h5.2.1, h5.2.2, h2.1, h2.2, h4.1, h4.2]
  · unfold boltzmannQPlus
    congr 1
    apply integral_congr_ae
    filter_upwards [h1] with w h3
    apply integral_congr_ae
    filter_upwards [h3] with σ h5
    simp only [h5.1.1, h5.1.2, h5.2.1, h5.2.2]

private lemma cf_congr {g1 g2 : Vel → ℝ} (hg : ∀ᵐ v : Vel, g1 v = g2 v) (v : Vel) :
    collFreq g1 v = collFreq g2 v := by
  unfold collFreq
  congr 1
  apply integral_congr_ae
  filter_upwards [hg] with w hw
  simp only [hw]
private lemma exists_cut {q M : ℝ} (hM : 0 ≤ M) {g : Vel → ℝ} (hg : Measurable g)
    (h : ∀ᵐ v : Vel, weightQ0 q v * |g v| ≤ M) :
    ∃ gt : Vel → ℝ, Dec q M gt ∧ ∀ᵐ v : Vel, g v = gt v := by
  classical
  have hw : Continuous (fun v : Vel => Real.exp (q * ‖v‖ ^ 2)) := by fun_prop
  have hm : Measurable (fun v : Vel => weightQ0 q v * |g v|) :=
    hw.measurable.mul (continuous_abs.measurable.comp hg)
  have hs : MeasurableSet {v : Vel | weightQ0 q v * |g v| ≤ M} :=
    measurableSet_le hm measurable_const
  refine ⟨fun v => if weightQ0 q v * |g v| ≤ M then g v else 0,
    ⟨Measurable.ite hs hg measurable_const, fun v => ?_⟩, h.mono fun v hv => (if_pos hv).symm⟩
  show |if weightQ0 q v * |g v| ≤ M then g v else 0| ≤ M * Real.exp (-(q * ‖v‖ ^ 2))
  by_cases hv : weightQ0 q v * |g v| ≤ M
  · rw [if_pos hv]
    have hv' : Real.exp (q * ‖v‖ ^ 2) * |g v| ≤ M := hv
    have e : Real.exp (-(q * ‖v‖ ^ 2)) * Real.exp (q * ‖v‖ ^ 2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc |g v| = Real.exp (-(q * ‖v‖ ^ 2)) * (Real.exp (q * ‖v‖ ^ 2) * |g v|) := by
          rw [← mul_assoc, e, one_mul]
      _ ≤ Real.exp (-(q * ‖v‖ ^ 2)) * M := mul_le_mul_of_nonneg_left hv' (Real.exp_pos _).le
      _ = M * Real.exp (-(q * ‖v‖ ^ 2)) := mul_comm _ _
  · rw [if_neg hv, abs_zero]
    exact mul_nonneg hM (Real.exp_pos _).le

private lemma dec_maxw {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) {q : ℝ}
    (hq2 : q < 1 / (2 * U.temp)) :
    ∃ m : ℝ, 0 ≤ m ∧ Dec q m (localMaxwellian U) := by
  have hT : 0 < U.temp := EulerState.temp_pos hU
  have hρ : 0 < U.ρ := hU.1
  have hc : 0 ≤ U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) := by positivity
  refine ⟨U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2), hc, ?_, fun v => ?_⟩
  · have e : localMaxwellian U = fun v : Vel => U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
        Real.exp (-(1 / (2 * U.temp) * ‖v‖ ^ 2)) := funext (maxw_eq h0)
    rw [e]
    have hE : Continuous (fun v : Vel => Real.exp (-(1 / (2 * U.temp) * ‖v‖ ^ 2))) := by fun_prop
    exact hE.measurable.const_mul _
  · rw [abs_of_pos (localMaxwellian_pos hU v), maxw_eq h0 v]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hc
    have h1 : q * ‖v‖ ^ 2 ≤ 1 / (2 * U.temp) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hq2.le (sq_nonneg _)
    linarith

/-- For almost every velocity: expansion of `Q(μ + g, μ + g)` and a bound that depends only on `M`. -/
private lemma coll_main {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0) {q M : ℝ}
    (hq : 0 < q) (hq2 : q < 1 / (2 * U.temp)) (hM : 0 ≤ M) :
    ∃ B : Vel → ℝ, Measurable B ∧ ∀ g : Vel → ℝ, Measurable g →
      (∀ᵐ v : Vel, weightQ0 q v * |g v| ≤ M) → ∀ᵐ v : Vel,
        boltzmannQ (fun v => localMaxwellian U v + g v) (fun v => localMaxwellian U v + g v) v =
          -(collFreq (localMaxwellian U) v * g v) +
            (linearK (localMaxwellian U) g v + boltzmannQ g g v) ∧
        |linearK (localMaxwellian U) g v + boltzmannQ g g v| ≤ B v ∧ |g v| ≤ M := by
  obtain ⟨m, hm, hμ⟩ := dec_maxw hU h0 hq2
  refine ⟨fun v => (m * M * sphK + Real.pi * M * m + M * M * sphK) * gL q v,
    (meas_gL q).const_mul _, fun g hg hb => ?_⟩
  obtain ⟨gt, hgt, heq⟩ := exists_cut hM hg hb
  have hsum : ∀ᵐ v : Vel, localMaxwellian U v + g v = localMaxwellian U v + gt v :=
    heq.mono fun v hv => by rw [hv]
  have c1 := Q_congr (hμ.1.add hg) (hμ.1.add hgt.1) (hμ.1.add hg) (hμ.1.add hgt.1) hsum hsum
  have c2 := Q_congr hg hgt.1 hg hgt.1 heq heq
  have c3 := Q_congr hμ.1 hμ.1 hg hgt.1 (Filter.Eventually.of_forall fun v => rfl) heq
  filter_upwards [c1, c2, c3, heq] with v h1 h2 h3 h4
  obtain ⟨x1, x2⟩ := expand_dec hq hm hM hμ hgt (boltzmannQ_localMaxwellian_self U) v
  have h5 : collFreq g v = collFreq gt v := cf_congr heq v
  have h6 : linearK (localMaxwellian U) g v = linearK (localMaxwellian U) gt v := by
    unfold linearK
    rw [h3.2, h5]
  have h7 : boltzmannQ (fun v => localMaxwellian U v + g v)
      (fun v => localMaxwellian U v + g v) v =
      boltzmannQ (fun v => localMaxwellian U v + gt v)
        (fun v => localMaxwellian U v + gt v) v := h1.1
  refine ⟨?_, ?_, ?_⟩
  · rw [h7, h6, h2.1, h4]
    exact x1
  · rw [h6, h2.1]
    exact x2
  · rw [h4]
    exact dec_le hq hM hgt v

/-! ### Assembly of Lemma 2.5 -/

private lemma meas_char : Measurable (fun z : ℝ × (ℝ × Vel) =>
    (((z.1, z.2.1 + z.1 * z.2.2 0), z.2.2) : (ℝ × ℝ) × Vel)) := by
  have k1 : Measurable (fun z : ℝ × (ℝ × Vel) => z.2.1) := measurable_fst.comp measurable_snd
  have k2 : Measurable (fun z : ℝ × (ℝ × Vel) => z.2.2) := measurable_snd.comp measurable_snd
  have k3 : Measurable (fun z : ℝ × (ℝ × Vel) => z.2.2 0) := meas_coord0.comp k2
  exact (measurable_fst.prodMk (k1.add (measurable_fst.mul k3))).prodMk k2

/-- Splitting `N = -ν G + H` with bounds, for abstract functions. -/
private def Good (ν B : Vel → ℝ) (M : ℝ) (N H G : ℝ → ℝ → Vel → ℝ) (s x : ℝ) (v : Vel) : Prop :=
  N s x v = -(ν v * G s x v) + H s x v ∧ |H s x v| ≤ B v ∧ |G s x v| ≤ M

private lemma good_meas {ν B : Vel → ℝ} {M : ℝ} {N H G : ℝ → ℝ → Vel → ℝ}
    (mν : Measurable ν) (mB : Measurable B)
    (mN : Measurable (fun r : (ℝ × ℝ) × Vel => N r.1.1 r.1.2 r.2))
    (mH : Measurable (fun r : (ℝ × ℝ) × Vel => H r.1.1 r.1.2 r.2))
    (mG : Measurable (fun r : (ℝ × ℝ) × Vel => G r.1.1 r.1.2 r.2)) :
    MeasurableSet {r : (ℝ × ℝ) × Vel | Good ν B M N H G r.1.1 r.1.2 r.2} := by
  have mν' : Measurable (fun r : (ℝ × ℝ) × Vel => ν r.2) := mν.comp measurable_snd
  have mB' : Measurable (fun r : (ℝ × ℝ) × Vel => B r.2) := mB.comp measurable_snd
  have s1 := measurableSet_eq_fun mN (((mν'.mul mG).neg).add mH)
  have s2 := measurableSet_le (continuous_abs.measurable.comp mH) mB'
  have s3 := measurableSet_le (continuous_abs.measurable.comp mG)
    (measurable_const : Measurable (fun _ : (ℝ × ℝ) × Vel => M))
  exact s1.inter (s2.inter s3)

set_option maxHeartbeats 1000000 in
private lemma good_char {ν B : Vel → ℝ} {M t0 t1 : ℝ} {N H G : ℝ → ℝ → Vel → ℝ}
    (hGm : MeasurableSet {r : (ℝ × ℝ) × Vel | Good ν B M N H G r.1.1 r.1.2 r.2})
    (hS : ∀ s ∈ Set.Icc t0 t1, ∀ᵐ x : ℝ, ∀ᵐ v : Vel, Good ν B M N H G s x v) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂(volume.restrict (Set.Ioc t0 t1)),
      Good ν B M N H G s (p.1 + s * p.2 0) p.2 := by
  have hslice : ∀ s ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, Good ν B M N H G s p.1 p.2 := by
    intro s hs
    have hsm : Measurable (fun p : ℝ × Vel => (((s, p.1), p.2) : (ℝ × ℝ) × Vel)) :=
      (measurable_const.prodMk measurable_fst).prodMk measurable_snd
    exact ae_prod_of (P := fun p : ℝ × Vel => Good ν B M N H G s p.1 p.2) (hsm hGm) (hS s hs)
  refine ae_swap (P := fun z : ℝ × (ℝ × Vel) =>
    Good ν B M N H G z.1 (z.2.1 + z.1 * z.2.2 0) z.2.2) (meas_char hGm) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => ?_
  exact (shear_iff s (P := fun p : ℝ × Vel => Good ν B M N H G s p.1 p.2)).1
    (hslice s ⟨hs.1.le, hs.2⟩)

set_option maxHeartbeats 1000000 in
private lemma step_std {μ ν B : Vel → ℝ} {M ε t0 t1 t : ℝ} {N H G : ℝ → ℝ → Vel → ℝ}
    (ht : t ∈ Set.Icc t0 t1)
    (good : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂(volume.restrict (Set.Ioc t0 t1)),
      Good ν B M N H G s (p.1 + s * p.2 0) p.2) :
    (∀ᵐ p : ℝ × Vel, μ p.2 + G t p.1 p.2 = μ p.2 + G t0 (p.1 - (t - t0) * p.2 0) p.2 +
        ε⁻¹ * ∫ s in t0..t, N s (p.1 - (t - s) * p.2 0) p.2) ↔
      ∀ᵐ p : ℝ × Vel, G t (p.1 + t * p.2 0) p.2 = G t0 (p.1 + t0 * p.2 0) p.2 +
        ∫ s in t0..t, (-(ν p.2 / ε * G s (p.1 + s * p.2 0) p.2) +
          ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
  refine (shear_iff t).trans (Filter.eventually_congr ?_)
  filter_upwards [good] with p hp
  have es : ∀ s : ℝ, p.1 + t * p.2 0 - (t - s) * p.2 0 = p.1 + s * p.2 0 := by
    intro s
    ring
  have I : ε⁻¹ * (∫ s in t0..t, N s (p.1 + s * p.2 0) p.2) =
      ∫ s in t0..t, (-(ν p.2 / ε * G s (p.1 + s * p.2 0) p.2) +
        ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 hp] with s h1 h2
    rw [Set.uIoc_of_le ht.1] at h2
    obtain ⟨h3, _, _⟩ := h1 ⟨h2.1, le_trans h2.2 ht.2⟩
    have h5 : ε⁻¹ * N s (p.1 + s * p.2 0) p.2 =
        -(ν p.2 / ε * G s (p.1 + s * p.2 0) p.2) + ε⁻¹ * H s (p.1 + s * p.2 0) p.2 := by
      rw [h3]
      ring
    exact h5
  have K : (μ p.2 + G t (p.1 + t * p.2 0) p.2 = μ p.2 + G t0 (p.1 + t0 * p.2 0) p.2 +
        ε⁻¹ * ∫ s in t0..t, N s (p.1 + s * p.2 0) p.2) ↔
      G t (p.1 + t * p.2 0) p.2 = G t0 (p.1 + t0 * p.2 0) p.2 +
        ∫ s in t0..t, (-(ν p.2 / ε * G s (p.1 + s * p.2 0) p.2) +
          ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
    rw [I]
    constructor <;> intro h <;> linarith
  simpa only [es] using K

set_option maxHeartbeats 1000000 in
private lemma step_exp {ν : Vel → ℝ} {ε t0 t : ℝ} {H G : ℝ → ℝ → Vel → ℝ} :
    (∀ᵐ p : ℝ × Vel, G t p.1 p.2 =
        Real.exp (-(ν p.2 * (t - t0) / ε)) * G t0 (p.1 - (t - t0) * p.2 0) p.2 +
        ε⁻¹ * ∫ s in t0..t, Real.exp (-(ν p.2 * (t - s) / ε)) *
          H s (p.1 - (t - s) * p.2 0) p.2) ↔
      ∀ᵐ p : ℝ × Vel, G t (p.1 + t * p.2 0) p.2 =
        Real.exp (-(ν p.2 / ε * (t - t0))) * G t0 (p.1 + t0 * p.2 0) p.2 +
        ∫ s in t0..t, Real.exp (-(ν p.2 / ε * (t - s))) *
          (ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
  refine (shear_iff t).trans (Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_))
  have es : ∀ s : ℝ, p.1 + t * p.2 0 - (t - s) * p.2 0 = p.1 + s * p.2 0 := by
    intro s
    ring
  have ee : ∀ s : ℝ, -(ν p.2 * (t - s) / ε) = -(ν p.2 / ε * (t - s)) := by
    intro s
    ring
  have I : ε⁻¹ * (∫ s in t0..t, Real.exp (-(ν p.2 * (t - s) / ε)) *
        H s (p.1 + s * p.2 0) p.2) =
      ∫ s in t0..t, Real.exp (-(ν p.2 / ε * (t - s))) *
        (ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro s _
    have h5 : ε⁻¹ * (Real.exp (-(ν p.2 * (t - s) / ε)) * H s (p.1 + s * p.2 0) p.2) =
        Real.exp (-(ν p.2 / ε * (t - s))) * (ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
      rw [ee s]
      ring
    exact h5
  have K : (G t (p.1 + t * p.2 0) p.2 =
        Real.exp (-(ν p.2 * (t - t0) / ε)) * G t0 (p.1 + t0 * p.2 0) p.2 +
        ε⁻¹ * ∫ s in t0..t, Real.exp (-(ν p.2 * (t - s) / ε)) *
          H s (p.1 + s * p.2 0) p.2) ↔
      G t (p.1 + t * p.2 0) p.2 =
        Real.exp (-(ν p.2 / ε * (t - t0))) * G t0 (p.1 + t0 * p.2 0) p.2 +
        ∫ s in t0..t, Real.exp (-(ν p.2 / ε * (t - s))) *
          (ε⁻¹ * H s (p.1 + s * p.2 0) p.2) := by
    rw [I, ee t0]
  simpa only [es] using K

set_option maxHeartbeats 1000000 in
/-- The equivalence for abstract collision terms `N` and `H`. -/
private lemma equiv_free {μ ν B : Vel → ℝ} {M ε t0 t1 : ℝ} {N H G : ℝ → ℝ → Vel → ℝ}
    (hε : 0 < ε) (mν : Measurable ν) (mB : Measurable B)
    (mN : Measurable (fun r : (ℝ × ℝ) × Vel => N r.1.1 r.1.2 r.2))
    (mH : Measurable (fun r : (ℝ × ℝ) × Vel => H r.1.1 r.1.2 r.2))
    (mG : Measurable (fun r : (ℝ × ℝ) × Vel => G r.1.1 r.1.2 r.2))
    (hS : ∀ s ∈ Set.Icc t0 t1, ∀ᵐ x : ℝ, ∀ᵐ v : Vel, Good ν B M N H G s x v) :
    (∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel,
        μ p.2 + G t p.1 p.2 = μ p.2 + G t0 (p.1 - (t - t0) * p.2 0) p.2 +
          ε⁻¹ * ∫ s in t0..t, N s (p.1 - (t - s) * p.2 0) p.2) ↔
      (∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, G t p.1 p.2 =
        Real.exp (-(ν p.2 * (t - t0) / ε)) * G t0 (p.1 - (t - t0) * p.2 0) p.2 +
        ε⁻¹ * ∫ s in t0..t, Real.exp (-(ν p.2 * (t - s) / ε)) *
          H s (p.1 - (t - s) * p.2 0) p.2) := by
  have good := good_char (good_meas (M := M) mν mB mN mH mG) hS
  have hu : Measurable (fun z : ℝ × (ℝ × Vel) => G z.1 (z.2.1 + z.1 * z.2.2 0) z.2.2) :=
    mG.comp meas_char
  have hh : Measurable (fun z : ℝ × (ℝ × Vel) =>
      ε⁻¹ * H z.1 (z.2.1 + z.1 * z.2.2 0) z.2.2) := (mH.comp meas_char).const_mul ε⁻¹
  have ha : Measurable (fun p : ℝ × Vel => ν p.2 / ε) := (mν.comp measurable_snd).div_const ε
  have hbd : ∀ᵐ p : ℝ × Vel, ∃ C1 C2 : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Ioc t0 t1)),
      |G s (p.1 + s * p.2 0) p.2| ≤ C1 ∧ |ε⁻¹ * H s (p.1 + s * p.2 0) p.2| ≤ C2 := by
    filter_upwards [good] with p hp
    refine ⟨M, ε⁻¹ * B p.2, hp.mono fun s hs => ?_⟩
    obtain ⟨_, h2, h3⟩ := hs
    refine ⟨h3, ?_⟩
    rw [abs_mul, abs_of_pos (inv_pos.2 hε)]
    exact mul_le_mul_of_nonneg_left h2 (inv_pos.2 hε).le
  have key := abstract_equiv (ρ := (volume : Measure (ℝ × Vel))) (t0 := t0) (t1 := t1)
    (u := fun s p => G s (p.1 + s * p.2 0) p.2)
    (h := fun s p => ε⁻¹ * H s (p.1 + s * p.2 0) p.2)
    (a := fun p => ν p.2 / ε) hu hh ha hbd
  constructor
  · intro A t ht
    exact (step_exp (ν := ν) (ε := ε) (H := H) (G := G)).2
      (key.1 (fun r hr => (step_std (μ := μ) (ε := ε) hr good).1 (A r hr)) t ht)
  · intro A t ht
    exact (step_std (μ := μ) (ε := ε) ht good).2
      (key.2 (fun r hr => (step_exp (ν := ν) (ε := ε) (H := H) (G := G)).1 (A r hr)) t ht)

private noncomputable def fullN (μ : Vel → ℝ) (g : ℝ → ℝ → Vel → ℝ) (s x : ℝ) (v : Vel) : ℝ :=
  boltzmannQ (fun w => μ w + g s x w) (fun w => μ w + g s x w) v

private noncomputable def restH (μ : Vel → ℝ) (g : ℝ → ℝ → Vel → ℝ) (s x : ℝ) (v : Vel) : ℝ :=
  linearK μ (g s x) v + boltzmannQ (g s x) (g s x) v

private lemma fullN_meas {μ : Vel → ℝ} {g : ℝ → ℝ → Vel → ℝ} (hμ : Measurable μ)
    (mg : Measurable (fun r : (ℝ × ℝ) × Vel => g r.1.1 r.1.2 r.2)) :
    Measurable (fun r : (ℝ × ℝ) × Vel => fullN μ g r.1.1 r.1.2 r.2) := by
  have mμ : Measurable (fun r : (ℝ × ℝ) × Vel => μ r.2) := hμ.comp measurable_snd
  unfold fullN
  exact meas_Q (G := fun (a : ℝ × ℝ) v => μ v + g a.1 a.2 v)
    (H := fun (a : ℝ × ℝ) v => μ v + g a.1 a.2 v) (mμ.add mg) (mμ.add mg)

private lemma restH_meas {μ : Vel → ℝ} {g : ℝ → ℝ → Vel → ℝ} (hμ : Measurable μ)
    (mg : Measurable (fun r : (ℝ × ℝ) × Vel => g r.1.1 r.1.2 r.2)) :
    Measurable (fun r : (ℝ × ℝ) × Vel => restH μ g r.1.1 r.1.2 r.2) := by
  have mμ : Measurable (fun r : (ℝ × ℝ) × Vel => μ r.2) := hμ.comp measurable_snd
  have mQ : Measurable (fun r : (ℝ × ℝ) × Vel =>
      boltzmannQ (g r.1.1 r.1.2) (g r.1.1 r.1.2) r.2) :=
    meas_Q (G := fun (a : ℝ × ℝ) => g a.1 a.2) (H := fun (a : ℝ × ℝ) => g a.1 a.2) mg mg
  have mP : Measurable (fun r : (ℝ × ℝ) × Vel => boltzmannQPlus μ (g r.1.1 r.1.2) r.2) :=
    meas_QP (G := fun (_ : ℝ × ℝ) => μ) (H := fun (a : ℝ × ℝ) => g a.1 a.2) mμ mg
  have mc : Measurable (fun r : (ℝ × ℝ) × Vel => collFreq (g r.1.1 r.1.2) r.2) :=
    meas_cf (G := fun (a : ℝ × ℝ) => g a.1 a.2) mg
  unfold restH linearK
  exact ((mP.const_mul 2).sub (mc.mul mμ)).add mQ

private lemma collFreq_meas {μ : Vel → ℝ} (hμ : Measurable μ) : Measurable (collFreq μ) := by
  have h1 : Measurable (fun r : Vel × Vel => ‖r.1 - r.2‖ * μ r.2) :=
    (measurable_fst.sub measurable_snd).norm.mul (hμ.comp measurable_snd)
  have h2 : StronglyMeasurable (fun v : Vel => ∫ w : Vel, ‖v - w‖ * μ w) :=
    h1.stronglyMeasurable.integral_prod_right'
  exact h2.measurable.const_mul Real.pi

set_option maxHeartbeats 1000000 in
private lemma equiv_of_good {μ B : Vel → ℝ} {q M ε t0 t1 : ℝ} {g : ℝ → ℝ → Vel → ℝ}
    (hε : 0 < ε) (hμ : Measurable μ) (hBm : Measurable B)
    (hB : ∀ g : Vel → ℝ, Measurable g → (∀ᵐ v : Vel, weightQ0 q v * |g v| ≤ M) → ∀ᵐ v : Vel,
      boltzmannQ (fun v => μ v + g v) (fun v => μ v + g v) v =
          -(collFreq μ v * g v) + (linearK μ g v + boltzmannQ g g v) ∧
        |linearK μ g v + boltzmannQ g g v| ≤ B v ∧ |g v| ≤ M)
    (hmeas : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2))
    (hb : ∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g t p.1 p.2| ≤ M) :
    IsSignedIntegralSolOn ε t0 t1 (fun t x v => μ v + g t x v) ↔ IsExpMildSolOn μ ε t0 t1 g := by
  -- measurability on `(ℝ × ℝ) × Vel`
  have mg : Measurable (fun r : (ℝ × ℝ) × Vel => g r.1.1 r.1.2 r.2) :=
    hmeas.comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hS : ∀ s ∈ Set.Icc t0 t1, ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      Good (collFreq μ) B M (fullN μ g) (restH μ g) g s x v := by
    intro s hs
    have h1 : ∀ᵐ x : ℝ, ∀ᵐ v : Vel, weightQ0 q v * |g s x v| ≤ M :=
      Measure.ae_ae_of_ae_prod (hb s hs)
    filter_upwards [h1] with x hx
    have hgx : Measurable (g s x) :=
      mg.comp (measurable_const.prodMk measurable_id :
        Measurable (fun v : Vel => (((s, x), v) : (ℝ × ℝ) × Vel)))
    exact (hB (g s x) hgx hx).mono fun v hv => hv
  have E := equiv_free (μ := μ) (t0 := t0) (t1 := t1) hε (collFreq_meas hμ) hBm
    (fullN_meas hμ mg) (restH_meas hμ mg) mg hS
  unfold fullN restH at E
  exact E

/-- **Lemma 2.5 (Exponential integral equivalence and restart).** -/
theorem lem_mild_equiv {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0)
    {q ε t0 t1 : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    (hε : 0 < ε) (ht : t0 < t1)
    {g : ℝ → ℝ → Vel → ℝ}
    (hmeas : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2))
    (hbdd : ∃ M ≥ 0, ∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, weightQ0 q p.2 * |g t p.1 p.2| ≤ M) :
    let μ := localMaxwellian Ubar
    let F := fun t x v => μ v + g t x v
    IsSignedIntegralSolOn ε t0 t1 F ↔ IsExpMildSolOn μ ε t0 t1 g := by
  intro μ F
  obtain ⟨M, hM, hb⟩ := hbdd
  have hT : 0 < Ubar.temp := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨B, hBm, hB⟩ := coll_main hU h0 hq hq2 hM
  obtain ⟨m, _, hμ⟩ := dec_maxw hU h0 hq2
  exact equiv_of_good hε hμ.1 hBm hB hmeas hb

/-- **Lemma 2.5 (Restart property on subintervals $[t_0, t_1] \subset [0, T]$).** -/
theorem lem_mild_restart {ε t0 t1 T : ℝ} (hε : 0 < ε) (h0 : 0 ≤ t0) (ht : t0 < t1) (hT : t1 ≤ T)
    {F : ℝ → ℝ → Vel → ℝ}
    (hint : ∀ᵐ p : ℝ × Vel,
      IntervalIntegrable (fun s => boltzmannQ (F s (p.1 + s * p.2 0)) (F s (p.1 + s * p.2 0)) p.2)
        volume 0 T)
    (hsol : IsSignedIntegralSolOn ε 0 T F) :
    IsSignedIntegralSolOn ε t0 t1 F := by
  intro t htt
  have ht0 : 0 ≤ t := le_trans h0 htt.1
  have htT : t ≤ T := le_trans htt.2 hT
  have ht0T : t0 ≤ T := le_trans htt.1 htT
  have A := hsol t ⟨ht0, htT⟩
  have B := (shear_iff (-(t - t0))).1 (hsol t0 ⟨h0, ht0T⟩)
  have C := (shear_iff (-t)).1 hint
  filter_upwards [A, B, C] with p a b c
  have es1 : ∀ s : ℝ, p.1 - (t - s) * p.2 0 = p.1 + -t * p.2 0 + s * p.2 0 := by
    intro s
    ring
  have es2 : ∀ s : ℝ, p.1 + -t * p.2 0 + t0 * p.2 0 - (t0 - s) * p.2 0 =
      p.1 + -t * p.2 0 + s * p.2 0 := by
    intro s
    ring
  have es3 : p.1 + -(t - t0) * p.2 0 = p.1 + -t * p.2 0 + t0 * p.2 0 := by ring
  have a' : F t p.1 p.2 = F 0 (p.1 + -t * p.2 0 + 0 * p.2 0) p.2 +
      ε⁻¹ * ∫ s in (0 : ℝ)..t, boltzmannQ (F s (p.1 + -t * p.2 0 + s * p.2 0))
        (F s (p.1 + -t * p.2 0 + s * p.2 0)) p.2 := by
    simpa only [es1] using a
  have b' : F t0 (p.1 + -t * p.2 0 + t0 * p.2 0) p.2 =
      F 0 (p.1 + -t * p.2 0 + 0 * p.2 0) p.2 +
      ε⁻¹ * ∫ s in (0 : ℝ)..t0, boltzmannQ (F s (p.1 + -t * p.2 0 + s * p.2 0))
        (F s (p.1 + -t * p.2 0 + s * p.2 0)) p.2 := by
    simpa only [es3, es2] using b
  have c' : IntervalIntegrable (fun s => boltzmannQ (F s (p.1 + -t * p.2 0 + s * p.2 0))
      (F s (p.1 + -t * p.2 0 + s * p.2 0)) p.2) volume 0 T := c
  have m0 : (0 : ℝ) ∈ Set.uIcc 0 T := Set.mem_uIcc_of_le le_rfl (le_trans ht0 htT)
  have m1 : t0 ∈ Set.uIcc 0 T := Set.mem_uIcc_of_le h0 ht0T
  have m2 : t ∈ Set.uIcc 0 T := Set.mem_uIcc_of_le ht0 htT
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (c'.mono_set (Set.uIcc_subset_uIcc m0 m1)) (c'.mono_set (Set.uIcc_subset_uIcc m1 m2))
  have goal' : F t p.1 p.2 = F t0 (p.1 + -t * p.2 0 + t0 * p.2 0) p.2 +
      ε⁻¹ * ∫ s in t0..t, boltzmannQ (F s (p.1 + -t * p.2 0 + s * p.2 0))
        (F s (p.1 + -t * p.2 0 + s * p.2 0)) p.2 := by
    linear_combination a' - b' - ε⁻¹ * hadd
  simpa only [es1] using goal'


set_option maxHeartbeats 1600000

private noncomputable def vuRate (v : Vel) : ℝ := 1 + ‖v‖

private noncomputable def vuGauss (q : ℝ) (v : Vel) : ℝ :=
  Real.exp (q * ‖v‖ ^ 2)

private noncomputable def vuAbs (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal |x|

private noncomputable def vuMoment (q : ℝ) (f : Vel → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Vel, ENNReal.ofReal (vuRate v * vuGauss q v * |f v|)

private lemma mul_le_mul_left' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    a * c ≤ b * c := by
  gcongr

private lemma mul_le_mul_right' {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) :
    c * a ≤ c * b := by
  gcongr

private lemma vuRate_pos (v : Vel) : 0 < vuRate v := by
  unfold vuRate
  positivity

private lemma vuGauss_pos (q : ℝ) (v : Vel) : 0 < vuGauss q v :=
  Real.exp_pos _

private lemma vuGauss_one {q : ℝ} (hq : 0 ≤ q) (v : Vel) :
    1 ≤ vuGauss q v := by
  exact Real.one_le_exp_iff.mpr (mul_nonneg hq (sq_nonneg _))

private lemma vuGauss_mono {q r : ℝ} (h : q ≤ r) (v : Vel) :
    vuGauss q v ≤ vuGauss r v := by
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (sq_nonneg _))

private lemma vuAbs_zero : vuAbs 0 = 0 := by
  simp [vuAbs]

private lemma vuAbs_mul (x y : ℝ) : vuAbs (x * y) = vuAbs x * vuAbs y := by
  simp only [vuAbs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]

private lemma vuAbs_sub (x y : ℝ) : vuAbs (x - y) ≤ vuAbs x + vuAbs y := by
  unfold vuAbs
  exact (ENNReal.ofReal_le_ofReal (abs_sub x y)).trans
    (le_of_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))

private lemma vuAbs_add (x y : ℝ) : vuAbs (x + y) ≤ vuAbs x + vuAbs y := by
  unfold vuAbs
  exact (ENNReal.ofReal_le_ofReal (abs_add_le x y)).trans
    (le_of_eq (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)))

private lemma vuAbs_integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    (f : α → ℝ) :
    vuAbs (∫ x, f x ∂m) ≤ ∫⁻ x, vuAbs (f x) ∂m := by
  by_cases hi : Integrable f m
  · have h := norm_integral_le_integral_norm (μ := m) f
    rw [Real.norm_eq_abs] at h
    apply (ENNReal.ofReal_le_ofReal h).trans
    rw [ofReal_integral_eq_lintegral_ofReal hi.norm
      (Filter.Eventually.of_forall fun x => norm_nonneg _)]
    simp only [vuAbs, Real.norm_eq_abs]
    exact le_rfl
  · rw [integral_undef hi, vuAbs_zero]
    exact bot_le

private lemma vuMoment_mono {q r : ℝ} (h : q ≤ r) (f : Vel → ℝ) :
    vuMoment q f ≤ vuMoment r f := by
  apply lintegral_mono
  intro v
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (vuGauss_mono h v) (vuRate_pos v).le)
      (abs_nonneg _))

private lemma vuMoment_sub (q : ℝ) (f g : Vel → ℝ)
    (hf : Measurable f) :
    vuMoment q (fun v => f v - g v) ≤ vuMoment q f + vuMoment q g := by
  unfold vuMoment
  rw [← lintegral_add_left (show Measurable
      (fun v : Vel => ENNReal.ofReal (vuRate v * vuGauss q v * |f v|)) by
        unfold vuRate vuGauss
        fun_prop)]
  apply lintegral_mono
  intro v
  have h := mul_pos (vuRate_pos v) (vuGauss_pos q v)
  change ENNReal.ofReal (vuRate v * vuGauss q v * |f v - g v|) ≤
    ENNReal.ofReal (vuRate v * vuGauss q v * |f v|) +
    ENNReal.ofReal (vuRate v * vuGauss q v * |g v|)
  rw [← ENNReal.ofReal_add (mul_nonneg h.le (abs_nonneg (f v)))
    (mul_nonneg h.le (abs_nonneg (g v))), ← mul_add]
  exact ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (abs_sub _ _) h.le)

private lemma vu_bracket_one (v : Vel) : 1 ≤ velBracket v := by
  unfold velBracket
  rw [Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith [sq_nonneg ‖v‖]

private lemma vu_nu_lower {U : EulerState} (hU : U.IsPhysical) (v : Vel) :
    nuLowerConst U ≤ collFreq (localMaxwellian U) v := by
  calc
    nuLowerConst U ≤ nuLowerConst U * velBracket (v - U.bulkVel • e1) := by
      exact le_mul_of_one_le_right (nuLowerConst_pos hU).le (vu_bracket_one _)
    _ ≤ _ := (lem_nu_bounds_boosted hU v).1

private lemma vu_maxwellian_meas (U : EulerState) :
    Measurable (localMaxwellian U) := by
  unfold localMaxwellian
  fun_prop

private lemma vu_freq_kernel_int {U : EulerState} (hU : U.IsPhysical) (v : Vel) :
    Integrable (fun w : Vel => ‖v - w‖ * localMaxwellian U w) := by
  by_contra hn
  have hp := lt_of_lt_of_le (nuLowerConst_pos hU) (vu_nu_lower hU v)
  unfold collFreq at hp
  rw [integral_undef hn, mul_zero] at hp
  exact (lt_irrefl 0) hp

private lemma vu_maxwellian_int {U : EulerState} (hU : U.IsPhysical) :
    Integrable (localMaxwellian U) := by
  have hi := (vu_freq_kernel_int hU 0).add (vu_freq_kernel_int hU e1)
  refine hi.mono' (vu_maxwellian_meas U).aestronglyMeasurable ?_
  filter_upwards with w
  have hw : 1 ≤ ‖(0 : Vel) - w‖ + ‖e1 - w‖ := by
    have ht := norm_sub_le e1 w
    have htri := norm_add_le (e1 - w) w
    rw [sub_add_cancel, norm_e1] at htri
    simpa only [zero_sub, norm_neg, add_comm] using htri
  change ‖localMaxwellian U w‖ ≤
    ‖(0 : Vel) - w‖ * localMaxwellian U w + ‖e1 - w‖ * localMaxwellian U w
  rw [Real.norm_eq_abs, abs_of_pos (localMaxwellian_pos hU w), ← add_mul]
  exact le_mul_of_one_le_left (localMaxwellian_pos hU w).le hw

private lemma vu_gaussian_int {d : ℝ} (hd : 0 < d) :
    Integrable (fun v : Vel => Real.exp (-d * ‖v‖ ^ 2)) := by
  let V : EulerState := ⟨1, 0, 3 / (4 * d)⟩
  have hV : V.IsPhysical := by
    constructor
    · exact zero_lt_one
    · change (0 : ℝ) ^ 2 < 2 * 1 * (3 / (4 * d))
      rw [zero_pow (by decide : 2 ≠ 0)]
      positivity
  have ht : V.temp = 1 / (2 * d) := by
    change (2 * 1 * (3 / (4 * d)) - 0 ^ 2) / (3 * 1 ^ 2) = 1 / (2 * d)
    field_simp
    <;> ring
  have hu : V.bulkVel = 0 := by
    change (0 : ℝ) / 1 = 0
    simp
  let c := V.ρ / (2 * Real.pi * V.temp) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by
    have hρ := hV.1
    have hθ := EulerState.temp_pos hV
    unfold c
    positivity
  have hi := (vu_maxwellian_int hV).const_mul c⁻¹
  refine hi.congr (Filter.Eventually.of_forall fun v => ?_)
  change c⁻¹ * (c * Real.exp (-(‖v - V.bulkVel • e1‖ ^ 2) /
    (2 * V.temp))) = Real.exp (-d * ‖v‖ ^ 2)
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, hu, zero_smul,
    sub_zero, ht]
  congr 1
  field_simp
  <;> ring

private lemma vu_gaussian_domination {U : EulerState} (hU : U.IsPhysical) :
    ∃ d > 0, ∃ B > 0, ∀ v : Vel,
      (vuRate v * vuGauss d v) ^ 2 * localMaxwellian U v ≤
        B * Real.exp (-d * ‖v‖ ^ 2) := by
  have hθ := EulerState.temp_pos hU
  let d := 1 / (16 * U.temp)
  have hd : 0 < d := by unfold d; positivity
  have hq : 4 * d < 1 / (2 * U.temp) := by
    unfold d
    field_simp
    <;> nlinarith
  obtain ⟨c, hc, C, hC, hw⟩ :=
    weightQ_equiv_unshifted (ubar := U.bulkVel) (show 0 < 4 * d by positivity)
      hq (show 1 / (2 * U.temp) < 1 / (2 * U.temp) + 1 by linarith)
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hA : 0 < A := by
    have hρ := hU.1
    unfold A
    positivity
  let K := 2 + 2 / d
  have hK : 0 < K := by unfold K; positivity
  refine ⟨d, hd, K * (A / c), by positivity, ?_⟩
  intro v
  have hμ := localMaxwellian_pos hU v
  have hbase : Real.exp (4 * d * ‖v‖ ^ 2) * localMaxwellian U v ≤ A / c := by
    apply (le_div_iff₀ hc).mpr
    calc
      _ = c * weightQ0 (4 * d) v * localMaxwellian U v := by
        unfold weightQ0
        ring
      _ ≤ weightQ (1 / (2 * U.temp)) U.bulkVel v * localMaxwellian U v :=
        mul_le_mul_of_nonneg_right (hw v).1 hμ.le
      _ = A := by
        change Real.exp (1 / (2 * U.temp) * ‖v - U.bulkVel • e1‖ ^ 2) *
          (A * Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) = A
        rw [mul_left_comm, ← Real.exp_add,
          show 1 / (2 * U.temp) * ‖v - U.bulkVel • e1‖ ^ 2 +
            -(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) = 0 by ring,
          Real.exp_zero, mul_one]
  have hpoly : vuRate v ^ 2 ≤ K * Real.exp (d * ‖v‖ ^ 2) := by
    have he := Real.add_one_le_exp (d * ‖v‖ ^ 2)
    have h1 : 1 ≤ Real.exp (d * ‖v‖ ^ 2) :=
      Real.one_le_exp_iff.mpr (by positivity)
    have h2 : ‖v‖ ^ 2 ≤ Real.exp (d * ‖v‖ ^ 2) / d := by
      apply (le_div_iff₀ hd).mpr
      nlinarith
    change (1 + ‖v‖) ^ 2 ≤ (2 + 2 / d) * Real.exp (d * ‖v‖ ^ 2)
    rw [add_mul, show 2 / d * Real.exp (d * ‖v‖ ^ 2) =
      2 * (Real.exp (d * ‖v‖ ^ 2) / d) by ring]
    nlinarith only [h1, h2, sq_nonneg (‖v‖ - 1)]
  calc
    _ = vuRate v ^ 2 * (vuGauss d v ^ 2 * localMaxwellian U v) := by ring
    _ ≤ K * Real.exp (d * ‖v‖ ^ 2) *
        (vuGauss d v ^ 2 * localMaxwellian U v) :=
      mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = K * (Real.exp (4 * d * ‖v‖ ^ 2) * localMaxwellian U v) *
        Real.exp (-d * ‖v‖ ^ 2) := by
      unfold vuGauss
      rw [show Real.exp (d * ‖v‖ ^ 2) ^ 2 =
          Real.exp (d * ‖v‖ ^ 2 + d * ‖v‖ ^ 2) by
            rw [Real.exp_add, sq]]
      have he : Real.exp (d * ‖v‖ ^ 2) *
          Real.exp (d * ‖v‖ ^ 2 + d * ‖v‖ ^ 2) =
          Real.exp (4 * d * ‖v‖ ^ 2) * Real.exp (-d * ‖v‖ ^ 2) := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      linear_combination K * localMaxwellian U v * he
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hbase hK.le) (Real.exp_pos _).le

private lemma vu_young {r m n ν f : ℝ} (hr : 1 ≤ r) (hm : 0 < m)
    (hn : 0 < n) (hν : n ≤ ν) :
    r * |f| ≤ n⁻¹ * (ν * (f - m) ^ 2 / m) + 2 * (r ^ 2 * m) := by
  have hr0 : 0 ≤ r := by linarith
  have htri : |f| ≤ |f - m| + m := by
    simpa only [sub_add_cancel, abs_of_pos hm] using abs_add_le (f - m) m
  have hsq : r * |f - m| ≤ (f - m) ^ 2 / m + r ^ 2 * m := by
    have hs := sq_nonneg (r * m - |f - m|)
    rw [sub_sq, sq_abs] at hs
    have h : r * |f - m| * m ≤ (f - m) ^ 2 + r ^ 2 * m * m := by
      nlinarith [mul_nonneg (mul_nonneg hr0 (abs_nonneg (f - m))) hm.le]
    have hh := (div_le_div_iff_of_pos_right hm).mpr h
    rw [add_div, mul_div_cancel_right₀ _ hm.ne', mul_div_cancel_right₀ _ hm.ne'] at hh
    exact hh
  have hdom : (f - m) ^ 2 / m ≤ n⁻¹ * (ν * (f - m) ^ 2 / m) := by
    rw [← mul_div_assoc, ← mul_assoc]
    apply div_le_div_of_nonneg_right _ hm.le
    apply le_mul_of_one_le_left (sq_nonneg _)
    rw [inv_mul_eq_div]
    exact (one_le_div hn).mpr hν
  have hm' : r * m ≤ r ^ 2 * m :=
    mul_le_mul_of_nonneg_right (by nlinarith) hm.le
  nlinarith [mul_le_mul_of_nonneg_left htri hr0]

private lemma vu_uniform_moment {U : EulerState} (hU : U.IsPhysical) :
    ∃ d > 0, ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ f : Vel → ℝ, Measurable f →
      Integrable (fun v => collFreq (localMaxwellian U) v *
        (f v - localMaxwellian U v) ^ 2 / localMaxwellian U v) →
      normV (localMaxwellian U) (fun v => f v - localMaxwellian U v) ≤ 1 →
      ∀ q : ℝ, 0 ≤ q → q ≤ d → vuMoment q f ≤ M := by
  obtain ⟨d, hd, B, hB, hdom⟩ := vu_gaussian_domination hU
  let n := nuLowerConst U
  have hn : 0 < n := nuLowerConst_pos hU
  let G := fun v : Vel => Real.exp (-d * ‖v‖ ^ 2)
  have hG : Integrable G := vu_gaussian_int hd
  refine ⟨d, hd, ENNReal.ofReal (n⁻¹ + 2 * B * ∫ v, G v),
    ENNReal.ofReal_ne_top, ?_⟩
  intro f hf hi hv q hq hqd
  apply (vuMoment_mono hqd f).trans
  let μ := localMaxwellian U
  let L := fun v : Vel => collFreq μ v * (f v - μ v) ^ 2 / μ v
  have hL : Integrable L := hi
  have hL0 : ∀ v, 0 ≤ L v := by
    intro v
    have hm : 0 < μ v := localMaxwellian_pos hU v
    have hν : 0 < collFreq μ v := hn.trans_le (vu_nu_lower hU v)
    unfold L
    positivity
  have hLi : (∫ v, L v) ≤ 1 := by
    change Real.sqrt (∫ v, L v) ≤ 1 at hv
    have hs := Real.sq_sqrt (show 0 ≤ ∫ v : Vel, L v from integral_nonneg hL0)
    nlinarith [Real.sqrt_nonneg (∫ v, L v)]
  let H := fun v => n⁻¹ * L v + 2 * B * G v
  have hH : Integrable H := (hL.const_mul _).add (hG.const_mul _)
  have hH0 : ∀ v, 0 ≤ H v := by
    intro v
    have hl := hL0 v
    have hg : 0 < G v := Real.exp_pos _
    unfold H
    positivity
  have hb : ∀ v, vuRate v * vuGauss d v * |f v| ≤ H v := by
    intro v
    have hr : 1 ≤ vuRate v * vuGauss d v :=
      one_le_mul_of_one_le_of_one_le (by unfold vuRate; simp) (vuGauss_one hd.le v)
    have hy := vu_young (f := f v) hr (localMaxwellian_pos hU v) hn
      (vu_nu_lower hU v)
    apply hy.trans
    change n⁻¹ * L v + 2 * ((vuRate v * vuGauss d v) ^ 2 * μ v) ≤
      n⁻¹ * L v + 2 * B * G v
    rw [mul_assoc 2 B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdom v) (by norm_num))
  calc
    vuMoment d f ≤ ∫⁻ v, ENNReal.ofReal (H v) :=
      lintegral_mono fun v => ENNReal.ofReal_le_ofReal (hb v)
    _ = ENNReal.ofReal (∫ v, H v) :=
      (ofReal_integral_eq_lintegral_ofReal hH
        (Filter.Eventually.of_forall hH0)).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      unfold H
      rw [integral_add (hL.const_mul _) (hG.const_mul _),
        integral_const_mul, integral_const_mul]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hLi) le_rfl

private noncomputable def vuRaw (f : Vel → ℝ) (v w σ : Vel) : ℝ :=
  |inner ℝ (v - w) σ| *
    (f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) +
     f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) -
     f v * f w - f v * f w)

private noncomputable def vuPair (q : ℝ) (f g : Vel → ℝ)
    (v w σ : Vel) : ℝ≥0∞ :=
  ENNReal.ofReal |inner ℝ (v - w) σ| *
    (ENNReal.ofReal (vuGauss q v * |f v|) *
     ENNReal.ofReal (vuGauss q w * |g w|))

private lemma vu_gauss_balance (q : ℝ) (v w : Vel) {σ : Vel}
    (hσ : ‖σ‖ = 1) :
    vuGauss q (elasticPostVel v w σ) * vuGauss q (elasticPostVelStar v w σ) =
      vuGauss q v * vuGauss q w := by
  unfold vuGauss
  rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
    norm_sq_elasticPostVel_add_norm_sq v w hσ]

private lemma vu_pair_bound (q : ℝ) (f g : Vel → ℝ) (v w : Vel)
    {σ : Vel} (hσ : ‖σ‖ = 1) :
    vuPair q f g v w σ ≤
      ENNReal.ofReal (vuRate v * vuGauss q v * |f v|) *
      ENNReal.ofReal (vuRate w * vuGauss q w * |g w|) := by
  have hi : |inner ℝ (v - w) σ| ≤ vuRate v * vuRate w := by
    calc
      _ ≤ ‖v - w‖ * ‖σ‖ := abs_real_inner_le_norm _ _
      _ = ‖v - w‖ := by rw [hσ, mul_one]
      _ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ _ := by
        unfold vuRate
        nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg w)]
  unfold vuPair
  have hv := vuRate_pos v
  have hw := vuRate_pos w
  rw [mul_assoc (vuRate v), mul_assoc (vuRate w),
    ENNReal.ofReal_mul hv.le, ENNReal.ofReal_mul hw.le]
  calc
    _ ≤ ENNReal.ofReal (vuRate v * vuRate w) *
        (ENNReal.ofReal (vuGauss q v * |f v|) *
         ENNReal.ofReal (vuGauss q w * |g w|)) :=
      mul_le_mul_left' (ENNReal.ofReal_le_ofReal hi) _
    _ = _ := by rw [ENNReal.ofReal_mul hv.le]; ac_rfl

private lemma vu_collision_algebra (a b c d e f g h k : ℝ) :
    k * (a * b + a * b - c * d - c * d) -
      k * (e * f + e * f - g * h - g * h) =
      2 * ((k * ((a - e) * b) + k * (e * (b - f))) -
        (k * ((c - g) * d) + k * (g * (d - h)))) := by
  ring

private lemma vu_pair_weight {q : ℝ} (hq : 0 ≤ q) (f g : Vel → ℝ)
    (v w σ : Vel) :
    ENNReal.ofReal (vuGauss q v) *
      vuAbs (|inner ℝ (v - w) σ| * (f v * g w)) ≤ vuPair q f g v w σ := by
  have hv := vuGauss_pos q v
  have hw := vuGauss_pos q w
  have h1 := vuGauss_one hq w
  unfold vuPair
  rw [vuAbs_mul, vuAbs_mul, ENNReal.ofReal_mul hv.le, ENNReal.ofReal_mul hw.le]
  have he : vuAbs |inner ℝ (v - w) σ| =
      ENNReal.ofReal |inner ℝ (v - w) σ| := by simp [vuAbs]
  rw [he]
  calc
    _ = ENNReal.ofReal |inner ℝ (v - w) σ| *
        ((ENNReal.ofReal (vuGauss q v) * vuAbs (f v)) *
          (1 * vuAbs (g w))) := by rw [one_mul]; ac_rfl
    _ ≤ _ := by
      unfold vuAbs
      gcongr
      exact (ENNReal.one_le_ofReal).mpr h1

private lemma vu_post_pair_weight {q : ℝ} (hq : 0 ≤ q) (f g : Vel → ℝ)
    (v w : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    ENNReal.ofReal (vuGauss q v) *
      vuAbs (|inner ℝ (v - w) σ| *
        (f (elasticPostVel v w σ) * g (elasticPostVelStar v w σ))) ≤
      vuPair q f g (elasticPostVel v w σ) (elasticPostVelStar v w σ) σ := by
  let x := elasticPostVel v w σ
  let y := elasticPostVelStar v w σ
  have hx := vuGauss_pos q x
  have hy := vuGauss_pos q y
  have hga : vuGauss q v ≤ vuGauss q x * vuGauss q y := by
    rw [show vuGauss q x * vuGauss q y = vuGauss q v * vuGauss q w from
      vu_gauss_balance q v w hσ]
    exact le_mul_of_one_le_right (vuGauss_pos q v).le (vuGauss_one hq w)
  have hi : |inner ℝ (x - y) σ| = |inner ℝ (v - w) σ| := by
    unfold x y
    rw [inner_elasticPostVel_sub_eq_neg v w hσ, abs_neg]
  change ENNReal.ofReal (vuGauss q v) *
    vuAbs (|inner ℝ (v - w) σ| * (f x * g y)) ≤ vuPair q f g x y σ
  unfold vuPair
  rw [hi, vuAbs_mul, vuAbs_mul, ENNReal.ofReal_mul hx.le,
    ENNReal.ofReal_mul hy.le]
  have he : vuAbs |inner ℝ (v - w) σ| =
      ENNReal.ofReal |inner ℝ (v - w) σ| := by simp [vuAbs]
  rw [he]
  calc
    _ ≤ ENNReal.ofReal (vuGauss q x * vuGauss q y) *
        (ENNReal.ofReal |inner ℝ (v - w) σ| * (vuAbs (f x) * vuAbs (g y))) :=
      mul_le_mul_left' (ENNReal.ofReal_le_ofReal hga) _
    _ = _ := by
      rw [ENNReal.ofReal_mul hx.le]
      unfold vuAbs
      ac_rfl

private lemma vu_raw_pointwise {q : ℝ} (hq : 0 ≤ q) (f g : Vel → ℝ)
    (v w : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    let u := fun z => f z - g z
    let x := elasticPostVel v w σ
    let y := elasticPostVelStar v w σ
    ENNReal.ofReal (vuGauss q v) * vuAbs (vuRaw f v w σ - vuRaw g v w σ) ≤
      2 * ((vuPair q u f x y σ + vuPair q g u x y σ) +
        (vuPair q u f v w σ + vuPair q g u v w σ)) := by
  dsimp only
  unfold vuRaw
  rw [vu_collision_algebra, vuAbs_mul, show vuAbs 2 = 2 by norm_num [vuAbs],
    mul_left_comm]
  apply mul_le_mul_right'
  let u := fun z => f z - g z
  let x := elasticPostVel v w σ
  let y := elasticPostVelStar v w σ
  let k := |inner ℝ (v - w) σ|
  have h1 := vu_post_pair_weight hq u f v w hσ
  have h2 := vu_post_pair_weight hq g u v w hσ
  have h3 := vu_pair_weight hq u f v w σ
  have h4 := vu_pair_weight hq g u v w σ
  have hh := vuAbs_sub (k * (u x * f y) + k * (g x * u y))
    (k * (u v * f w) + k * (g v * u w))
  have hh' := hh.trans (add_le_add (vuAbs_add _ _) (vuAbs_add _ _))
  apply (mul_le_mul_right' hh' (ENNReal.ofReal (vuGauss q v))).trans
  simp only [mul_add]
  exact add_le_add (add_le_add h1 h2) (add_le_add h3 h4)

private noncomputable def vuSphereMass : ℝ≥0∞ := sphereSurfaceMeasure 3 Set.univ

private lemma vuSphereMass_finite : vuSphereMass ≠ ⊤ :=
  (measure_lt_top (sphereSurfaceMeasure 3) Set.univ).ne

private noncomputable def vuCollisionConst (M : ℝ≥0∞) : ℝ≥0∞ :=
  8 * vuSphereMass * M

private lemma vuCollisionConst_finite {M : ℝ≥0∞} (hM : M ≠ ⊤) :
    vuCollisionConst M ≠ ⊤ := by
  unfold vuCollisionConst
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) vuSphereMass_finite) hM

private abbrev VuTriple := (Vel × Vel) × Vel

private noncomputable def vuPost (z : VuTriple) : VuTriple :=
  ((elasticPostVel z.1.1 z.1.2 z.2, elasticPostVelStar z.1.1 z.1.2 z.2), z.2)

private noncomputable def vuTripleMeasure : Measure VuTriple :=
  (volume : Measure (Vel × Vel)).prod (sphereSurfaceMeasure 3)

private noncomputable def vuInnerMeasure : Measure (Vel × Vel) :=
  (volume : Measure Vel).prod (sphereSurfaceMeasure 3)

private lemma vu_inner_meas {α : Type*} [MeasurableSpace α]
    {v w : α → Vel} (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun z => (inner ℝ (v z) (w z) : ℝ)) := by
  have h : Continuous (fun p : Vel × Vel => (inner ℝ p.1 p.2 : ℝ)) := by
    fun_prop
  exact h.measurable.comp (hv.prodMk hw)

private lemma vu_post_meas : Measurable vuPost := by
  have hi := vu_inner_meas
    (show Measurable (fun z : VuTriple => z.1.1 - z.1.2) by fun_prop)
    (show Measurable (fun z : VuTriple => z.2) by fun_prop)
  have hs := hi.smul (show Measurable (fun z : VuTriple => z.2) by fun_prop)
  exact ((measurable_fst.fst.sub hs).prodMk
    (measurable_fst.snd.add hs)).prodMk measurable_snd

private lemma vu_raw_meas {α : Type*} [MeasurableSpace α]
    {F : α → Vel → ℝ} {v w σ : α → Vel}
    (hF : ∀ u : α → Vel, Measurable u → Measurable (fun z => F z (u z)))
    (hv : Measurable v) (hw : Measurable w) (hσ : Measurable σ) :
    Measurable (fun z => vuRaw (F z) (v z) (w z) (σ z)) := by
  have hi := vu_inner_meas (hv.sub hw) hσ
  have hs := hi.smul hσ
  have hx : Measurable (fun z => elasticPostVel (v z) (w z) (σ z)) :=
    hv.sub hs
  have hy : Measurable (fun z => elasticPostVelStar (v z) (w z) (σ z)) :=
    hw.add hs
  have ha := (hF _ hx).mul (hF _ hy)
  have hb := (hF _ hv).mul (hF _ hw)
  exact hi.abs.mul (((ha.add ha).sub hb).sub hb)

private lemma vu_raw_fixed_meas {f : Vel → ℝ} (hf : Measurable f) :
    Measurable (fun z : VuTriple => vuRaw f z.1.1 z.1.2 z.2) :=
  vu_raw_meas (F := fun _ => f) (fun _ hu => hf.comp hu)
    measurable_fst.fst measurable_fst.snd measurable_snd

private lemma vu_pair_meas (q : ℝ) {f g : Vel → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun z : VuTriple => vuPair q f g z.1.1 z.1.2 z.2) := by
  have hi := vu_inner_meas
    (show Measurable (fun z : VuTriple => z.1.1 - z.1.2) by fun_prop)
    (show Measurable (fun z : VuTriple => z.2) by fun_prop)
  have h1 : Measurable (fun z : VuTriple => vuGauss q z.1.1 * |f z.1.1|) := by
    unfold vuGauss
    fun_prop
  have h2 : Measurable (fun z : VuTriple => vuGauss q z.1.2 * |g z.1.2|) := by
    unfold vuGauss
    fun_prop
  exact hi.abs.ennreal_ofReal.mul
    (h1.ennreal_ofReal.mul h2.ennreal_ofReal)

private lemma vu_post_integral (L : VuTriple → ℝ≥0∞) (hL : Measurable L) :
    (∫⁻ z, L (vuPost z) ∂vuTripleMeasure) =
      ∫⁻ z, L z ∂vuTripleMeasure := by
  have hm : Measurable (fun z => L (vuPost z)) := hL.comp vu_post_meas
  unfold vuTripleMeasure
  rw [lintegral_prod_symm _ hm.aemeasurable,
    lintegral_prod_symm _ hL.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
  let T := elasticCollisionEquiv σ hσ
  let J := fun p : Vel × Vel => L (p, σ)
  have hJ : Measurable J :=
    hL.comp (measurable_id.prodMk measurable_const)
  have hT : MeasurePreserving T volume volume :=
    measurePreserving_elasticCollisionEquiv σ hσ
  change (∫⁻ p : Vel × Vel, J (T p)) = ∫⁻ p : Vel × Vel, J p
  rw [← lintegral_map hJ hT.measurable, hT.map_eq]

private lemma vu_triple_reorder (L : VuTriple → ℝ≥0∞) (hL : Measurable L) :
    (∫⁻ z, L z ∂vuTripleMeasure) =
      ∫⁻ v : Vel, ∫⁻ p : Vel × Vel, L ((v, p.1), p.2) ∂vuInnerMeasure := by
  let J := fun p : Vel × Vel =>
    ∫⁻ σ, L (p, σ) ∂sphereSurfaceMeasure 3
  have hJ : Measurable J := hL.lintegral_prod_right'
  unfold vuTripleMeasure
  rw [lintegral_prod _ hL.aemeasurable]
  change (∫⁻ p, J p ∂((volume : Measure Vel).prod (volume : Measure Vel))) = _
  rw [lintegral_prod _ hJ.aemeasurable]
  apply lintegral_congr
  intro v
  have hm : Measurable (fun p : Vel × Vel => L ((v, p.1), p.2)) :=
    hL.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  unfold vuInnerMeasure
  rw [lintegral_prod _ hm.aemeasurable]

private lemma vu_pair_integral (q : ℝ) {f g : Vel → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ z : VuTriple, vuPair q f g z.1.1 z.1.2 z.2 ∂vuTripleMeasure) ≤
      vuMoment q f * vuMoment q g * vuSphereMass := by
  let B := fun (k : Vel → ℝ) (v : Vel) =>
    ENNReal.ofReal (vuRate v * vuGauss q v * |k v|)
  have hBf : Measurable (B f) := by
    unfold B vuRate vuGauss
    fun_prop
  have hBg : Measurable (B g) := by
    unfold B vuRate vuGauss
    fun_prop
  have hprod : Measurable (fun p : Vel × Vel => B f p.1 * B g p.2) :=
    (hBf.comp measurable_fst).mul (hBg.comp measurable_snd)
  have he : (∫⁻ p : Vel × Vel, B f p.1 * B g p.2) =
      vuMoment q f * vuMoment q g := by
    rw [show (volume : Measure (Vel × Vel)) =
      (volume : Measure Vel).prod (volume : Measure Vel) from rfl,
      lintegral_prod _ hprod.aemeasurable]
    calc
      _ = ∫⁻ v : Vel, B f v * vuMoment q g := by
        apply lintegral_congr
        intro v
        exact lintegral_const_mul (B f v) hBg
      _ = _ := lintegral_mul_const _ hBf
  unfold vuTripleMeasure
  rw [lintegral_prod_symm _ (vu_pair_meas q hf hg).aemeasurable]
  calc
    _ ≤ ∫⁻ _σ : Vel, vuMoment q f * vuMoment q g ∂sphereSurfaceMeasure 3 := by
      apply lintegral_mono_ae
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
      rw [← he]
      apply lintegral_mono
      intro p
      exact vu_pair_bound q f g p.1 p.2 hσ
    _ = _ := by rw [lintegral_const]; rfl

private lemma vu_zero_moment (q : ℝ) :
    vuMoment q (fun _ => 0) = 0 := by
  simp [vuMoment]

private lemma vu_raw_mass_bound {q : ℝ} (hq : 0 ≤ q)
    {f g : Vel → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ≥0∞} (hfM : vuMoment q f ≤ M) (hgM : vuMoment q g ≤ M) :
    (∫⁻ v : Vel, ENNReal.ofReal (vuGauss q v) *
      ∫⁻ p : Vel × Vel, vuAbs (vuRaw f v p.1 p.2 - vuRaw g v p.1 p.2)
        ∂vuInnerMeasure) ≤
      vuCollisionConst M * vuMoment q (fun v => f v - g v) := by
  let u := fun v => f v - g v
  let P := fun z : VuTriple =>
    vuPair q u f z.1.1 z.1.2 z.2 + vuPair q g u z.1.1 z.1.2 z.2
  let L := fun z : VuTriple =>
    ENNReal.ofReal (vuGauss q z.1.1) *
      vuAbs (vuRaw f z.1.1 z.1.2 z.2 - vuRaw g z.1.1 z.1.2 z.2)
  have hu : Measurable u := hf.sub hg
  have hP : Measurable P :=
    (vu_pair_meas q hu hf).add (vu_pair_meas q hg hu)
  have hW : Measurable (fun z : VuTriple => vuGauss q z.1.1) := by
    unfold vuGauss
    fun_prop
  have hL : Measurable L :=
    hW.ennreal_ofReal.mul
      ((vu_raw_fixed_meas hf).sub (vu_raw_fixed_meas hg)).abs.ennreal_ofReal
  have hPbound : (∫⁻ z, P z ∂vuTripleMeasure) ≤
      2 * (vuMoment q u * M * vuSphereMass) := by
    unfold P
    rw [lintegral_add_left (vu_pair_meas q hu hf), two_mul]
    apply add_le_add
    · apply (vu_pair_integral q hu hf).trans
      gcongr
    · apply (vu_pair_integral q hg hu).trans
      rw [mul_comm (vuMoment q u) M]
      gcongr
  have hσ : ∀ᵐ z ∂vuTripleMeasure, ‖z.2‖ = 1 := by
    unfold vuTripleMeasure
    exact Measure.quasiMeasurePreserving_snd.ae
      (ae_norm_eq_one_sphereSurfaceMeasure (d := 3))
  calc
    _ = ∫⁻ z, L z ∂vuTripleMeasure := by
      rw [vu_triple_reorder L hL]
      apply lintegral_congr
      intro v
      exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ z, 2 * (P (vuPost z) + P z) ∂vuTripleMeasure := by
      apply lintegral_mono_ae
      filter_upwards [hσ] with z hz
      exact vu_raw_pointwise hq f g z.1.1 z.1.2 hz
    _ = 2 * ((∫⁻ z, P z ∂vuTripleMeasure) +
        ∫⁻ z, P z ∂vuTripleMeasure) := by
      have hm : Measurable (fun z => P (vuPost z)) := hP.comp vu_post_meas
      rw [lintegral_const_mul' _ _ (by norm_num : (2 : ℝ≥0∞) ≠ ⊤),
        lintegral_add_left hm, vu_post_integral P hP]
    _ ≤ 2 * (2 * (vuMoment q u * M * vuSphereMass) +
        2 * (vuMoment q u * M * vuSphereMass)) :=
      mul_le_mul_right' (add_le_add hPbound hPbound) _
    _ = _ := by
      change _ = 8 * vuSphereMass * M * vuMoment q u
      ring

private lemma vu_integrable_of_abs {α : Type*} [MeasurableSpace α]
    {m : Measure α} {f : α → ℝ} (hf : Measurable f)
    (hi : (∫⁻ x, vuAbs (f x) ∂m) ≠ ⊤) : Integrable f m := by
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simpa only [Real.norm_eq_abs, vuAbs] using lt_top_iff_ne_top.mpr hi

private lemma vu_raw_inner_meas {f : Vel → ℝ} (hf : Measurable f) (v : Vel) :
    Measurable (fun p : Vel × Vel => vuRaw f v p.1 p.2) :=
  (vu_raw_fixed_meas hf).comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

private lemma vu_raw_integrable {q : ℝ} (hq : 0 ≤ q)
    {f : Vel → ℝ} (hf : Measurable f) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hfM : vuMoment q f ≤ M) :
    ∀ᵐ v : Vel, Integrable (fun p : Vel × Vel => vuRaw f v p.1 p.2)
      vuInnerMeasure := by
  have hf0 := (vuMoment_mono hq f).trans hfM
  have hz : vuMoment 0 (fun _ => 0) ≤ M := by
    rw [vu_zero_moment]
    exact bot_le
  have hb := vu_raw_mass_bound (q := 0) le_rfl hf measurable_const hf0 hz
  have he : ∀ v w σ, vuRaw (fun _ => 0) v w σ = 0 := by
    intros
    simp [vuRaw]
  simp only [vuGauss, zero_mul, Real.exp_zero, ENNReal.ofReal_one,
    one_mul, he, sub_zero] at hb
  have hfin : (∫⁻ v : Vel, ∫⁻ p : Vel × Vel,
      vuAbs (vuRaw f v p.1 p.2) ∂vuInnerMeasure) ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (vuCollisionConst_finite hM)
        (ne_top_of_le_ne_top hM hf0)) hb
  have hm : Measurable (fun z : Vel × (Vel × Vel) =>
      vuAbs (vuRaw f z.1 z.2.1 z.2.2)) :=
    ((vu_raw_fixed_meas hf).comp
      ((measurable_fst.prodMk measurable_snd.fst).prodMk
        measurable_snd.snd)).abs.ennreal_ofReal
  have hmi : Measurable (fun v : Vel =>
      ∫⁻ p : Vel × Vel, vuAbs (vuRaw f v p.1 p.2) ∂vuInnerMeasure) := by
    unfold vuInnerMeasure
    exact hm.lintegral_prod_right'
  filter_upwards [ae_lt_top hmi hfin] with v hv
  exact vu_integrable_of_abs (vu_raw_inner_meas hf v) hv.ne

private lemma vu_raw_diff_le (f g : Vel → ℝ) (v : Vel)
    (hf : Integrable (fun p : Vel × Vel => vuRaw f v p.1 p.2) vuInnerMeasure)
    (hg : Integrable (fun p : Vel × Vel => vuRaw g v p.1 p.2) vuInnerMeasure) :
    vuAbs (boltzmannQ f f v - boltzmannQ g g v) ≤
      ∫⁻ p : Vel × Vel, vuAbs (vuRaw f v p.1 p.2 - vuRaw g v p.1 p.2)
        ∂vuInnerMeasure := by
  have he (k : Vel → ℝ)
      (hk : Integrable (fun p : Vel × Vel => vuRaw k v p.1 p.2) vuInnerMeasure) :
      boltzmannQ k k v = (1 / 4 : ℝ) *
        ∫ p : Vel × Vel, vuRaw k v p.1 p.2 ∂vuInnerMeasure := by
    unfold vuInnerMeasure at hk ⊢
    rw [integral_prod _ hk]
    rfl
  rw [he f hf, he g hg, ← mul_sub, ← integral_sub hf hg, vuAbs_mul]
  have hc : vuAbs (1 / 4) ≤ 1 := by
    unfold vuAbs
    norm_num
  apply (mul_le_mul_left' hc _).trans
  rw [one_mul]
  exact vuAbs_integral _

private lemma vu_raw_integral_bound {q : ℝ} (hq : 0 ≤ q)
    {f g : Vel → ℝ} (hf : Measurable f) (hg : Measurable g)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hfM : vuMoment q f ≤ M) (hgM : vuMoment q g ≤ M) :
    (∫⁻ v : Vel, ENNReal.ofReal (vuGauss q v) *
      vuAbs (boltzmannQ f f v - boltzmannQ g g v)) ≤
      vuCollisionConst M * vuMoment q (fun v => f v - g v) := by
  apply le_trans _ (vu_raw_mass_bound hq hf hg hfM hgM)
  apply lintegral_mono_ae
  filter_upwards [vu_raw_integrable hq hf hM hfM,
    vu_raw_integrable hq hg hM hgM] with v hv hw
  exact mul_le_mul_right' (vu_raw_diff_le f g v hv hw) _

private noncomputable def vuWeight (b d C t x : ℝ) (v : Vel) : ℝ :=
  Real.exp (-|x|) * Real.exp (C * (b - t)) * vuGauss (d * (b - t)) v

private lemma vuWeight_pos (b d C t x : ℝ) (v : Vel) :
    0 < vuWeight b d C t x v := by
  unfold vuWeight vuGauss
  positivity

private lemma vu_weight_formula (b d C t x : ℝ) (v : Vel) :
    vuWeight b d C t x v =
      Real.exp (-|x| + C * (b - t) + d * (b - t) * ‖v‖ ^ 2) := by
  unfold vuWeight vuGauss
  rw [Real.exp_add, Real.exp_add]

private lemma vu_transport_constant {d A : ℝ} (hd : 0 < d) (hA : 0 < A) :
    ∃ C > 0, ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2 := by
  refine ⟨A + (A + 1) ^ 2 / (4 * d), by positivity, ?_⟩
  intro v
  unfold vuRate
  have hsq := sq_nonneg (2 * d * ‖v‖ - (A + 1))
  field_simp
  <;> nlinarith

private lemma vu_coord (v : Vel) : |v 0| ≤ ‖v‖ := by
  simpa only [Real.norm_eq_abs] using
    (PiLp.norm_apply_le v (0 : Fin 3))

private lemma vu_weight_transport {b d C A : ℝ}
    (hC : ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2)
    {s t : ℝ} (hst : s ≤ t) (x : ℝ) (v : Vel) :
    vuWeight b d C t (x + t * v 0) v ≤
      vuWeight b d C s (x + s * v 0) v *
        Real.exp (-(A * vuRate v) * (t - s)) := by
  rw [vu_weight_formula, vu_weight_formula, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have ht : |x + s * v 0| ≤ |x + t * v 0| + (t - s) * ‖v‖ := by
    calc
      _ = |(x + t * v 0) - (t - s) * v 0| := by congr 1; ring
      _ ≤ |x + t * v 0| + |(t - s) * v 0| := abs_sub _ _
      _ ≤ _ := by
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
        exact add_le_add le_rfl
          (mul_le_mul_of_nonneg_left (vu_coord v) (sub_nonneg.mpr hst))
  have h := mul_le_mul_of_nonneg_right (hC v) (sub_nonneg.mpr hst)
  linarith

private lemma vu_weight_antitone {b d C A : ℝ} (hA : 0 < A)
    (hC : ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2)
    {s t : ℝ} (hst : s ≤ t) (x : ℝ) (v : Vel) :
    vuWeight b d C t (x + t * v 0) v ≤
      vuWeight b d C s (x + s * v 0) v := by
  apply (vu_weight_transport (b := b) hC hst x v).trans
  apply mul_le_of_le_one_right (vuWeight_pos _ _ _ _ _ _).le
  apply Real.exp_le_one_iff.mpr
  exact mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (mul_pos hA (vuRate_pos v)).le) (sub_nonneg.mpr hst)

private lemma vu_time_kernel {A r s b : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hsb : s ≤ b) :
    (∫⁻ t in Icc s b, ENNReal.ofReal
      (r * Real.exp (-(A * r) * (t - s)))) ≤ ENNReal.ofReal A⁻¹ := by
  let f := fun t : ℝ => r * Real.exp (-(A * r) * (t - s))
  let F := fun t : ℝ => -A⁻¹ * Real.exp (-(A * r) * (t - s))
  have hf : Continuous f := by unfold f; fun_prop
  have hF : ∀ t : ℝ, HasDerivAt F (f t) t := by
    intro t
    have h := ((((hasDerivAt_id' t).sub_const s).const_mul (-(A * r))).exp).const_mul
      (-A⁻¹)
    unfold F f
    convert h using 1
    field_simp
    <;> ring
  have hint : IntegrableOn f (Icc s b) := hf.integrableOn_Icc
  change (∫⁻ t in Icc s b, ENNReal.ofReal (f t)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun t => show 0 ≤ f t by unfold f; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hsb]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hF t) (hf.intervalIntegrable _ _)]
  unfold F
  rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  have h := mul_nonneg (inv_pos.mpr hA).le
    (Real.exp_pos (-(A * r) * (b - s))).le
  linarith

private abbrev VuPhase := ℝ × Vel

private noncomputable def vuFlow (t : ℝ) (p : VuPhase) : VuPhase :=
  (p.1 + t * p.2 0, p.2)

private lemma vuFlow_meas (t : ℝ) : Measurable (vuFlow t) := by
  unfold vuFlow
  fun_prop

private lemma vuFlow_comp (s t : ℝ) (p : VuPhase) :
    vuFlow s (vuFlow t p) = vuFlow (s + t) p := by
  unfold vuFlow
  apply Prod.ext
  · dsimp
    ring
  · rfl

private lemma vuFlow_inverse (t : ℝ) (p : VuPhase) :
    vuFlow t (vuFlow (-t) p) = p := by
  rw [vuFlow_comp, add_neg_cancel]
  simp [vuFlow]

private lemma vuFlow_lintegral (t : ℝ) (f : VuPhase → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ p : VuPhase, f (vuFlow t p)) = ∫⁻ p : VuPhase, f p := by
  rw [show (volume : Measure VuPhase) =
    (volume : Measure ℝ).prod (volume : Measure Vel) from rfl]
  have hm : Measurable (fun p => f (vuFlow t p)) := hf.comp (vuFlow_meas t)
  rw [lintegral_prod_symm _ hm.aemeasurable,
    lintegral_prod_symm _ hf.aemeasurable]
  apply lintegral_congr
  intro v
  change (∫⁻ x : ℝ, f (x + t * v 0, v)) = ∫⁻ x : ℝ, f (x, v)
  exact lintegral_add_right_eq_self (fun x : ℝ => f (x, v)) (t * v 0)

private lemma vuFlow_preserving (t : ℝ) :
    MeasurePreserving (vuFlow t) volume volume := by
  refine ⟨vuFlow_meas t, ?_⟩
  ext S hS
  rw [Measure.map_apply (vuFlow_meas t) hS]
  have he := vuFlow_lintegral t (S.indicator (fun _ : VuPhase => (1 : ℝ≥0∞)))
    (measurable_const.indicator hS)
  have hcomp : (fun p => S.indicator (fun _ => (1 : ℝ≥0∞)) (vuFlow t p)) =
      (vuFlow t ⁻¹' S).indicator (fun _ => (1 : ℝ≥0∞)) := by
    funext p
    by_cases hp : vuFlow t p ∈ S <;> simp [hp]
  rw [hcomp, lintegral_indicator (hS.preimage (vuFlow_meas t)),
    lintegral_indicator hS] at he
  simpa using he

private noncomputable def vuAlong (F : ℝ → ℝ → Vel → ℝ) (s : ℝ)
    (p : VuPhase) : ℝ :=
  F s (vuFlow s p).1 p.2

private noncomputable def vuSource (F : ℝ → ℝ → Vel → ℝ) (s : ℝ)
    (p : VuPhase) : ℝ :=
  boltzmannQ (F s (vuFlow s p).1) (F s (vuFlow s p).1) p.2

private lemma vuAlong_meas {F : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun z : ℝ × VuPhase => vuAlong F z.1 z.2) := by
  have hm : Measurable (fun z : ℝ × VuPhase =>
      (z.1, (vuFlow z.1 z.2).1, z.2.2)) := by
    unfold vuFlow
    fun_prop
  exact hF.comp hm

private noncomputable def vuFieldQ (F : ℝ → ℝ → Vel → ℝ) (t x : ℝ) (v : Vel) :=
  boltzmannQ (F t x) (F t x) v

private lemma vuFieldQ_meas {F : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel => vuFieldQ F p.1 p.2.1 p.2.2) := by
  let R := fun z : ((ℝ × VuPhase) × Vel) × Vel =>
    vuRaw (F z.1.1.1 z.1.1.2.1) z.1.1.2.2 z.1.2 z.2
  have hm : Measurable R := by
    apply vu_raw_meas (F := fun z : ((ℝ × VuPhase) × Vel) × Vel =>
      F z.1.1.1 z.1.1.2.1)
    · intro u hu
      exact hF.comp (measurable_fst.fst.fst.prodMk
        (measurable_fst.fst.snd.fst.prodMk hu))
    · exact measurable_fst.fst.snd.snd
    · exact measurable_fst.snd
    · exact measurable_snd
  have hi : StronglyMeasurable (fun z : (ℝ × VuPhase) × Vel =>
      ∫ σ, R (z, σ) ∂sphereSurfaceMeasure 3) :=
    hm.stronglyMeasurable.integral_prod_right'
  have hj : StronglyMeasurable (fun z : ℝ × VuPhase =>
      ∫ w : Vel, ∫ σ, R ((z, w), σ) ∂sphereSurfaceMeasure 3) :=
    hi.integral_prod_right'
  exact measurable_const.mul hj.measurable

private lemma vuSource_meas {F : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun z : ℝ × VuPhase => vuSource F z.1 z.2) :=
  vuAlong_meas (F := vuFieldQ F) (vuFieldQ_meas hF)

private lemma vu_characteristic {ε a b : ℝ} {F : ℝ → ℝ → Vel → ℝ}
    (hF : IsSignedIntegralSolOn ε a b F) {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ p : VuPhase, vuAlong F t p = vuAlong F a p +
      ε⁻¹ * ∫ s in a..t, vuSource F s p := by
  have h := (vuFlow_preserving t).quasiMeasurePreserving.ae (hF t ht)
  filter_upwards [h] with p hp
  change F t (p.1 + t * p.2 0) p.2 =
    F a (p.1 + t * p.2 0 - (t - a) * p.2 0) p.2 +
    ε⁻¹ * ∫ s in a..t,
      boltzmannQ (F s (p.1 + t * p.2 0 - (t - s) * p.2 0))
        (F s (p.1 + t * p.2 0 - (t - s) * p.2 0)) p.2 at hp
  have hx : ∀ s : ℝ, p.1 + t * p.2 0 - (t - s) * p.2 0 =
      p.1 + s * p.2 0 := by
    intro s
    ring
  simp only [hx] at hp
  exact hp

private lemma vu_initial {a : ℝ} {F G : ℝ → ℝ → Vel → ℝ}
    (h : ∀ᵐ p : VuPhase, F a p.1 p.2 = G a p.1 p.2) :
    ∀ᵐ p : VuPhase, vuAlong F a p = vuAlong G a p :=
  (vuFlow_preserving a).quasiMeasurePreserving.ae h

private lemma vu_characteristic_diff {ε a b : ℝ} {F G : ℝ → ℝ → Vel → ℝ}
    (hF : IsSignedIntegralSolOn ε a b F)
    (hG : IsSignedIntegralSolOn ε a b G)
    (h0 : ∀ᵐ p : VuPhase, F a p.1 p.2 = G a p.1 p.2)
    (hiF : ∀ᵐ p : VuPhase, IntegrableOn (fun s => vuSource F s p) (Icc a b))
    (hiG : ∀ᵐ p : VuPhase, IntegrableOn (fun s => vuSource G s p) (Icc a b))
    {t : ℝ} (ht : t ∈ Icc a b) :
    ∀ᵐ p : VuPhase, vuAlong F t p - vuAlong G t p =
      ε⁻¹ * ∫ s in Icc a t, (vuSource F s p - vuSource G s p) := by
  filter_upwards [vu_characteristic hF ht, vu_characteristic hG ht,
    vu_initial h0, hiF, hiG] with p h1 h2 h3 hi1 hi2
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  rw [h1, h2, h3, intervalIntegral.integral_of_le ht.1,
    intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc, integral_sub (hi1.mono_set hsub) (hi2.mono_set hsub)]
  ring

private noncomputable def vuTrajectoryWeight (b d C : ℝ) (s : ℝ)
    (p : VuPhase) : ℝ :=
  vuWeight b d C s (vuFlow s p).1 p.2

private noncomputable def vuTotal (a b d C : ℝ) (j : Vel → ℝ)
    (H : ℝ → VuPhase → ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc a b, ∫⁻ p : VuPhase,
    ENNReal.ofReal (j p.2) *
      (ENNReal.ofReal (vuTrajectoryWeight b d C s p) * vuAbs (H s p))

private lemma vuTotal_swap (a b d C : ℝ) (j : Vel → ℝ)
    (hj : Measurable j) (H : ℝ → VuPhase → ℝ)
    (hH : Measurable (fun z : ℝ × VuPhase => H z.1 z.2)) :
    vuTotal a b d C j H =
      ∫⁻ p : VuPhase, ∫⁻ s in Icc a b,
        ENNReal.ofReal (j p.2) *
          (ENNReal.ofReal (vuTrajectoryWeight b d C s p) * vuAbs (H s p)) := by
  unfold vuTotal
  apply lintegral_lintegral_swap
  have hm : Measurable (fun z : ℝ × VuPhase =>
      ENNReal.ofReal (j z.2.2) *
        (ENNReal.ofReal (vuTrajectoryWeight b d C z.1 z.2) * vuAbs (H z.1 z.2))) := by
    have hw : Measurable (fun z : ℝ × VuPhase =>
        vuTrajectoryWeight b d C z.1 z.2) := by
      unfold vuTrajectoryWeight vuWeight vuGauss vuFlow
      fun_prop
    exact ((hj.comp measurable_snd.snd).ennreal_ofReal).mul
      (hw.ennreal_ofReal.mul hH.abs.ennreal_ofReal)
  exact hm.aemeasurable

private lemma vu_trajectory_meas (b d C : ℝ) :
    Measurable (fun z : ℝ × VuPhase => vuTrajectoryWeight b d C z.1 z.2) := by
  unfold vuTrajectoryWeight vuWeight vuGauss vuFlow
  fun_prop

private lemma vu_triangle_left {a b t : ℝ} (ht : t ∈ Icc a b)
    (J : ℝ → ℝ≥0∞) :
    (∫⁻ s in Icc a b, if s ≤ t then J s else 0) =
      ∫⁻ s in Icc a t, J s := by
  have he : Iic t ∩ Icc a b = Icc a t := by
    ext s
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans ht.2⟩⟩
  change (∫⁻ s in Icc a b, (Iic t).indicator J s) = _
  rw [lintegral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, he]

private lemma vu_triangle_right {a b s : ℝ} (hs : s ∈ Icc a b)
    (J : ℝ → ℝ≥0∞) :
    (∫⁻ t in Icc a b, if s ≤ t then J t else 0) =
      ∫⁻ t in Icc s b, J t := by
  have he : Ici s ∩ Icc a b = Icc s b := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hs.1.trans h.1, h.2⟩⟩
  change (∫⁻ t in Icc a b, (Ici s).indicator J t) = _
  rw [lintegral_indicator measurableSet_Ici,
    Measure.restrict_restrict measurableSet_Ici, he]

private lemma vu_time_estimate {a b d C A : ℝ}
    (hA : 0 < A)
    (hC : ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2)
    (p : VuPhase) (H : ℝ → ℝ) (hH : Measurable H) :
    (∫⁻ t in Icc a b, ENNReal.ofReal (vuRate p.2) *
      (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
        ∫⁻ s in Icc a t, vuAbs (H s))) ≤
      ENNReal.ofReal A⁻¹ *
        ∫⁻ s in Icc a b, ENNReal.ofReal (vuTrajectoryWeight b d C s p) *
          vuAbs (H s) := by
  let r := vuRate p.2
  let W := fun t => vuTrajectoryWeight b d C t p
  let J := fun t s : ℝ =>
    if s ≤ t then ENNReal.ofReal r *
      (ENNReal.ofReal (W t) * vuAbs (H s)) else 0
  have hr : 0 < r := vuRate_pos _
  have hW : Measurable W :=
    (vu_trajectory_meas b d C).comp (measurable_id.prodMk measurable_const)
  have hJ : Measurable (fun z : ℝ × ℝ => J z.1 z.2) := by
    unfold J vuAbs
    exact Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (measurable_const.mul ((hW.comp measurable_fst).ennreal_ofReal.mul
        (hH.comp measurable_snd).abs.ennreal_ofReal)) measurable_const
  calc
    _ = ∫⁻ t in Icc a b, ∫⁻ s in Icc a b, J t s := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      change ENNReal.ofReal r * (ENNReal.ofReal (W t) *
        ∫⁻ s in Icc a t, vuAbs (H s)) = ∫⁻ s in Icc a b, J t s
      unfold J
      rw [vu_triangle_left ht,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ s in Icc a b, ∫⁻ t in Icc a b, J t s :=
      lintegral_lintegral_swap hJ.aemeasurable
    _ ≤ _ := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      change (∫⁻ t in Icc a b, J t s) ≤
        ENNReal.ofReal A⁻¹ * (ENNReal.ofReal (W s) * vuAbs (H s))
      unfold J
      rw [vu_triangle_right hs]
      let B := ENNReal.ofReal (W s) * vuAbs (H s)
      have hB : B ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
      calc
        _ ≤ ∫⁻ t in Icc s b,
            ENNReal.ofReal (r * Real.exp (-(A * r) * (t - s))) * B := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          have hw : W t ≤ W s * Real.exp (-(A * r) * (t - s)) :=
            vu_weight_transport (b := b) hC ht.1 p.1 p.2
          have hws : 0 < W s := vuWeight_pos _ _ _ _ _ _
          calc
            _ ≤ ENNReal.ofReal r *
                (ENNReal.ofReal (W s * Real.exp (-(A * r) * (t - s))) *
                  vuAbs (H s)) :=
              mul_le_mul_right'
                (mul_le_mul_left' (ENNReal.ofReal_le_ofReal hw) _) _
            _ = _ := by
              unfold B
              rw [ENNReal.ofReal_mul hws.le, ENNReal.ofReal_mul hr.le]
              ac_rfl
        _ = (∫⁻ t in Icc s b,
            ENNReal.ofReal (r * Real.exp (-(A * r) * (t - s)))) * B :=
          lintegral_mul_const' _ _ hB
        _ ≤ _ := mul_le_mul_left' (vu_time_kernel hA hr hs.2) B

private lemma vu_total_estimate {a b d C A ε : ℝ} (hε : 0 < ε)
    (hA : 0 < A)
    (hC : ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2)
    {U H : ℝ → VuPhase → ℝ}
    (hH : Measurable (fun z : ℝ × VuPhase => H z.1 z.2))
    (he : ∀ t ∈ Icc a b, ∀ᵐ p : VuPhase,
      U t p = ε⁻¹ * ∫ s in Icc a t, H s p) :
    vuTotal a b d C vuRate U ≤
      ENNReal.ofReal ε⁻¹ * (ENNReal.ofReal A⁻¹ *
        vuTotal a b d C (fun _ => 1) H) := by
  let T := fun t (p : VuPhase) =>
    ENNReal.ofReal (vuRate p.2) *
      (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
        ∫⁻ s in Icc a t, vuAbs (H s p))
  have hTm : Measurable (fun z : ℝ × VuPhase => T z.1 z.2) := by
    let R := fun z : (ℝ × VuPhase) × ℝ =>
      if a ≤ z.2 ∧ z.2 ≤ z.1.1 then vuAbs (H z.2 z.1.2) else 0
    have hR : Measurable R := by
      have hs : MeasurableSet {z : (ℝ × VuPhase) × ℝ |
          a ≤ z.2 ∧ z.2 ≤ z.1.1} :=
        (measurableSet_le measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd measurable_fst.fst)
      exact Measurable.ite hs
        (hH.comp (measurable_snd.prodMk measurable_fst.snd)).abs.ennreal_ofReal
        measurable_const
    have hi : Measurable (fun z : ℝ × VuPhase =>
        ∫⁻ s in Icc a z.1, vuAbs (H s z.2)) := by
      have he : (fun z : ℝ × VuPhase =>
          ∫⁻ s in Icc a z.1, vuAbs (H s z.2)) =
          fun z : ℝ × VuPhase => ∫⁻ s : ℝ, R (z, s) := by
        funext z
        rw [← lintegral_indicator measurableSet_Icc]
        apply lintegral_congr
        intro s
        by_cases hs : a ≤ s ∧ s ≤ z.1
        · rw [Set.indicator_of_mem (show s ∈ Icc a z.1 from hs)]
          change vuAbs (H s z.2) =
            if a ≤ s ∧ s ≤ z.1 then vuAbs (H s z.2) else 0
          rw [if_pos hs]
        · rw [Set.indicator_of_notMem (show s ∉ Icc a z.1 from hs)]
          change (0 : ℝ≥0∞) =
            if a ≤ s ∧ s ≤ z.1 then vuAbs (H s z.2) else 0
          rw [if_neg hs]
      rw [he]
      exact hR.lintegral_prod_right'
    have hr : Measurable (fun z : ℝ × VuPhase => vuRate z.2.2) := by
      unfold vuRate
      fun_prop
    exact hr.ennreal_ofReal.mul
      ((vu_trajectory_meas b d C).ennreal_ofReal.mul hi)
  have hTm' : Measurable (fun t => ∫⁻ p : VuPhase, T t p) :=
    hTm.lintegral_prod_right'
  calc
    vuTotal a b d C vuRate U ≤
        ∫⁻ t in Icc a b, ENNReal.ofReal ε⁻¹ * ∫⁻ p : VuPhase, T t p := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono_ae
      filter_upwards [he t ht] with p hp
      rw [hp, vuAbs_mul, show vuAbs ε⁻¹ = ENNReal.ofReal ε⁻¹ by
        unfold vuAbs; rw [abs_of_pos (inv_pos.mpr hε)]]
      unfold T
      calc
        _ ≤ ENNReal.ofReal (vuRate p.2) *
            (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
              (ENNReal.ofReal ε⁻¹ * ∫⁻ s in Icc a t, vuAbs (H s p))) := by
            gcongr
            exact vuAbs_integral _
        _ = _ := by ac_rfl
    _ = ENNReal.ofReal ε⁻¹ * ∫⁻ p : VuPhase, ∫⁻ t in Icc a b, T t p := by
      rw [lintegral_const_mul _ hTm', lintegral_lintegral_swap hTm.aemeasurable]
    _ ≤ _ := by
      apply mul_le_mul_right'
      rw [vuTotal_swap a b d C _ measurable_const H hH,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_mono
      intro p
      simp only [ENNReal.ofReal_one, one_mul]
      have hm : Measurable (fun s => H s p) :=
        hH.comp (measurable_id.prodMk measurable_const)
      exact vu_time_estimate hA hC p _ hm

private noncomputable def vuLocal (q : ℝ) (j f : Vel → ℝ) : ℝ≥0∞ :=
  ∫⁻ v : Vel, ENNReal.ofReal (j v) *
    (ENNReal.ofReal (vuGauss q v) * vuAbs (f v))

private lemma vuLocal_rate (q : ℝ) (f : Vel → ℝ) :
    vuLocal q vuRate f = vuMoment q f := by
  apply lintegral_congr
  intro v
  change ENNReal.ofReal (vuRate v) *
    (ENNReal.ofReal (vuGauss q v) * ENNReal.ofReal |f v|) =
    ENNReal.ofReal (vuRate v * vuGauss q v * |f v|)
  rw [mul_assoc, ENNReal.ofReal_mul (vuRate_pos v).le,
    ENNReal.ofReal_mul (vuGauss_pos q v).le]

private lemma vuLocal_one (q : ℝ) (f : Vel → ℝ) :
    vuLocal q (fun _ => 1) f =
      ∫⁻ v : Vel, ENNReal.ofReal (vuGauss q v) * vuAbs (f v) := by
  simp only [vuLocal, ENNReal.ofReal_one, one_mul]

private lemma vu_slice (b d C t : ℝ) (j : Vel → ℝ) (hj : Measurable j)
    (f : ℝ → Vel → ℝ) (hf : Measurable (fun p : VuPhase => f p.1 p.2)) :
    (∫⁻ p : VuPhase, ENNReal.ofReal (j p.2) *
      (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
        vuAbs (f (vuFlow t p).1 p.2))) =
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-|x|) * Real.exp (C * (b - t))) *
      vuLocal (d * (b - t)) j (f x) := by
  let L := fun p : VuPhase => ENNReal.ofReal (j p.2) *
    (ENNReal.ofReal (vuWeight b d C t p.1 p.2) * vuAbs (f p.1 p.2))
  have hw : Measurable (fun p : VuPhase => vuWeight b d C t p.1 p.2) := by
    unfold vuWeight vuGauss
    fun_prop
  have hm : Measurable L :=
    (hj.comp measurable_snd).ennreal_ofReal.mul
      (hw.ennreal_ofReal.mul hf.abs.ennreal_ofReal)
  calc
    _ = ∫⁻ p : VuPhase, L p := vuFlow_lintegral t L hm
    _ = _ := by
      rw [show (volume : Measure VuPhase) =
        (volume : Measure ℝ).prod (volume : Measure Vel) from rfl,
        lintegral_prod _ hm.aemeasurable]
      apply lintegral_congr
      intro x
      change (∫⁻ v : Vel, L (x, v)) =
        ENNReal.ofReal (Real.exp (-|x|) * Real.exp (C * (b - t))) *
          vuLocal (d * (b - t)) j (f x)
      unfold vuLocal
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro v
      have hp : 0 ≤ Real.exp (-|x|) * Real.exp (C * (b - t)) := by positivity
      change ENNReal.ofReal (j v) *
        (ENNReal.ofReal ((Real.exp (-|x|) * Real.exp (C * (b - t))) *
          vuGauss (d * (b - t)) v) * vuAbs (f x v)) = _
      rw [ENNReal.ofReal_mul hp]
      ac_rfl

private lemma vu_space_int :
    Integrable (fun x : ℝ => Real.exp (-|x|)) := by
  have hl : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Iic 0) := by
    refine (integrableOn_exp_Iic 0).congr_fun ?_ measurableSet_Iic
    intro x hx
    simp [abs_of_nonpos (show x ≤ 0 from hx)]
  have hr : IntegrableOn (fun x : ℝ => Real.exp (-|x|)) (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).congr_fun ?_ measurableSet_Ioi
    intro x hx
    simp [abs_of_pos (show 0 < x from hx)]
  have hu := integrableOn_union.mpr ⟨hl, hr⟩
  simpa only [Iic_union_Ioi, integrableOn_univ] using hu

private lemma vu_total_bound {a b d C : ℝ} (ha : 0 ≤ a) (hC : 0 < C)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) (j : Vel → ℝ) (hj : Measurable j)
    {F : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hb : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuLocal (d * (b - t)) j (F t x) ≤ M) :
    vuTotal a b d C j (vuAlong F) ≠ ⊤ := by
  let E := fun x : ℝ => ENNReal.ofReal (Real.exp (-|x|))
  let B := ENNReal.ofReal (Real.exp (C * b)) * M
  have hB : B ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM
  have hE : (∫⁻ x : ℝ, E x) ≠ ⊤ := by
    unfold E
    rw [← ofReal_integral_eq_lintegral_ofReal vu_space_int
      (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_ne_top
  have hfin : (∫⁻ _t in Icc a b, (∫⁻ x : ℝ, E x) * B) ≠ ⊤ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top hE hB)
      (measure_Icc_lt_top.ne)
  apply ne_top_of_le_ne_top hfin
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hft : Measurable (fun p : VuPhase => F t p.1 p.2) :=
    hF.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ p : VuPhase, ENNReal.ofReal (j p.2) *
    (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
      vuAbs (F t (vuFlow t p).1 p.2))) ≤ (∫⁻ x : ℝ, E x) * B
  rw [vu_slice b d C t j hj (F t) hft, ← lintegral_mul_const' _ _ hB]
  apply lintegral_mono_ae
  filter_upwards [hb t ht] with x hx
  have he : Real.exp (C * (b - t)) ≤ Real.exp (C * b) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (ha.trans ht.1)) hC.le
  change ENNReal.ofReal (Real.exp (-|x|) * Real.exp (C * (b - t))) *
    vuLocal (d * (b - t)) j (F t x) ≤
      ENNReal.ofReal (Real.exp (-|x|)) * (ENNReal.ofReal (Real.exp (C * b)) * M)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  exact mul_le_mul_right'
    ((mul_le_mul_left' (ENNReal.ofReal_le_ofReal he) _).trans
      (mul_le_mul_right' hx _)) _

private lemma vu_total_finite {a b d C M : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hd : 0 < d) (hC : 0 < C) {F : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hM : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuMoment (d * (b - t)) (F t x) ≤ ENNReal.ofReal M) :
    vuTotal a b d C vuRate (vuAlong F) ≠ ⊤ ∧
    vuTotal a b d C (fun _ => 1) (vuSource F) ≠ ⊤ := by
  have hj : Measurable vuRate := by unfold vuRate; fun_prop
  constructor
  · apply vu_total_bound ha hC (M := ENNReal.ofReal M)
      ENNReal.ofReal_ne_top vuRate hj hF
    intro t ht
    filter_upwards [hM t ht] with x hx
    rw [vuLocal_rate]
    exact hx
  · have hfin : vuCollisionConst (ENNReal.ofReal M) * ENNReal.ofReal M ≠ ⊤ :=
      ENNReal.mul_ne_top (vuCollisionConst_finite ENNReal.ofReal_ne_top)
        ENNReal.ofReal_ne_top
    apply vu_total_bound ha hC hfin (fun _ => 1) measurable_const
      (F := vuFieldQ F) (vuFieldQ_meas hF)
    intro t ht
    filter_upwards [hM t ht] with x hx
    have hf : Measurable (F t x) :=
      hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hq : 0 ≤ d * (b - t) :=
      mul_nonneg hd.le (sub_nonneg.mpr ht.2)
    have hz : vuMoment (d * (b - t)) (fun _ => 0) ≤ ENNReal.ofReal M := by
      rw [vu_zero_moment]
      exact bot_le
    have hQ := vu_raw_integral_bound hq hf measurable_const
      ENNReal.ofReal_ne_top hx hz
    have he : ∀ v, boltzmannQ (fun _ => 0) (fun _ => 0) v = 0 := by
      intro v
      simp [boltzmannQ]
    simp only [he, sub_zero] at hQ
    rw [vuLocal_one]
    exact hQ.trans (mul_le_mul_right' hx _)

set_option maxHeartbeats 8000000 in
private lemma vu_total_compare {a b d C : ℝ} {K : ℝ≥0∞} (hK : K ≠ ⊤)
    {H U : ℝ → ℝ → Vel → ℝ}
    (hH : Measurable (fun z : ℝ × VuPhase => H z.1 z.2.1 z.2.2))
    (hU : Measurable (fun z : ℝ × VuPhase => U z.1 z.2.1 z.2.2))
    (h : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuLocal (d * (b - t)) (fun _ => 1) (H t x) ≤
        K * vuLocal (d * (b - t)) vuRate (U t x)) :
    vuTotal a b d C (fun _ => 1) (vuAlong H) ≤
      K * vuTotal a b d C vuRate (vuAlong U) := by
  have hj : Measurable vuRate := by unfold vuRate; fun_prop
  unfold vuTotal
  rw [← lintegral_const_mul' _ _ hK]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  have hHt : Measurable (fun p : VuPhase => H t p.1 p.2) :=
    hH.comp (measurable_const.prodMk measurable_id)
  have hUt : Measurable (fun p : VuPhase => U t p.1 p.2) :=
    hU.comp (measurable_const.prodMk measurable_id)
  have eH := vu_slice b d C t (fun _ => 1) measurable_const (H t) hHt
  have eU := vu_slice b d C t vuRate hj (U t) hUt
  refine eH.le.trans ?_
  refine le_trans ?_ (mul_le_mul_right' eU.ge K)
  rw [← lintegral_const_mul' _ _ hK]
  apply lintegral_mono_ae
  filter_upwards [h t ht] with x hx
  let E := ENNReal.ofReal (Real.exp (-|x|) * Real.exp (C * (b - t)))
  change E * vuLocal (d * (b - t)) (fun _ => 1) (H t x) ≤
    K * (E * vuLocal (d * (b - t)) vuRate (U t x))
  rw [mul_left_comm K E]
  exact mul_le_mul_right' hx E

set_option maxHeartbeats 8000000 in
private lemma vu_total_collision {a b d C : ℝ} (hd : 0 < d)
    {M : ℝ≥0∞} (hM : M ≠ ⊤) {F G : ℝ → ℝ → Vel → ℝ}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    (hfM : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuMoment (d * (b - t)) (F t x) ≤ M)
    (hgM : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuMoment (d * (b - t)) (G t x) ≤ M) :
    vuTotal a b d C (fun _ => 1) (fun s p => vuSource F s p - vuSource G s p) ≤
      vuCollisionConst M *
        vuTotal a b d C vuRate (fun s p => vuAlong F s p - vuAlong G s p) := by
  let U := fun t x v => F t x v - G t x v
  let H := fun t x v => vuFieldQ F t x v - vuFieldQ G t x v
  have hU : Measurable (fun z : ℝ × VuPhase => U z.1 z.2.1 z.2.2) :=
    hF.sub hG
  have hH : Measurable (fun z : ℝ × VuPhase => H z.1 z.2.1 z.2.2) :=
    (vuFieldQ_meas hF).sub (vuFieldQ_meas hG)
  have hK := vuCollisionConst_finite hM
  refine vu_total_compare (a := a) (b := b) (d := d) (C := C)
    (H := H) (U := U) hK hH hU ?_
  intro t ht
  filter_upwards [hfM t ht, hgM t ht] with x hx hy
  have hf : Measurable (F t x) :=
    hF.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hg : Measurable (G t x) :=
    hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have hq : 0 ≤ d * (b - t) := mul_nonneg hd.le (sub_nonneg.mpr ht.2)
  rw [vuLocal_one, vuLocal_rate]
  exact vu_raw_integral_bound hq hf hg hM hx hy

private lemma vu_total_sub (a b d C : ℝ) (j : Vel → ℝ)
    (hj : Measurable j) (F G : ℝ → VuPhase → ℝ)
    (hF : Measurable (fun z : ℝ × VuPhase => F z.1 z.2))
    (hG : Measurable (fun z : ℝ × VuPhase => G z.1 z.2)) :
    vuTotal a b d C j (fun t p => F t p - G t p) ≤
      vuTotal a b d C j F + vuTotal a b d C j G := by
  let L := fun (H : ℝ → VuPhase → ℝ) t (p : VuPhase) =>
    ENNReal.ofReal (j p.2) *
      (ENNReal.ofReal (vuTrajectoryWeight b d C t p) * vuAbs (H t p))
  have hm : Measurable (fun z : ℝ × VuPhase => L F z.1 z.2) := by
    have hw : Measurable (fun z : ℝ × VuPhase =>
        vuTrajectoryWeight b d C z.1 z.2) := by
      unfold vuTrajectoryWeight vuWeight vuGauss vuFlow
      fun_prop
    exact (hj.comp measurable_snd.snd).ennreal_ofReal.mul
      (hw.ennreal_ofReal.mul hF.abs.ennreal_ofReal)
  change _ ≤ (∫⁻ t in Icc a b, ∫⁻ p, L F t p) +
    ∫⁻ t in Icc a b, ∫⁻ p, L G t p
  rw [← lintegral_add_left hm.lintegral_prod_right']
  apply lintegral_mono
  intro t
  have hmt : Measurable (L F t) :=
    hm.comp (measurable_const.prodMk measurable_id)
  change _ ≤ (∫⁻ p : VuPhase, L F t p) + ∫⁻ p : VuPhase, L G t p
  rw [← lintegral_add_left hmt]
  apply lintegral_mono
  intro p
  change ENNReal.ofReal (j p.2) *
    (ENNReal.ofReal (vuTrajectoryWeight b d C t p) *
      vuAbs (F t p - G t p)) ≤ L F t p + L G t p
  unfold L
  rw [← mul_add, ← mul_add]
  exact mul_le_mul_right' (mul_le_mul_right' (vuAbs_sub _ _) _) _

private lemma vu_integrable_lower_bound {a b w : ℝ} {W f : ℝ → ℝ}
    (hw : 0 < w) (hf : Measurable f)
    (hle : ∀ s ∈ Icc a b, w ≤ W s)
    (hi : (∫⁻ s in Icc a b, ENNReal.ofReal (W s) * vuAbs (f s)) ≠ ⊤) :
    IntegrableOn f (Icc a b) := by
  apply vu_integrable_of_abs (m := volume.restrict (Icc a b)) hf
  have hfinite : ENNReal.ofReal w⁻¹ *
      (∫⁻ s in Icc a b, ENNReal.ofReal (W s) * vuAbs (f s)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hi
  apply ne_top_of_le_ne_top hfinite
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  calc
    vuAbs (f s) =
        ENNReal.ofReal w⁻¹ * (ENNReal.ofReal w * vuAbs (f s)) := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hw).le,
        inv_mul_cancel₀ hw.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ _ := mul_le_mul_right'
      (mul_le_mul_left' (ENNReal.ofReal_le_ofReal (hle s hs)) _) _

set_option maxHeartbeats 8000000 in
private lemma vu_source_integrable {a b d C A : ℝ}
    (hA : 0 < A)
    (hC : ∀ v : Vel, A * vuRate v + ‖v‖ ≤ C + d * ‖v‖ ^ 2)
    {H : ℝ → VuPhase → ℝ}
    (hS : Measurable (fun z : ℝ × VuPhase => H z.1 z.2))
    (hi : vuTotal a b d C (fun _ => 1) H ≠ ⊤) :
    ∀ᵐ p : VuPhase, IntegrableOn (fun s => H s p) (Icc a b) := by
  rw [vuTotal_swap a b d C _ measurable_const H hS] at hi
  simp only [ENNReal.ofReal_one, one_mul] at hi
  let L := fun z : VuPhase × ℝ =>
    ENNReal.ofReal (vuTrajectoryWeight b d C z.2 z.1) * vuAbs (H z.2 z.1)
  have hm : Measurable L :=
    ((vu_trajectory_meas b d C).comp measurable_swap).ennreal_ofReal.mul
      (hS.comp measurable_swap).abs.ennreal_ofReal
  have hmi : Measurable (fun p : VuPhase =>
      ∫⁻ s in Icc a b, L (p, s)) :=
    hm.lintegral_prod_right'
  have hfin : (∫⁻ p : VuPhase, ∫⁻ s in Icc a b, L (p, s)) ≠ ⊤ := hi
  filter_upwards [ae_lt_top hmi hfin] with p hp
  have hs : Measurable (fun s => H s p) :=
    hS.comp (measurable_id.prodMk measurable_const)
  have hw : 0 < vuTrajectoryWeight b d C b p := vuWeight_pos _ _ _ _ _ _
  refine vu_integrable_lower_bound
    (W := fun s => vuTrajectoryWeight b d C s p) hw hs ?_ hp.ne
  intro s hst
  exact vu_weight_antitone (b := b) hA hC hst.2 p.1 p.2

private lemma vu_contract_zero {X K : ℝ≥0∞} (hX : X ≠ ⊤) (hK : K ≠ ⊤)
    (h : X ≤ ENNReal.ofReal (K.toReal + 1)⁻¹ * K * X) : X = 0 := by
  by_contra hx
  have hp : 0 < X.toReal := ENNReal.toReal_pos hx hX
  have hk : 0 ≤ K.toReal := ENNReal.toReal_nonneg
  have hk1 : 0 < K.toReal + 1 := by linarith
  have hfin : ENNReal.ofReal (K.toReal + 1)⁻¹ * K * X ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK) hX
  have hr := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_pos.mpr hk1).le] at hr
  have hlt : (K.toReal + 1)⁻¹ * K.toReal < 1 := by
    rw [inv_mul_eq_div]
    exact (div_lt_one hk1).mpr (by linarith)
  exact (not_lt_of_ge hr) (mul_lt_of_lt_one_left hp hlt)

private lemma vu_nested_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} [SFinite n]
    (L : α × β → ℝ≥0∞) (hm : Measurable L)
    (hz : (∫⁻ x, ∫⁻ y, L (x, y) ∂n ∂m) = 0) :
    ∀ᵐ x ∂m, ∀ᵐ y ∂n, L (x, y) = 0 := by
  have hi : Measurable (fun x => ∫⁻ y, L (x, y) ∂n) :=
    hm.lintegral_prod_right'
  have hp : ∀ᵐ x ∂m, (∫⁻ y, L (x, y) ∂n) = 0 :=
    (lintegral_eq_zero_iff hi).mp hz
  filter_upwards [hp] with x hx
  have hmx : Measurable (fun y => L (x, y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  exact (lintegral_eq_zero_iff hmx).mp hx

private lemma vu_weighted_zero {w x : ℝ} (hw : 0 < w)
    (h : ENNReal.ofReal w * vuAbs x = 0) : x = 0 := by
  have hn : ENNReal.ofReal w ≠ 0 := (ENNReal.ofReal_pos.mpr hw).ne'
  have hz : vuAbs x = 0 := (mul_eq_zero.mp h).resolve_left hn
  have ha : |x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hz
  exact abs_eq_zero.mp (le_antisymm ha (abs_nonneg _))

private lemma vu_source_zero {a b d C : ℝ} {H : ℝ → VuPhase → ℝ}
    (hH : Measurable (fun z : ℝ × VuPhase => H z.1 z.2))
    (hz : vuTotal a b d C (fun _ => 1) H = 0) :
    ∀ᵐ p : VuPhase, ∀ᵐ s ∂volume.restrict (Icc a b), H s p = 0 := by
  rw [vuTotal_swap a b d C _ measurable_const H hH] at hz
  simp only [ENNReal.ofReal_one, one_mul] at hz
  have hm : Measurable (fun z : VuPhase × ℝ =>
      ENNReal.ofReal (vuTrajectoryWeight b d C z.2 z.1) * vuAbs (H z.2 z.1)) := by
    have hw : Measurable (fun z : VuPhase × ℝ =>
        vuTrajectoryWeight b d C z.2 z.1) := by
      unfold vuTrajectoryWeight vuWeight vuGauss vuFlow
      fun_prop
    exact hw.ennreal_ofReal.mul (hH.comp measurable_swap).abs.ennreal_ofReal
  have hpa := vu_nested_zero (m := (volume : Measure VuPhase))
    (n := volume.restrict (Icc a b)) _ hm hz
  filter_upwards [hpa] with p hp
  filter_upwards [hp] with s hs
  exact vu_weighted_zero
    (show 0 < vuTrajectoryWeight b d C s p from vuWeight_pos _ _ _ _ _ _) hs

private lemma vu_restore {F G : ℝ → ℝ → Vel → ℝ} {t : ℝ}
    (h : ∀ᵐ p : VuPhase, vuAlong F t p = vuAlong G t p) :
    ∀ᵐ p : VuPhase, F t p.1 p.2 = G t p.1 p.2 := by
  have h' := (vuFlow_preserving (-t)).quasiMeasurePreserving.ae h
  filter_upwards [h'] with p hp
  unfold vuAlong at hp
  rw [vuFlow_inverse] at hp
  exact hp

private lemma vu_unique_from_moments {ε a b D : ℝ}
    (hε : 0 < ε) (ha : 0 ≤ a) (hab : a < b) (hD : 0 < D)
    {M : ℝ≥0∞} (hM : M ≠ ⊤)
    {F G : ℝ → ℝ → Vel → ℝ}
    (hFm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hGm : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    (hF : IsSignedIntegralSolOn ε a b F)
    (hG : IsSignedIntegralSolOn ε a b G)
    (h0 : ∀ᵐ p : VuPhase, F a p.1 p.2 = G a p.1 p.2)
    (hfM : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, vuMoment D (F t x) ≤ M)
    (hgM : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, vuMoment D (G t x) ≤ M) :
    ∀ t ∈ Icc a b, ∀ᵐ p : VuPhase, F t p.1 p.2 = G t p.1 p.2 := by
  let d := D / (b + 1)
  have hb : 0 < b := ha.trans_lt hab
  have hd : 0 < d := by unfold d; positivity
  have hq : ∀ t ∈ Icc a b, d * (b - t) ≤ D := by
    intro t ht
    unfold d
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < b + 1)).mpr
    exact mul_le_mul_of_nonneg_left (by linarith [ht.1]) hD.le
  have hf : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, vuMoment (d * (b - t)) (F t x) ≤ M := by
    intro t ht
    filter_upwards [hfM t ht] with x hx
    exact (vuMoment_mono (hq t ht) _).trans hx
  have hg : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ, vuMoment (d * (b - t)) (G t x) ≤ M := by
    intro t ht
    filter_upwards [hgM t ht] with x hx
    exact (vuMoment_mono (hq t ht) _).trans hx
  let K := ENNReal.ofReal ε⁻¹ * vuCollisionConst M
  have hK : K ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (vuCollisionConst_finite hM)
  let A := K.toReal + 1
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨C, hCp, hC⟩ := vu_transport_constant hd hA
  have hf' : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuMoment (d * (b - t)) (F t x) ≤ ENNReal.ofReal M.toReal := by
    rw [ENNReal.ofReal_toReal hM]
    exact hf
  have hg' : ∀ t ∈ Icc a b, ∀ᵐ x : ℝ,
      vuMoment (d * (b - t)) (G t x) ≤ ENNReal.ofReal M.toReal := by
    rw [ENNReal.ofReal_toReal hM]
    exact hg
  obtain ⟨hFfin, hQFfin⟩ := vu_total_finite ha hab hd hCp hFm hf'
  obtain ⟨hGfin, hQGfin⟩ := vu_total_finite ha hab hd hCp hGm hg'
  have hiF := vu_source_integrable hA hC (vuSource_meas hFm) hQFfin
  have hiG := vu_source_integrable hA hC (vuSource_meas hGm) hQGfin
  let U := fun s p => vuAlong F s p - vuAlong G s p
  let H := fun s p => vuSource F s p - vuSource G s p
  have hHm : Measurable (fun z : ℝ × VuPhase => H z.1 z.2) :=
    (vuSource_meas hFm).sub (vuSource_meas hGm)
  have he : ∀ t ∈ Icc a b, ∀ᵐ p : VuPhase,
      U t p = ε⁻¹ * ∫ s in Icc a t, H s p := by
    intro t ht
    exact vu_characteristic_diff hF hG h0 hiF hiG ht
  let X := vuTotal a b d C vuRate U
  have hX : X ≠ ⊤ := by
    have hj : Measurable vuRate := by unfold vuRate; fun_prop
    have hle := vu_total_sub a b d C vuRate hj (vuAlong F) (vuAlong G)
      (vuAlong_meas hFm) (vuAlong_meas hGm)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hFfin, hGfin⟩) hle
  have hcol : vuTotal a b d C (fun _ => 1) H ≤ vuCollisionConst M * X :=
    vu_total_collision hd hM hFm hGm hf hg
  have hest : X ≤ ENNReal.ofReal ε⁻¹ *
      (ENNReal.ofReal A⁻¹ * vuTotal a b d C (fun _ => 1) H) :=
    vu_total_estimate hε hA hC hHm he
  have hzero : X = 0 := by
    apply vu_contract_zero hX hK
    calc
      X ≤ _ := hest
      _ ≤ ENNReal.ofReal ε⁻¹ *
          (ENNReal.ofReal A⁻¹ * (vuCollisionConst M * X)) :=
        mul_le_mul_right' (mul_le_mul_right' hcol _) _
      _ = ENNReal.ofReal (K.toReal + 1)⁻¹ * K * X := by
        unfold A K
        ac_rfl
  have hQzero : vuTotal a b d C (fun _ => 1) H = 0 := by
    rw [hzero, mul_zero] at hcol
    exact le_antisymm hcol bot_le
  have hHz := vu_source_zero hHm hQzero
  intro t ht
  apply vu_restore
  filter_upwards [he t ht, hHz] with p hp hz
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc le_rfl ht.2
  have hz' : ∀ᵐ s ∂volume.restrict (Icc a t), H s p = 0 :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hz
  have hint : (∫ s in Icc a t, H s p) = 0 := by
    rw [integral_congr_ae (show (fun s => H s p) =ᵐ[volume.restrict (Icc a t)]
      (fun _ => (0 : ℝ)) from hz')]
    simp
  rw [hint, mul_zero] at hp
  exact sub_eq_zero.mp hp

/-- **Lemma 2.6 (Finite-horizon uniqueness of signed integral solutions in $L^\infty_{t,x} V$).**
Requires explicit $V$-integrability of $F_i(t, x) - \mu$ so Bochner integration cannot collapse
infinite $V$-norms to $0$. -/
theorem lem_V_unique {Ubar : EulerState} (hU : Ubar.IsPhysical) :
    let μ := localMaxwellian Ubar
    ∃ η0 > 0, ∀ {ε t0 t1 : ℝ}, 0 < ε → ε ≤ 1 → 0 ≤ t0 → t0 < t1 →
      ∀ {F1 F2 : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F1 p.1 p.2.1 p.2.2) →
        Measurable (fun p : ℝ × ℝ × Vel => F2 p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε t0 t1 F1 →
        IsSignedIntegralSolOn ε t0 t1 F2 →
        (∀ᵐ p : ℝ × Vel, F1 t0 p.1 p.2 = F2 t0 p.1 p.2) →
        (∀ t ∈ Set.Icc t0 t1, ∀ᵐ x : ℝ,
          Integrable (fun v : Vel => collFreq μ v * (F1 t x v - μ v) ^ 2 / μ v) ∧
          normV μ (fun v => F1 t x v - μ v) ≤ η0) →
        (∀ t ∈ Set.Icc t0 t1, ∀ᵐ x : ℝ,
          Integrable (fun v : Vel => collFreq μ v * (F2 t x v - μ v) ^ 2 / μ v) ∧
          normV μ (fun v => F2 t x v - μ v) ≤ η0) →
        ∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, F1 t p.1 p.2 = F2 t p.1 p.2 := by
  dsimp only
  refine ⟨1, zero_lt_one, ?_⟩
  intro ε t0 t1 hε _ ht0 ht01 F1 F2 hF1m hF2m hF1 hF2 h0 h1 h2
  obtain ⟨D, hD, M, hM, hb⟩ := vu_uniform_moment hU
  apply vu_unique_from_moments hε ht0 ht01 hD hM hF1m hF2m hF1 hF2 h0
  · intro t ht
    filter_upwards [h1 t ht] with x hx
    have hm : Measurable (F1 t x) :=
      hF1m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hb _ hm hx.1 hx.2 D hD.le le_rfl
  · intro t ht
    filter_upwards [h2 t ht] with x hx
    have hm : Measurable (F2 t x) :=
      hF2m.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hb _ hm hx.1 hx.2 D hD.le le_rfl

end HardSphereEuler
