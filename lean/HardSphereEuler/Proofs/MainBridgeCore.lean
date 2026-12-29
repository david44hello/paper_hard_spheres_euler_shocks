-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.GaussLowerAndGluing
public import HardSphereEuler.Proofs.KernelAndBoost
public import HardSphereEuler.Proofs.MaxwellianEntropy
public import HardSphereEuler.Proofs.MicroBridgeAndMoments
public import HardSphereEuler.Proofs.V2BridgeHelpers
import Mathlib

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

universe u

structure MicroTrace (U : EulerState) (q L ℓ J d : ℝ)
    (G : ℝ → Vel → ℝ) : Prop where
  meas : Measurable (Function.uncurry G)
  per : IsPeriodic1D L G
  nn : ∀ x v, 0 ≤ G x v
  bound : ∀ x v, weightQ q U.bulkVel v * |G x v - localMaxwellian U v| ≤ d
  diff : ∀ x v, DifferentiableAt ℝ (fun y => G y v) x
  grad : ∀ x v, weightQ q U.bulkVel v * |deriv (fun y => G y v) x| ≤ J * ℓ⁻¹

structure MicroFlow (U : EulerState) (q B L ε T : ℝ)
    (G : ℝ → Vel → ℝ) (F : ℝ → ℝ → Vel → ℝ) : Prop where
  meas : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)
  per : IsSpatiallyPeriodic L F
  mild : IsMildSolOn ε 0 T F
  init : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = G p.1 p.2
  bound : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
    weightQ q U.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian U p.2| ≤ B
  mass : ∀ t ∈ Set.Icc 0 T,
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, G x v)
  energy : ∀ t ∈ Set.Icc 0 T,
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F t x v) =
    (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * G x v)

def MicroChaos {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (n : ℝ → Vel → Vel → ℝ) (S θ : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 S, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
    Integrable (fun z : Fin s → Vel × Vel =>
      if ∀ i, (z i).1 ∈ unitCube3 then
        |D.corrFn s t z -
          (if z ∈ hardSphereDomain s D.εHS then ∏ i : Fin s, n t (z i).1 (z i).2 else 0)|
      else 0) ∧
    (∫ z : Fin s → Vel × Vel,
      (if ∀ i, (z i).1 ∈ unitCube3 then
        |D.corrFn s t z -
          (if z ∈ hardSphereDomain s D.εHS then ∏ i : Fin s, n t (z i).1 (z i).2 else 0)|
       else 0)) ≤ D.εHS ^ θ

def MicroWeighted {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (n : ℝ → Vel → Vel → ℝ) (S θ C : ℝ) : Prop :=
  ∀ t ∈ Set.Icc 0 S,
    Integrable (fun p : Vel × Vel =>
      (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 t (fun _ => p) - n t p.1 p.2|)
      ((volume.restrict unitCube3).prod volume) ∧
    Integrable (fun p : Vel × Vel =>
      (1 + ‖p.2‖ ^ 4) * D.corrFn 1 t (fun _ => p))
      ((volume.restrict unitCube3).prod volume) ∧
    Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
      (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) *
        |D.corrFn 2 t (fun k => if k = 0 then p.1 else p.2) -
          n t p.1.1 p.1.2 * n t p.2.1 p.2.2|)
      (((volume.restrict unitCube3).prod volume).prod
        ((volume.restrict unitCube3).prod volume)) ∧
    (∫ x in unitCube3, ∫ v : Vel,
      (1 + ‖v‖ ^ 2) * |D.corrFn 1 t (fun _ => (x, v)) - n t x v|) ≤
      C * |Real.log D.εHS| * D.εHS ^ θ ∧
    D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel,
      (1 + ‖v‖ ^ 4) * D.corrFn 1 t (fun _ => (x, v))) ≤
      C * |Real.log D.εHS| ^ 2 * D.εHS ^ θ ∧
    (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
      (1 + ‖v1‖ ^ 2) * (1 + ‖v2‖ ^ 2) *
        |D.corrFn 2 t (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
          n t x1 v1 * n t x2 v2|) ≤
      C * |Real.log D.εHS| ^ 2 * D.εHS ^ θ

def MicroFirstTwo {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (n : ℝ → Vel → Vel → ℝ) (S θ : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 S,
    Measurable (fun p : Vel × Vel => D.corrFn 1 t (fun _ => p)) ∧
    Integrable (fun p : Vel × Vel => |D.corrFn 1 t (fun _ => p) - n t p.1 p.2|)
      ((volume.restrict unitCube3).prod volume) ∧
    (∫ x in unitCube3, ∫ v : Vel,
      |D.corrFn 1 t (fun _ => (x, v)) - n t x v|) ≤ 2 * D.εHS ^ θ) ∧
  (∀ t ∈ Set.Icc 0 S,
    Measurable (fun p : (Vel × Vel) × (Vel × Vel) =>
      D.corrFn 2 t (fun k => if k = 0 then p.1 else p.2)) ∧
    Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
      |D.corrFn 2 t (fun k => if k = 0 then p.1 else p.2) -
        n t p.1.1 p.1.2 * n t p.2.1 p.2.2|)
      (((volume.restrict unitCube3).prod volume).prod
        ((volume.restrict unitCube3).prod volume)) ∧
    (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
      |D.corrFn 2 t (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
        n t x1 v1 * n t x2 v2|) ≤ 2 * D.εHS ^ θ)

structure MicroDensity (n0 : Vel → Vel → ℝ)
    (n : ℝ → Vel → Vel → ℝ) (S b N A α : ℝ) : Prop where
  meas : Measurable (fun p : ℝ × Vel × Vel => n p.1 p.2.1 p.2.2)
  meas0 : Measurable (Function.uncurry n0)
  per : ∀ t ∈ Set.Icc 0 S, IsPeriodic3D (n t)
  nn : ∀ t ∈ Set.Icc 0 S, ∀ x v, 0 ≤ n t x v
  init : ∀ x v, n 0 x v = n0 x v
  mild : ∀ t ∈ Set.Icc 0 S, ∀ᵐ p : Vel × Vel,
    n t p.1 p.2 = n0 (p.1 - t • p.2) p.2 +
      α * ∫ s in (0 : ℝ)..t, boltzmannQ_DHM (n s (p.1 - (t - s) • p.2)) p.2
  mass0 : (∫ x in unitCube3, ∫ v : Vel, n0 x v) = 1
  diff : ∀ x v, DifferentiableAt ℝ (fun y => n0 y v) x
  bound : ∀ t ∈ Set.Icc 0 S, ∀ x v, n t x v ≤ N * Real.exp (-(2 * b * ‖v‖ ^ 2))
  grad : ∀ x v, Real.exp (2 * b * ‖v‖ ^ 2) * ‖fderiv ℝ (fun y => n0 y v) x‖ ≤ A
  mass : ∀ t ∈ Set.Icc 0 S,
    (∫ x in unitCube3, ∫ v : Vel, n t x v) = (∫ x in unitCube3, ∫ v : Vel, n0 x v)
  energy : ∀ t ∈ Set.Icc 0 S,
    (∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * n t x v) =
    (∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * n0 x v)

def MicroEmpirical {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (n : ℝ → Vel → Vel → ℝ) (L T θ C : ℝ) : Prop :=
  ∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
    t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
    let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (L • x) * n (t / L) x v
    let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (L • x) * v 0 * n (t / L) x v
    let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
      ψ (L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * n (t / L) x v
    Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
    Measurable (fun samp => (D.empFields t ψ samp).m) ∧
    Measurable (fun samp => (D.empFields t ψ samp).E) ∧
    Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
    Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
    Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
    (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
    (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
    (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
      C * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ θ

lemma micro_weighted_mono {Ω : Type u} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n : ℝ → Vel → Vel → ℝ} {S θ C C' : ℝ}
    (he : 0 < D.εHS) (h : MicroWeighted D n S θ C) (hC : C ≤ C') :
    MicroWeighted D n S θ C' := by
  intro t ht
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h t ht
  have hp : 0 ≤ D.εHS ^ θ := Real.rpow_nonneg he.le _
  have hlog : 0 ≤ |Real.log D.εHS| := abs_nonneg _
  refine ⟨h1, h2, h3, h4.trans ?_, h5.trans ?_, h6.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hlog) hp
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hp
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _)) hp

lemma micro_time {t T L : ℝ} (hL : 0 < L) (ht : t ∈ Set.Icc 0 T) :
    t / L ∈ Set.Icc 0 (T / L) :=
  ⟨div_nonneg ht.1 hL.le, div_le_div_of_nonneg_right ht.2 hL.le⟩

lemma micro_alpha_lower {a M L ε : ℝ}
    (ha : 0 < a) (hM : a ≤ M) (hL : 1 ≤ L)
    (he : 0 < ε) (he1 : ε ≤ 1) :
    a ≤ M * L / ε := by
  apply (le_div_iff₀ he).2
  calc
    a * ε ≤ a * 1 := mul_le_mul_of_nonneg_left he1 ha.le
    _ ≤ M * L := mul_le_mul hM hL (by norm_num) (ha.le.trans hM)

lemma micro_window {L ε ℓ T M N P K c r : ℝ}
    (hL : 1 ≤ L) (he : 0 < ε) (he1 : ε ≤ 1)
    (hl : 0 < ℓ) (hl1 : ℓ ≤ 1)
    (hM : M ≤ P) (hP : 1 ≤ P) (hN : 1 ≤ N)
    (hK : P * N ≤ K) (hc : 0 < c) (hr : 0 ≤ r)
    (hw : L ^ 2 * max 1 (T / L) / (ε * ℓ) ≤ c / K * r) :
    max 1 (M * L / ε) * max 1 (N * L / ℓ) * max 1 (T / L) ≤ c * r := by
  have hLp : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hPp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hKp : 0 < K := lt_of_lt_of_le (mul_pos hPp hNp) hK
  have hα : max 1 (M * L / ε) ≤ P * L / ε := by
    apply max_le
    · exact micro_alpha_lower zero_lt_one hP hL he he1
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hM hLp.le) he.le
  have hA : 1 ≤ N * L / ℓ := micro_alpha_lower zero_lt_one hN hL hl hl1
  have hm : 0 ≤ max 1 (T / L) := le_trans zero_le_one (le_max_left _ _)
  rw [max_eq_right hA]
  calc
    max 1 (M * L / ε) * (N * L / ℓ) * max 1 (T / L) ≤
        P * L / ε * (N * L / ℓ) * max 1 (T / L) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hα (by positivity)) hm
    _ = P * N * (L ^ 2 * max 1 (T / L) / (ε * ℓ)) := by ring
    _ ≤ K * (L ^ 2 * max 1 (T / L) / (ε * ℓ)) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    _ ≤ K * (c / K * r) := mul_le_mul_of_nonneg_left hw hKp.le
    _ = c * r := by field_simp

lemma micro_small_diameter {e θ K : ℝ}
    (he : 0 < e) (he1 : e < 1 / 2) (hθ : θ ≤ 1)
    (hs : 20 * K ^ 2 * e ^ 2 ≤ 1) :
    20 * K ^ 2 * e ^ 3 ≤ e ^ θ := by
  have he' : e ≤ 1 := by linarith
  have hp : e ≤ e ^ θ := by
    simpa using Real.rpow_le_rpow_of_exponent_ge he he' hθ
  calc
    20 * K ^ 2 * e ^ 3 = (20 * K ^ 2 * e ^ 2) * e := by ring
    _ ≤ 1 * e := mul_le_mul_of_nonneg_right hs he.le
    _ ≤ e ^ θ := by simpa using hp

lemma micro_diameter_cutoff (K : ℝ) :
    ∃ r > 0, ∀ e : ℝ, 0 < e → e ≤ r →
      2 ≤ |Real.log e| ∧ 20 * K ^ 2 * e ^ 2 ≤ 1 := by
  let r := min (Real.exp (-2)) (1 / (20 * K ^ 2 + 1))
  have hr : 0 < r := by
    dsimp [r]
    positivity
  refine ⟨r, hr, ?_⟩
  intro e he her
  have ha : e ≤ Real.exp (-2) := her.trans (min_le_left _ _)
  have hb : e ≤ 1 / (20 * K ^ 2 + 1) := her.trans (min_le_right _ _)
  have hc : e * (20 * K ^ 2 + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 20 * K ^ 2 + 1)).1 hb
  have hd : 0 ≤ 20 * K ^ 2 * e := by positivity
  have he1 : e ≤ 1 := by nlinarith
  constructor
  · have hlog := Real.log_le_log he ha
    rw [Real.log_exp] at hlog
    exact le_trans (by linarith : (2 : ℝ) ≤ -Real.log e) (neg_le_abs _)
  · calc
      20 * K ^ 2 * e ^ 2 = (20 * K ^ 2 * e) * e := by ring
      _ ≤ (20 * K ^ 2 * e) * 1 := mul_le_mul_of_nonneg_left he1 hd
      _ ≤ 1 := by nlinarith

lemma micro_gaussian_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => Real.exp (-(b * ‖v‖ ^ 2))) := by
  simp only [← neg_mul]
  by_contra hn
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hb
  rw [integral_undef hn] at h
  have hp : 0 < (Real.pi / b) ^ ((Module.finrank ℝ Vel : ℝ) / 2) :=
    Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _
  exact hp.ne' h.symm

lemma micro_cube_map :
    Measure.map (fun x : Vel => x 0) (volume.restrict unitCube3) =
      volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hcoord : Measurable (fun x : Vel => x 0) := by fun_prop
  have hp : MeasurePreserving (fun x : Vel => WithLp.ofLp x)
      volume (volume : Measure (Fin 3 → ℝ)) := by
    apply PiLp.volume_preserving_ofLp
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hcoord hs, Measure.restrict_apply (hcoord hs),
    Measure.restrict_apply hs]
  let A : Fin 3 → Set ℝ := fun i =>
    if i = 0 then s ∩ Set.Ico 0 1 else Set.Ico 0 1
  have hA : ∀ i, MeasurableSet (A i) := by
    intro i
    dsimp [A]
    split
    · exact hs.inter measurableSet_Ico
    · exact measurableSet_Ico
  have hpi : MeasurableSet (Set.univ.pi A) := by
    have he : Set.univ.pi A =
        ⋂ i : Fin 3, (fun x : Fin 3 → ℝ => x i) ⁻¹' A i := by
      ext x
      simp [Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hA i)
  have he : (fun x : Vel => x 0) ⁻¹' s ∩ unitCube3 =
      (fun x : Vel => WithLp.ofLp x) ⁻¹' Set.univ.pi A := by
    ext x
    change (x 0 ∈ s ∧ ∀ i : Fin 3, 0 ≤ x i ∧ x i < 1) ↔
      ∀ i ∈ (Set.univ : Set (Fin 3)), x i ∈ A i
    constructor
    · rintro ⟨hx, hy⟩ i _
      by_cases hi : i = 0
      · subst i
        simpa only [A, if_true] using
          (show x 0 ∈ s ∩ Set.Ico 0 1 from ⟨hx, hy 0⟩)
      · simpa only [A, if_neg hi, Set.mem_Ico] using hy i
    · intro hx
      have h0 : x 0 ∈ s ∩ Set.Ico 0 1 := by
        simpa only [A, if_true] using hx 0 (Set.mem_univ _)
      refine ⟨h0.1, ?_⟩
      intro i
      by_cases hi : i = 0
      · subst i
        exact h0.2
      · simpa only [A, if_neg hi, Set.mem_Ico] using hx i (Set.mem_univ _)
  rw [he, ← Measure.map_apply hp.measurable hpi, hp.map_eq]
  change Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) (Set.univ.pi A) =
    volume (s ∩ Set.Ico 0 1)
  rw [Measure.pi_pi, Fin.prod_univ_succ, Fin.prod_univ_two]
  norm_num [A, Real.volume_Ico]

lemma micro_cube_projection (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x in unitCube3, f (x 0)) = ∫ x in Set.Ico (0 : ℝ) 1, f x := by
  have hcoord : Measurable (fun x : Vel => x 0) := by fun_prop
  rw [← micro_cube_map]
  exact (integral_map hcoord.aemeasurable hf.aestronglyMeasurable).symm

lemma micro_cube_const (c : ℝ) :
    (∫ _x in unitCube3, c) = c := by
  have h := micro_cube_projection (fun _ => c) measurable_const
  simpa [measureReal_def, Real.volume_Ico] using h

lemma micro_cube_finite : IsFiniteMeasure (volume.restrict unitCube3) := by
  have h := micro_cube_const 1
  rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def] at h
  have hfin : volume unitCube3 ≠ ⊤ := by
    intro he
    rw [he, ENNReal.toReal_top] at h
    norm_num at h
  exact ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin⟩

lemma micro_gaussian_pos {b : ℝ} (hb : 0 < b) :
    0 < ∫ v : Vel, Real.exp (-(b * ‖v‖ ^ 2)) := by
  have hi := micro_gaussian_integrable hb
  rw [integral_pos_iff_support_of_nonneg (fun v => (Real.exp_pos _).le) hi]
  have hs : Function.support (fun v : Vel => Real.exp (-(b * ‖v‖ ^ 2))) =
      Set.univ := by
    ext v
    simp [Function.mem_support, (Real.exp_pos _).ne']
  rw [hs]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

lemma micro_gaussian_profile {b N : ℝ} (hb : 0 < b) (hN : 0 < N) :
    ∃ K > 0, ∃ H > 0, ∃ g : Vel → ℝ,
      (∀ v, 0 ≤ g v) ∧
      Integrable g ∧
      (∫ _x in unitCube3, ∫ v : Vel, g v) = 1 ∧
      (∀ _x ∈ unitCube3, (∫ v : Vel, g v) ≤ 2) ∧
      (∀ v, N * Real.exp (-(2 * b * ‖v‖ ^ 2)) ≤ K * g v) ∧
      (∀ f : Vel → Vel → ℝ, Measurable (Function.uncurry f) →
        (∀ x v, 0 ≤ f x v) →
        (∀ x v, f x v ≤ N * Real.exp (-(2 * b * ‖v‖ ^ 2))) →
        Integrable (fun p : Vel × Vel => (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|)
          ((volume.restrict unitCube3).prod volume) ∧
        (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 2) * |f x v|) ≤ H) := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  let w : Vel → ℝ := fun v => Real.exp (-(b * ‖v‖ ^ 2))
  let Z := ∫ v : Vel, w v
  have hZ : 0 < Z := micro_gaussian_pos hb
  have hw : Integrable w := micro_gaussian_integrable hb
  have hwp : ∀ v, 0 < w v := fun v => Real.exp_pos _
  let g : Vel → ℝ := fun v => Z⁻¹ * w v
  have hg : ∀ v, 0 ≤ g v := fun v =>
    mul_nonneg (inv_nonneg.mpr hZ.le) (hwp v).le
  have hgi : (∫ v : Vel, g v) = 1 := by
    dsimp [g]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hZ.ne'
  let C := N * (1 + b⁻¹)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨N * Z, mul_pos hN hZ, C * Z, mul_pos hC hZ, g, hg,
    hw.const_mul Z⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [hgi, micro_cube_const]
  · intro x hx
    rw [hgi]
    norm_num
  · intro v
    calc
      N * Real.exp (-(2 * b * ‖v‖ ^ 2)) ≤ N * w v := by
        apply mul_le_mul_of_nonneg_left _ hN.le
        apply Real.exp_le_exp.mpr
        nlinarith [mul_nonneg hb.le (sq_nonneg ‖v‖)]
      _ = N * Z * g v := by
        dsimp [g]
        field_simp
  · intro f hfm hfn hfb
    let m := (volume.restrict unitCube3).prod (volume : Measure Vel)
    have hmaj : ∀ x v, (1 + ‖v‖ ^ 2) * |f x v| ≤ C * w v := by
      intro x v
      have hx : 0 ≤ b * ‖v‖ ^ 2 := mul_nonneg hb.le (sq_nonneg _)
      have hex : 1 ≤ Real.exp (b * ‖v‖ ^ 2) :=
        Real.one_le_exp_iff.mpr hx
      have hsq : ‖v‖ ^ 2 ≤ b⁻¹ * Real.exp (b * ‖v‖ ^ 2) := by
        rw [inv_mul_eq_div]
        apply (le_div_iff₀ hb).mpr
        linarith [Real.add_one_le_exp (b * ‖v‖ ^ 2)]
      have hpoly : 1 + ‖v‖ ^ 2 ≤
          (1 + b⁻¹) * Real.exp (b * ‖v‖ ^ 2) := by
        rw [add_mul, one_mul]
        exact add_le_add hex hsq
      rw [abs_of_nonneg (hfn x v)]
      calc
        (1 + ‖v‖ ^ 2) * f x v ≤
            ((1 + b⁻¹) * Real.exp (b * ‖v‖ ^ 2)) *
              (N * Real.exp (-(2 * b * ‖v‖ ^ 2))) :=
          mul_le_mul hpoly (hfb x v) (hfn x v) (by positivity)
        _ = C * w v := by
          dsimp [C, w]
          rw [show -(2 * b * ‖v‖ ^ 2) =
            -(b * ‖v‖ ^ 2) + -(b * ‖v‖ ^ 2) by ring,
            Real.exp_add, Real.exp_neg]
          have hp := (Real.exp_pos (b * ‖v‖ ^ 2)).ne'
          field_simp
    have hdom : Integrable (fun p : Vel × Vel => C * w p.2) m := by
      have hc := integrable_const (μ := volume.restrict unitCube3) C
      exact hc.mul_prod hw
    have hmeas : Measurable (fun p : Vel × Vel =>
        (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|) := by
      exact (measurable_const.add (measurable_snd.norm.pow_const 2)).mul hfm.abs
    have hint : Integrable (fun p : Vel × Vel =>
        (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|) m := by
      apply hdom.mono' hmeas.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
        0 ≤ (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|)]
      exact hmaj p.1 p.2
    refine ⟨hint, ?_⟩
    have hle := integral_mono hint hdom (fun p => hmaj p.1 p.2)
    dsimp [m] at hle
    rw [integral_prod _ hint, integral_prod _ hdom] at hle
    simpa only [integral_const_mul, micro_cube_const, Z] using hle

lemma micro_cube_measurable : MeasurableSet unitCube3 := by
  have he : unitCube3 =
      ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Set.Ico (0 : ℝ) 1 := by
    ext x
    simp [unitCube3, Set.mem_Ico]
  rw [he]
  exact MeasurableSet.iInter fun i =>
    (show Measurable (fun x : Vel => x i) by fun_prop) measurableSet_Ico

lemma micro_domain_measurable (s : ℕ) (e : ℝ) :
    MeasurableSet (hardSphereDomain s e) := by
  have he : hardSphereDomain s e =
      ⋂ i : Fin s, ⋂ j : Fin s, ⋂ (_ : i ≠ j),
        ⋂ k : Fin 3 → ℤ, {z : Fin s → Vel × Vel |
          e ≤ ‖(z i).1 - (z j).1 -
            WithLp.toLp 2 (fun a : Fin 3 => (k a : ℝ))‖} := by
    ext z
    simp only [hardSphereDomain, torusDist, Set.mem_setOf_eq, Set.mem_iInter]
    constructor
    · intro h i j hij k
      exact (h i j hij).trans (ciInf_le
        (show BddBelow (Set.range (fun k : Fin 3 → ℤ =>
          ‖(z i).1 - (z j).1 - WithLp.toLp 2
            (fun a : Fin 3 => (k a : ℝ))‖)) from
          ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩) k)
    · intro h i j hij
      exact le_ciInf (h i j hij)
  rw [he]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun k => ?_
  exact measurableSet_le measurable_const
    (show Measurable (fun z : Fin s → Vel × Vel =>
      ‖(z i).1 - (z j).1 - WithLp.toLp 2 (fun a : Fin 3 => (k a : ℝ))‖)
      by fun_prop)

noncomputable def microPhaseMeasure : Measure (Vel × Vel) :=
  (volume.restrict unitCube3).prod volume

def microPhaseSet : Set (Vel × Vel) :=
  unitCube3 ×ˢ Set.univ

lemma micro_phase_measurable : MeasurableSet microPhaseSet :=
  micro_cube_measurable.prod MeasurableSet.univ

lemma micro_phase_restrict :
    microPhaseMeasure = volume.restrict microPhaseSet := by
  change (volume.restrict unitCube3).prod (volume : Measure Vel) =
    ((volume : Measure Vel).prod (volume : Measure Vel)).restrict
      (unitCube3 ×ˢ Set.univ)
  have h := Measure.prod_restrict (μ := (volume : Measure Vel))
    (ν := (volume : Measure Vel)) unitCube3 (Set.univ : Set Vel)
  first
  | simpa only [Measure.restrict_univ] using h
  | simpa only [Measure.restrict_univ] using h.symm

lemma micro_phase_pair_restrict :
    microPhaseMeasure.prod microPhaseMeasure =
      volume.restrict (microPhaseSet ×ˢ microPhaseSet) := by
  rw [micro_phase_restrict]
  change (volume.restrict microPhaseSet).prod (volume.restrict microPhaseSet) =
    ((volume : Measure (Vel × Vel)).prod (volume : Measure (Vel × Vel))).restrict
      (microPhaseSet ×ˢ microPhaseSet)
  first
  | exact Measure.prod_restrict _ _
  | exact (Measure.prod_restrict _ _).symm

lemma micro_transport_integral {X Y : Type}
    [MeasureSpace X] [MeasureSpace Y] {e : X ≃ᵐ Y}
    (hp : MeasurePreserving e volume volume)
    {s : Set Y} (hs : MeasurableSet s) (f : Y → ℝ)
    (p : X → Prop) [DecidablePred p] (hmem : ∀ z, p z ↔ e z ∈ s) :
    (Integrable (fun z => if p z then f (e z) else 0) ↔
      Integrable f (volume.restrict s)) ∧
    (∫ z, if p z then f (e z) else 0) =
      ∫ y in s, f y := by
  have he : (fun z => if p z then f (e z) else 0) =
      (s.indicator f) ∘ e := by
    funext z
    by_cases hz : p z
    · rw [if_pos hz, Function.comp_apply,
        Set.indicator_of_mem ((hmem z).mp hz)]
    · rw [if_neg hz, Function.comp_apply,
        Set.indicator_of_notMem (mt (hmem z).mpr hz)]
  rw [he]
  change (Integrable ((s.indicator f) ∘ e) ↔ IntegrableOn f s volume) ∧
    (∫ z, s.indicator f (e z)) = ∫ y in s, f y
  constructor
  · rw [← integrable_indicator_iff hs, ← hp.map_eq,
      e.measurableEmbedding.integrable_map_iff]
  · rw [← integral_indicator hs]
    have h := e.measurableEmbedding.integral_map
      (μ := (volume : Measure X)) (s.indicator f)
    rw [hp.map_eq] at h
    exact h.symm

lemma micro_one_map :
    Measurable (fun p : Vel × Vel => fun _ : Fin 1 => p) := by
  apply measurable_pi_lambda
  intro i
  exact measurable_id

lemma micro_pair_integral (f : (Vel × Vel) × (Vel × Vel) → ℝ)
    (hi : Integrable f (microPhaseMeasure.prod microPhaseMeasure)) :
    (∫ p, f p ∂microPhaseMeasure.prod microPhaseMeasure) =
      ∫ x in unitCube3, ∫ v : Vel, ∫ y in unitCube3, ∫ w : Vel,
        f ((x, v), (y, w)) := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  unfold microPhaseMeasure at *
  have houter : Integrable
      (fun p : Vel × Vel => ∫ q, f (p, q) ∂(volume.restrict unitCube3).prod volume)
      ((volume.restrict unitCube3).prod volume) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  rw [integral_prod _ hi]
  calc
    (∫ p, (∫ q, f (p, q) ∂(volume.restrict unitCube3).prod volume)
        ∂(volume.restrict unitCube3).prod volume) =
        ∫ p, (∫ y in unitCube3, ∫ w : Vel, f (p, (y, w)))
          ∂(volume.restrict unitCube3).prod volume := by
      apply integral_congr_ae
      filter_upwards [hi.prod_right_ae] with p hp
      exact integral_prod _ hp
    _ = _ := by
      have he : (fun p => ∫ q, f (p, q) ∂(volume.restrict unitCube3).prod volume)
          =ᵐ[((volume.restrict unitCube3).prod (volume : Measure Vel))]
          (fun p => ∫ y in unitCube3, ∫ w : Vel, f (p, (y, w))) := by
        filter_upwards [hi.prod_right_ae] with p hp
        exact integral_prod _ hp
      exact integral_prod _ (houter.congr he)

lemma micro_remove_indicator {Ω : Type u} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {n : ℝ → Vel → Vel → ℝ}
    {S K : ℝ} {g : Vel → ℝ}
    (dhm : DHM2025Input D n0 S)
    (hK : 0 < K) (hg : ∀ v, 0 ≤ g v) (hgi : Integrable g)
    (hnm : ∀ t ∈ Set.Icc 0 S, Measurable (Function.uncurry (n t)))
    (hnn : ∀ t ∈ Set.Icc 0 S, ∀ x v, 0 ≤ n t x v)
    (hng : ∀ t ∈ Set.Icc 0 S, ∀ x v, n t x v ≤ K * g v)
    (hint : ∀ t ∈ Set.Icc 0 S,
      Integrable (fun p : Vel × Vel => (1 + ‖p.2‖ ^ 2) * |n t p.1 p.2|)
        ((volume.restrict unitCube3).prod volume))
    (hchaos : MicroChaos D n S dhm.θ)
    (hlog : 2 ≤ |Real.log D.εHS|)
    (hexcl : (∫ z : Fin 2 → Vel × Vel,
      (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain 2 D.εHS
       then ∏ i : Fin 2, g (z i).2 else 0)) ≤ 20 * D.εHS ^ 3)
    (hsmall : 20 * K ^ 2 * D.εHS ^ 3 ≤ D.εHS ^ dhm.θ) :
    MicroFirstTwo D n S dhm.θ := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  let X := Vel × Vel
  let mk := fun (p : (Vel × Vel) × (Vel × Vel)) (k : Fin 2) =>
    if k = 0 then p.1 else p.2
  have hmk : Measurable mk := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k = 0
    · simp only [mk, if_pos hk]
      exact measurable_fst
    · simp only [mk, if_neg hk]
      exact measurable_snd
  have hmkz : ∀ z : Fin 2 → Vel × Vel, mk (z 0, z 1) = z := by
    intro z
    funext i
    fin_cases i <;> simp [mk]
  have hdom : MeasurableSet {p | mk p ∈ hardSphereDomain 2 D.εHS} :=
    hmk (micro_domain_measurable _ _)
  have hpairset : MeasurableSet (microPhaseSet ×ˢ microPhaseSet) :=
    micro_phase_measurable.prod micro_phase_measurable
  let ex := fun p : (Vel × Vel) × (Vel × Vel) =>
    if mk p ∈ hardSphereDomain 2 D.εHS then 0 else g p.1.2 * g p.2.2
  have hgi' : Integrable (fun p : Vel × Vel => g p.2) microPhaseMeasure := by
    have h := (integrable_const (μ := volume.restrict unitCube3) (1 : ℝ)).mul_prod hgi
    simpa only [one_mul, microPhaseMeasure] using h
  have hei : Integrable ex (microPhaseMeasure.prod microPhaseMeasure) := by
    have h := (hgi'.mul_prod hgi').indicator hdom.compl
    apply h.congr
    filter_upwards with p
    by_cases hd : mk p ∈ hardSphereDomain 2 D.εHS
    · have hp : p ∉ {p | mk p ∈ hardSphereDomain 2 D.εHS}ᶜ := by
        simpa using hd
      rw [Set.indicator_of_notMem hp]
      exact (if_pos hd).symm
    · have hp : p ∈ {p | mk p ∈ hardSphereDomain 2 D.εHS}ᶜ := hd
      rw [Set.indicator_of_mem hp]
      exact (if_neg hd).symm
  have htrans : ∀ f : (Vel × Vel) × (Vel × Vel) → ℝ,
      (Integrable (fun z : Fin 2 → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then f (z 0, z 1) else 0) ↔
        Integrable f (microPhaseMeasure.prod microPhaseMeasure)) ∧
      (∫ z : Fin 2 → Vel × Vel,
        if ∀ i, (z i).1 ∈ unitCube3 then f (z 0, z 1) else 0) =
        ∫ p, f p ∂microPhaseMeasure.prod microPhaseMeasure := by
    intro f
    rw [micro_phase_pair_restrict]
    refine micro_transport_integral (volume_preserving_finTwoArrow (Vel × Vel))
      hpairset f (fun z => ∀ i, (z i).1 ∈ unitCube3) ?_
    intro z
    change (∀ i, (z i).1 ∈ unitCube3) ↔
      (z 0, z 1) ∈ microPhaseSet ×ˢ microPhaseSet
    simp only [microPhaseSet, Set.mem_prod, Set.mem_univ, and_true,
      Fin.forall_fin_two]
  have heint : (∫ p, ex p ∂microPhaseMeasure.prod microPhaseMeasure) ≤
      20 * D.εHS ^ 3 := by
    rw [← (htrans ex).2]
    have he : (fun z : Fin 2 → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then ex (z 0, z 1) else 0) =
        (fun z : Fin 2 → Vel × Vel =>
          if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain 2 D.εHS
          then ∏ i : Fin 2, g (z i).2 else 0) := by
      funext z
      by_cases hz : ∀ i, (z i).1 ∈ unitCube3
      · by_cases hd : z ∈ hardSphereDomain 2 D.εHS <;>
          simp [hz, hd, ex, hmkz, Fin.prod_univ_two]
      · simp [hz]
    rw [he]
    exact hexcl
  constructor
  · intro t ht
    let f := fun p : Vel × Vel => |D.corrFn 1 t (fun _ => p) - n t p.1 p.2|
    have hm : Measurable (fun p : Vel × Vel => D.corrFn 1 t (fun _ => p)) :=
      (dhm.corrFn_measurable 1 t ht).comp micro_one_map
    have hc := hchaos t ht 1 le_rfl (by norm_num; linarith)
    have hd : ∀ z : Fin 1 → Vel × Vel, z ∈ hardSphereDomain 1 D.εHS := by
      intro z i j hij
      exact (hij (Subsingleton.elim _ _)).elim
    have hz : ∀ z : Fin 1 → Vel × Vel, (fun _ : Fin 1 => z 0) = z := by
      intro z
      funext i
      exact congrArg z (Subsingleton.elim 0 i)
    have hf : Integrable (fun z : Fin 1 → Vel × Vel =>
        if (z 0).1 ∈ unitCube3 then f (z 0) else 0) ∧
        (∫ z : Fin 1 → Vel × Vel,
          if (z 0).1 ∈ unitCube3 then f (z 0) else 0) ≤ D.εHS ^ dhm.θ := by
      simpa only [f, hz, if_pos (hd _), Fin.prod_univ_one, Fin.forall_fin_one]
        using hc
    have htr : (Integrable (fun z : Fin 1 → Vel × Vel =>
        if (z 0).1 ∈ unitCube3 then f (z 0) else 0) ↔
        Integrable f microPhaseMeasure) ∧
      (∫ z : Fin 1 → Vel × Vel,
        if (z 0).1 ∈ unitCube3 then f (z 0) else 0) =
        ∫ p, f p ∂microPhaseMeasure := by
      rw [micro_phase_restrict]
      refine micro_transport_integral
        (volume_preserving_funUnique (Fin 1) (Vel × Vel))
        micro_phase_measurable f (fun z => (z 0).1 ∈ unitCube3) ?_
      intro z
      change (z 0).1 ∈ unitCube3 ↔ z 0 ∈ microPhaseSet
      simp only [microPhaseSet, Set.mem_prod, Set.mem_univ, and_true]
    have hi := htr.1.mp hf.1
    refine ⟨hm, hi, ?_⟩
    have hle := hf.2
    rw [htr.2] at hle
    have hnn : 0 ≤ D.εHS ^ dhm.θ := by
      have hnonneg : 0 ≤ ∫ p, f p ∂microPhaseMeasure :=
        integral_nonneg fun _ => abs_nonneg _
      exact hnonneg.trans hle
    unfold microPhaseMeasure at hi hle
    rw [integral_prod _ hi] at hle
    exact hle.trans (by linarith)
  · intro t ht
    let f := fun p : (Vel × Vel) × (Vel × Vel) =>
      |D.corrFn 2 t (mk p) - n t p.1.1 p.1.2 * n t p.2.1 p.2.2|
    let fD := fun p : (Vel × Vel) × (Vel × Vel) =>
      |D.corrFn 2 t (mk p) -
        (if mk p ∈ hardSphereDomain 2 D.εHS
         then n t p.1.1 p.1.2 * n t p.2.1 p.2.2 else 0)|
    have hm := (dhm.corrFn_measurable 2 t ht).comp hmk
    have hfm : Measurable f :=
      (hm.sub (((hnm t ht).comp measurable_fst).mul
        ((hnm t ht).comp measurable_snd))).abs
    have hc := hchaos t ht 2 (by decide) (by norm_num; exact hlog)
    have hfD : Integrable (fun z : Fin 2 → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then fD (z 0, z 1) else 0) ∧
        (∫ z : Fin 2 → Vel × Vel,
          if ∀ i, (z i).1 ∈ unitCube3 then fD (z 0, z 1) else 0) ≤
          D.εHS ^ dhm.θ := by
      simpa only [fD, hmkz, Fin.prod_univ_two] using hc
    have hiD := (htrans fD).1.mp hfD.1
    have hleD := hfD.2
    rw [(htrans fD).2] at hleD
    have hpoint : ∀ p, f p ≤ fD p + K ^ 2 * ex p := by
      intro p
      by_cases hd : mk p ∈ hardSphereDomain 2 D.εHS
      · simp [f, fD, ex, hd]
      · have h1 := hng t ht p.1.1 p.1.2
        have h2 := hng t ht p.2.1 p.2.2
        have hprod := mul_le_mul h1 h2 (hnn t ht _ _)
          (mul_nonneg hK.le (hg _))
        have hp : n t p.1.1 p.1.2 * n t p.2.1 p.2.2 ≤
            K ^ 2 * (g p.1.2 * g p.2.2) := by
          exact hprod.trans_eq (by ring)
        have hnprod := mul_nonneg (hnn t ht p.1.1 p.1.2) (hnn t ht p.2.1 p.2.2)
        simp only [f, fD, ex, if_neg hd, sub_zero]
        have htri := abs_sub (D.corrFn 2 t (mk p))
          (n t p.1.1 p.1.2 * n t p.2.1 p.2.2)
        rw [abs_of_nonneg hnprod] at htri
        exact htri.trans (add_le_add_right hp _)
    have hdomi := hiD.add (hei.const_mul (K ^ 2))
    have hi : Integrable f (microPhaseMeasure.prod microPhaseMeasure) := by
      apply hdomi.mono' hfm.aestronglyMeasurable
      filter_upwards with p
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f p from abs_nonneg _)]
      exact hpoint p
    refine ⟨hm, hi, ?_⟩
    have hle := integral_mono hi hdomi hpoint
    change (∫ p, f p ∂microPhaseMeasure.prod microPhaseMeasure) ≤
      ∫ p, fD p + K ^ 2 * ex p ∂microPhaseMeasure.prod microPhaseMeasure at hle
    rw [integral_add hiD (hei.const_mul (K ^ 2)), integral_const_mul,
      micro_pair_integral f hi] at hle
    have he' := mul_le_mul_of_nonneg_left heint (sq_nonneg K)
    have he'' : K ^ 2 * (∫ p, ex p ∂microPhaseMeasure.prod microPhaseMeasure) ≤
        D.εHS ^ dhm.θ :=
      he'.trans ((show K ^ 2 * (20 * D.εHS ^ 3) =
        20 * K ^ 2 * D.εHS ^ 3 by ring).le.trans hsmall)
    exact hle.trans (by linarith)

noncomputable def microDilate {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (c : ℝ) : HardSphereData Ω :=
  { D with
    α := D.α / c
    corrFn := fun s t z => c ^ s * D.corrFn s t z }

lemma micro_dilate_Nbar {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (c : ℝ) :
    (microDilate D c).Nbar = D.Nbar / c := by
  unfold HardSphereData.Nbar microDilate
  dsimp
  ring

lemma micro_lintegral_const {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (c : ℝ) (f : X → ℝ≥0∞) :
    (∫⁻ x, ENNReal.ofReal c * f x ∂μ) =
      ENNReal.ofReal c * ∫⁻ x, f x ∂μ := by
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

lemma micro_gc_dilate {c N : ℝ} (hc : 0 < c) (hN : 0 ≤ N)
    (n0 : Vel → Vel → ℝ) (e : ℝ) (s : ℕ) (z : Fin s → Vel × Vel) :
    gcConfigWeight (fun x v => c * n0 x v) e (N / c) s z =
      gcConfigWeight n0 e N s z := by
  unfold gcConfigWeight
  apply tsum_congr
  intro j
  let f := fun w : Fin j → Vel × Vel =>
    if (∀ i : Fin j, (w i).1 ∈ unitCube3) ∧
        Fin.append z w ∈ hardSphereDomain (s + j) e
    then ∏ i : Fin j, ENNReal.ofReal (n0 (w i).1 (w i).2)
    else 0
  have he : (fun w : Fin j → Vel × Vel =>
      if (∀ i : Fin j, (w i).1 ∈ unitCube3) ∧
          Fin.append z w ∈ hardSphereDomain (s + j) e
      then ∏ i : Fin j, ENNReal.ofReal (c * n0 (w i).1 (w i).2)
      else 0) = fun w => ENNReal.ofReal (c ^ j) * f w := by
    funext w
    dsimp [f]
    split
    · simp only [ENNReal.ofReal_mul hc.le, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow hc.le]
    · rw [mul_zero]
  rw [he, micro_lintegral_const, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N / c) ^ j / (Nat.factorial j : ℝ))]
  have hcancel : (N / c) ^ j / (Nat.factorial j : ℝ) * c ^ j =
      N ^ j / (Nat.factorial j : ℝ) := by
    rw [div_pow]
    field_simp
  rw [hcancel]

lemma micro_dilated_input {Ω : Type u} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {S c : ℝ}
    (dhm : DHM2025Input D n0 S) (hc : 0 < c) (hc1 : c < 1)
    (hN : 0 ≤ D.Nbar)
    (hmass : (∫ x in unitCube3, ∫ v : Vel, n0 x v) = 1) :
    ∃ dhm' : DHM2025Input (microDilate D c) (fun x v => c * n0 x v) S,
      dhm'.θ = dhm.θ := by
  let D' := microDilate D c
  have hgc : ∀ s (z : Fin s → Vel × Vel),
      gcConfigWeight (fun x v => c * n0 x v) D'.εHS D'.Nbar s z =
        gcConfigWeight n0 D.εHS D.Nbar s z := by
    intro s z
    rw [show D'.Nbar = D.Nbar / c from micro_dilate_Nbar D c]
    exact micro_gc_dilate hc hN n0 D.εHS s z
  have hi : D'.Nbar⁻¹ = c * D.Nbar⁻¹ := by
    rw [show D'.Nbar = D.Nbar / c from micro_dilate_Nbar D c,
      inv_div, div_eq_mul_inv]
  have hcorr : ∀ s t z, D'.corrFn s t z = c ^ s * D.corrFn s t z :=
    fun _ _ _ => rfl
  have hm : (∫ x in unitCube3, ∫ v : Vel, c * n0 x v) = c := by
    simp_rw [integral_const_mul]
    rw [hmass, mul_one]
  have hmul : ∀ (r : ℝ) (a b : ℝ≥0∞),
      a * (ENNReal.ofReal r * b) = ENNReal.ofReal r * (a * b) :=
    fun r a b => mul_left_comm _ _ _
  refine ⟨{
    isProb := dhm.isProb
    θ := dhm.θ
    hθ_pos := dhm.hθ_pos
    hθ_le := dhm.hθ_le
    cDHM := dhm.cDHM
    hcDHM := dhm.hcDHM
    gc_Z_pos := ?_
    gc_Z_ne_top := ?_
    gc_init_series := ?_
    emp_expect_1 := ?_
    emp_expect_2 := ?_
    prop1_2_conservation := dhm.prop1_2_conservation
    corrFn_nonneg := ?_
    corrFn_measurable := ?_
    Npart_measurable := dhm.Npart_measurable
    posTilde_measurable := dhm.posTilde_measurable
    velTilde_measurable := dhm.velTilde_measurable
    thm1_boltzmann_grad := ?_
  }, rfl⟩
  · rw [hgc]
    exact dhm.gc_Z_pos
  · rw [hgc]
    exact dhm.gc_Z_ne_top
  · intro s z
    rw [hgc, hgc, hcorr, ENNReal.ofReal_mul (pow_nonneg hc.le _),
      dhm.gc_init_series]
    simp only [ENNReal.ofReal_mul hc.le, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hc.le, mul_assoc]
  · intro t φ ht hφ
    have h1 : ENNReal.ofReal D'.Nbar⁻¹ =
        ENNReal.ofReal c * ENNReal.ofReal D.Nbar⁻¹ := by
      rw [hi, ENNReal.ofReal_mul hc.le]
    change (∫⁻ samp, (ENNReal.ofReal D'.Nbar⁻¹ *
        ∑ j ∈ Finset.range (D.Npart samp),
          φ (D.posTilde t samp j, D.velTilde t samp j)) ∂D.P) =
      ∫⁻ x in unitCube3, ∫⁻ v : Vel,
        φ (x, v) * ENNReal.ofReal (D'.corrFn 1 t (fun _ => (x, v)))
    simp only [h1, hcorr, pow_one, ENNReal.ofReal_mul hc.le,
      mul_assoc (ENNReal.ofReal c), hmul c, micro_lintegral_const c]
    rw [dhm.emp_expect_1 t φ ht hφ]
  · intro t φ ht hφ
    have h2 : ENNReal.ofReal (D'.Nbar⁻¹ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (D.Nbar⁻¹ ^ 2) := by
      rw [hi, mul_pow, ENNReal.ofReal_mul (sq_nonneg c)]
    change (∫⁻ samp, (ENNReal.ofReal (D'.Nbar⁻¹ ^ 2) *
        ∑ i ∈ Finset.range (D.Npart samp),
          ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
            φ (D.posTilde t samp i, D.velTilde t samp i) *
            φ (D.posTilde t samp j, D.velTilde t samp j)) ∂D.P) =
      ∫⁻ x1 in unitCube3, ∫⁻ v1 : Vel, ∫⁻ x2 in unitCube3, ∫⁻ v2 : Vel,
        φ (x1, v1) * φ (x2, v2) *
          ENNReal.ofReal (D'.corrFn 2 t
            (fun k => if k = 0 then (x1, v1) else (x2, v2)))
    simp only [h2, hcorr, ENNReal.ofReal_mul (sq_nonneg c),
      mul_assoc (ENNReal.ofReal (c ^ 2)), hmul (c ^ 2),
      micro_lintegral_const (c ^ 2)]
    rw [dhm.emp_expect_2 t φ ht hφ]
  · intro s t ht z
    exact mul_nonneg (pow_nonneg hc.le _) (dhm.corrFn_nonneg s t ht z)
  · intro s t ht
    exact measurable_const.mul (dhm.corrFn_measurable s t ht)
  · intro n b A hb hA hnm hp hn hinit hsol hm'
    exact (hc1.ne (hm.symm.trans hm')).elim

lemma micro_phase_integrable {f : Vel → Vel → ℝ}
    (hm : Measurable (Function.uncurry f))
    (hi : Integrable (fun p : Vel × Vel => (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|)
      microPhaseMeasure) :
    Integrable (Function.uncurry f) microPhaseMeasure := by
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards with p
  change ‖f p.1 p.2‖ ≤ (1 + ‖p.2‖ ^ 2) * |f p.1 p.2|
  rw [Real.norm_eq_abs]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right
    (show 1 ≤ 1 + ‖p.2‖ ^ 2 by linarith [sq_nonneg ‖p.2‖])
    (abs_nonneg (f p.1 p.2))

lemma micro_unit_distance {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (hf : Measurable f) (hfn : ∀ x, 0 ≤ f x)
    (hfl : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ 1)
    (hgi : Integrable g μ) (hgn : ∀ x, 0 ≤ g x)
    (hgm : (∫ x, g x ∂μ) = 1) :
    Integrable (fun x => |f x - g x|) μ ∧
    (∫ x, |f x - g x| ∂μ) ≤ 2 := by
  have hfi : Integrable f μ := by
    refine ⟨hf.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hfn)]
    exact lt_of_le_of_lt hfl (by simp)
  have hf1 : (∫ x, f x ∂μ) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hfn)
      hf.aestronglyMeasurable]
    simpa using ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hfl
  have hi := (hfi.sub hgi).abs
  refine ⟨hi, ?_⟩
  calc
    (∫ x, |f x - g x| ∂μ) ≤ ∫ x, f x + g x ∂μ := by
      apply integral_mono hi (hfi.add hgi)
      intro x
      change |f x - g x| ≤ f x + g x
      exact abs_le.mpr ⟨by linarith [hfn x], by linarith [hgn x]⟩
    _ ≤ 2 := by
      rw [integral_add hfi hgi, hgm]
      linarith

lemma micro_pair_lintegral
    (f : (Vel × Vel) × (Vel × Vel) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f p ∂microPhaseMeasure.prod microPhaseMeasure) =
      ∫⁻ x in unitCube3, ∫⁻ v : Vel, ∫⁻ y in unitCube3, ∫⁻ w : Vel,
        f ((x, v), (y, w)) := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  unfold microPhaseMeasure
  rw [lintegral_prod _ hf.aemeasurable]
  have hm : Measurable (fun p : Vel × Vel =>
      ∫⁻ q, f (p, q) ∂(volume.restrict unitCube3).prod volume) :=
    hf.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro v
  exact lintegral_prod _
    (hf.comp (show Measurable (fun q : Vel × Vel => ((x, v), q)) by
      fun_prop)).aemeasurable

lemma micro_coarse_first_two {Ω : Type u} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ}
    {n : ℝ → Vel → Vel → ℝ} {S c : ℝ}
    (dhm : DHM2025Input D n0 S)
    (dhm' : DHM2025Input (microDilate D c) (fun x v => c * n0 x v) S)
    (hθ : dhm'.θ = dhm.θ)
    (hS : 0 < S) (hc : 0 < c) (hce : c < D.εHS) (he : D.εHS < 1 / 2)
    (h0 : ∀ x v, n 0 x v = n0 x v)
    (hm : ∀ t ∈ Set.Icc 0 S, Measurable (Function.uncurry (n t)))
    (hn : ∀ t ∈ Set.Icc 0 S, ∀ x v, 0 ≤ n t x v)
    (hi : ∀ t ∈ Set.Icc 0 S, Integrable (Function.uncurry (n t)) microPhaseMeasure)
    (hmass : ∀ t ∈ Set.Icc 0 S,
      (∫ x in unitCube3, ∫ v : Vel, n t x v) = 1)
    (hdom : ∀ s z, 0 ≤ D.corrFn s 0 z ∧
      D.corrFn s 0 z ≤ ∏ j : Fin s, n0 (z j).1 (z j).2) :
    MicroFirstTwo (microDilate D c) (fun t x v => c * n t x v) S dhm'.θ := by
  letI : IsFiniteMeasure (volume.restrict unitCube3) := micro_cube_finite
  let m := microPhaseMeasure
  letI : SFinite m := by
    dsimp [m, microPhaseMeasure]
    infer_instance
  let mk := fun (p : (Vel × Vel) × (Vel × Vel)) (k : Fin 2) =>
    if k = 0 then p.1 else p.2
  have hmk : Measurable mk := by
    apply measurable_pi_lambda
    intro k
    by_cases hk : k = 0
    · simp only [mk, if_pos hk]
      exact measurable_fst
    · simp only [mk, if_neg hk]
      exact measurable_snd
  let f1 := fun t (p : Vel × Vel) => D.corrFn 1 t (fun _ => p)
  let f2 := fun t (p : (Vel × Vel) × (Vel × Vel)) => D.corrFn 2 t (mk p)
  let g1 := fun t => Function.uncurry (n t)
  let g2 := fun t (p : (Vel × Vel) × (Vel × Vel)) => g1 t p.1 * g1 t p.2
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 S := ⟨le_rfl, hS.le⟩
  have hf1 : ∀ t ∈ Set.Icc 0 S, Measurable (f1 t) := fun t ht =>
    (dhm.corrFn_measurable 1 t ht).comp micro_one_map
  have hf2 : ∀ t ∈ Set.Icc 0 S, Measurable (f2 t) := fun t ht =>
    (dhm.corrFn_measurable 2 t ht).comp hmk
  have hg1 : ∀ t ∈ Set.Icc 0 S, (∫ p, g1 t p ∂m) = 1 := by
    intro t ht
    have h := hi t ht
    unfold microPhaseMeasure at h
    exact (integral_prod _ h).trans (hmass t ht)
  have hg2i : ∀ t ∈ Set.Icc 0 S, Integrable (g2 t) (m.prod m) :=
    fun t ht => (hi t ht).mul_prod (hi t ht)
  have hg2 : ∀ t ∈ Set.Icc 0 S, (∫ p, g2 t p ∂m.prod m) = 1 := by
    intro t ht
    rw [integral_prod _ (hg2i t ht)]
    simp only [g2, integral_const_mul, hg1 t ht, mul_one]
    <;> exact hg1 t ht
  have hlin1 : ∀ t ∈ Set.Icc 0 S,
      (∫⁻ p, ENNReal.ofReal (f1 t p) ∂m) ≤ 1 := by
    intro t ht
    have hconst := dhm.emp_expect_1 t (fun _ => 1) ht measurable_const
    have hconst0 := dhm.emp_expect_1 0 (fun _ => 1) ht0 measurable_const
    simp only [one_mul] at hconst hconst0
    calc
      (∫⁻ p, ENNReal.ofReal (f1 t p) ∂m) =
          ∫⁻ p, ENNReal.ofReal (f1 0 p) ∂m := by
        dsimp [m, microPhaseMeasure]
        rw [lintegral_prod _ (hf1 t ht).ennreal_ofReal.aemeasurable,
          lintegral_prod _ (hf1 0 ht0).ennreal_ofReal.aemeasurable]
        exact hconst.symm.trans hconst0
      _ ≤ ∫⁻ p, ENNReal.ofReal (g1 0 p) ∂m := by
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        simpa only [f1, g1, Function.uncurry_apply_pair, Function.uncurry,
          h0, Fin.prod_univ_one] using (hdom 1 (fun _ => p)).2
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hi 0 ht0)
          (Eventually.of_forall fun p => hn 0 ht0 p.1 p.2)]
        simpa only [g1, m, ENNReal.ofReal_one] using
          congrArg ENNReal.ofReal (hg1 0 ht0)
  have hlin2 : ∀ t ∈ Set.Icc 0 S,
      (∫⁻ p, ENNReal.ofReal (f2 t p) ∂m.prod m) ≤ 1 := by
    intro t ht
    have hconst := dhm.emp_expect_2 t (fun _ => 1) ht measurable_const
    have hconst0 := dhm.emp_expect_2 0 (fun _ => 1) ht0 measurable_const
    simp only [one_mul] at hconst hconst0
    calc
      (∫⁻ p, ENNReal.ofReal (f2 t p) ∂m.prod m) =
          ∫⁻ p, ENNReal.ofReal (f2 0 p) ∂m.prod m := by
        rw [micro_pair_lintegral _ (hf2 t ht).ennreal_ofReal,
          micro_pair_lintegral _ (hf2 0 ht0).ennreal_ofReal]
        exact hconst.symm.trans hconst0
      _ ≤ ∫⁻ p, ENNReal.ofReal (g2 0 p) ∂m.prod m := by
        apply lintegral_mono
        intro p
        apply ENNReal.ofReal_le_ofReal
        simpa [f2, g2, g1, Function.uncurry, mk, h0, Fin.prod_univ_two]
          using (hdom 2 (mk p)).2
      _ = 1 := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hg2i 0 ht0)
          (Eventually.of_forall fun p =>
            mul_nonneg (hn 0 ht0 p.1.1 p.1.2) (hn 0 ht0 p.2.1 p.2.2)),
          hg2 0 ht0, ENNReal.ofReal_one]
  have hpow : c ≤ D.εHS ^ dhm.θ := by
    have hp := Real.rpow_le_rpow_of_exponent_ge (hc.trans hce)
      (by linarith : D.εHS ≤ 1) dhm.hθ_le
    rw [Real.rpow_one] at hp
    exact hce.le.trans hp
  rw [hθ]
  constructor
  · intro t ht
    obtain ⟨hi1, hb1⟩ := micro_unit_distance (μ := m) (g := g1 t)
      (hf1 t ht) (fun p => dhm.corrFn_nonneg 1 t ht _) (hlin1 t ht)
      (hi t ht) (fun p => hn t ht p.1 p.2) (hg1 t ht)
    have heq : ∀ p : Vel × Vel,
        |(microDilate D c).corrFn 1 t (fun _ => p) - c * n t p.1 p.2| =
          c * |f1 t p - g1 t p| := by
      intro p
      simp only [microDilate, pow_one, f1, g1, Function.uncurry,
        ← mul_sub, abs_mul, abs_of_pos hc]
    refine ⟨(dhm'.corrFn_measurable 1 t ht).comp micro_one_map, ?_, ?_⟩
    · simp_rw [heq]
      exact hi1.const_mul c
    · have hle := mul_le_mul_of_nonneg_left hb1 hc.le
      have hprod := integral_prod _ (hi1.const_mul c)
      rw [integral_const_mul] at hprod
      simp_rw [heq]
      change (∫ x in unitCube3, ∫ v : Vel,
        c * |f1 t (x,v) - g1 t (x,v)|) ≤ 2 * D.εHS ^ dhm.θ
      rw [← hprod]
      exact hle.trans (by linarith)
  · intro t ht
    obtain ⟨hi2, hb2⟩ := micro_unit_distance (μ := m.prod m) (g := g2 t)
      (hf2 t ht) (fun p => dhm.corrFn_nonneg 2 t ht _) (hlin2 t ht)
      (hg2i t ht) (fun p =>
        mul_nonneg (hn t ht p.1.1 p.1.2) (hn t ht p.2.1 p.2.2)) (hg2 t ht)
    have heq : ∀ p : (Vel × Vel) × (Vel × Vel),
        |(microDilate D c).corrFn 2 t (mk p) -
          c * n t p.1.1 p.1.2 * (c * n t p.2.1 p.2.2)| =
          c ^ 2 * |f2 t p - g2 t p| := by
      intro p
      change |c ^ 2 * f2 t p - c * g1 t p.1 * (c * g1 t p.2)| = _
      rw [show c * g1 t p.1 * (c * g1 t p.2) = c ^ 2 * g2 t p by
        dsimp [g2]; ring, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg c)]
    refine ⟨(dhm'.corrFn_measurable 2 t ht).comp hmk, ?_, ?_⟩
    · change Integrable (fun p =>
        |(microDilate D c).corrFn 2 t (mk p) -
          c * n t p.1.1 p.1.2 * (c * n t p.2.1 p.2.2)|) (m.prod m)
      simp_rw [heq]
      exact hi2.const_mul (c ^ 2)
    · have hle := mul_le_mul_of_nonneg_left hb2 (sq_nonneg c)
      have hprod := micro_pair_integral _ (hi2.const_mul (c ^ 2))
      rw [integral_const_mul] at hprod
      have hsq : c ^ 2 ≤ c := by nlinarith
      change (∫ x in unitCube3, ∫ v : Vel, ∫ y in unitCube3, ∫ w : Vel,
        |(microDilate D c).corrFn 2 t (mk ((x,v),(y,w))) -
          c * n t x v * (c * n t y w)|) ≤ 2 * D.εHS ^ dhm.θ
      simp_rw [heq]
      rw [← hprod]
      exact hle.trans (by linarith)

lemma micro_coarse_moments {b N a r : ℝ}
    (hb : 0 < b) (hN : 0 < N) (ha : 0 < a) (hr : 0 < r) :
    ∃ C > 0, ∀ {Ω : Type u} [MeasurableSpace Ω]
      {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ}
      {n : ℝ → Vel → Vel → ℝ} {S A : ℝ}
      (dhm : DHM2025Input D n0 S),
      0 < S → r < D.εHS → D.εHS < 1 / 2 → a ≤ D.α →
      MicroDensity n0 n S b N A D.α →
      (∀ s z, 0 ≤ D.corrFn s 0 z ∧
        D.corrFn s 0 z ≤ ∏ j : Fin s, n0 (z j).1 (z j).2) →
      MicroWeighted D n S dhm.θ C := by
  obtain ⟨C, hC, hup⟩ := prop_moment_upgrade.{u} hb hN ha
  obtain ⟨K, hK, H, hH, g, hg, hgi, hgm, hgr, hgb, hmean⟩ :=
    micro_gaussian_profile hb hN
  refine ⟨C / r ^ 2, by positivity, ?_⟩
  intro Ω inst D n0 n S A dhm hS hre he haD hn hdom
  have hr1 : r < 1 := by linarith
  have he0 := hr.trans hre
  have hα := ha.trans_le haD
  have hNbar : 0 ≤ D.Nbar := by
    unfold HardSphereData.Nbar
    positivity
  obtain ⟨dhm', hθ⟩ := micro_dilated_input dhm hr hr1 hNbar hn.mass0
  have hnm : ∀ t ∈ Set.Icc 0 S, Measurable (Function.uncurry (n t)) := by
    intro t ht
    exact hn.meas.comp
      (show Measurable (fun p : Vel × Vel => (t, p)) by fun_prop)
  have hni : ∀ t ∈ Set.Icc 0 S, Integrable (Function.uncurry (n t))
      microPhaseMeasure := by
    intro t ht
    exact micro_phase_integrable (hnm t ht)
      (hmean (n t) (hnm t ht) (hn.nn t ht) (hn.bound t ht)).1
  have hmass : ∀ t ∈ Set.Icc 0 S,
      (∫ x in unitCube3, ∫ v : Vel, n t x v) = 1 :=
    fun t ht => (hn.mass t ht).trans hn.mass0
  have hpair := micro_coarse_first_two dhm dhm' hθ hS hr hre he hn.init
    hnm hn.nn hni hmass hdom
  have hα' : a ≤ (microDilate D r).α := by
    change a ≤ D.α / r
    exact (le_div_iff₀ hr).mpr
      ((show a * r ≤ a by nlinarith).trans haD)
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 S := ⟨le_rfl, hS.le⟩
  have hnn : ∀ t ∈ Set.Icc 0 S, ∀ x v, 0 ≤ r * n t x v :=
    fun t ht x v => mul_nonneg hr.le (hn.nn t ht x v)
  have hnb : ∀ t ∈ Set.Icc 0 S, ∀ x v,
      r * n t x v ≤ N * Real.exp (-(2 * b * ‖v‖ ^ 2)) := by
    intro t ht x v
    exact (show r * n t x v ≤ n t x v by
      simpa using mul_le_mul_of_nonneg_right hr1.le (hn.nn t ht x v)).trans
        (hn.bound t ht x v)
  have hw : MicroWeighted (microDilate D r) (fun t x v => r * n t x v)
      S dhm'.θ C := by
    apply hup (n := fun t x v => r * n t x v) dhm' hS he0 he hα'
      (measurable_const.mul hn.meas0) _ _
      (fun t ht => measurable_const.mul (hnm t ht)) hnn hnb _ _
      hpair.1 hpair.2
    · intro x v
      rw [← hn.init]
      exact hnn 0 ht0 x v
    · intro x v
      rw [← hn.init]
      exact hnb 0 ht0 x v
    · intro t ht
      simp_rw [integral_const_mul]
      rw [hn.mass t ht]
    · intro t ht
      have heq : ∀ v : Vel, ∀ z : ℝ, ‖v‖ ^ 2 * (r * z) = r * (‖v‖ ^ 2 * z) :=
        fun v z => mul_left_comm _ _ _
      simp_rw [heq, integral_const_mul]
      rw [hn.energy t ht]
  rw [hθ] at hw
  have hcancel : ∀ {X : Type} [MeasurableSpace X] {μ : Measure X}
      {f : X → ℝ} {c : ℝ}, 0 < c →
      Integrable (fun x => c * f x) μ → Integrable f μ := by
    intro X instX μ f c hc hi
    have h := hi.const_mul c⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using h
  have hpow : 0 ≤ D.εHS ^ dhm.θ := Real.rpow_nonneg he0.le _
  have hs : r ^ 2 ≤ r := by nlinarith
  have hscale : ∀ x y : ℝ, 0 ≤ y → r * x ≤ C * y → x ≤ C / r ^ 2 * y := by
    intro x y hy hx
    have h1 : x ≤ C / r * y := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr, mul_comm x r]
      exact hx
    exact h1.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hr) hs) hy)
  intro t ht
  obtain ⟨hi1, hi4, hi2, h1, h4, h2⟩ := hw t ht
  have hsub : ∀ x y : ℝ, |r * x - r * y| = r * |x - y| := by
    intro x y
    rw [← mul_sub, abs_mul, abs_of_pos hr]
  have hsub2 : ∀ x y z : ℝ,
      |r ^ 2 * x - r * y * (r * z)| = r ^ 2 * |x - y * z| := by
    intro x y z
    rw [show r * y * (r * z) = r ^ 2 * (y * z) by ring,
      ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
  have hcomm : ∀ x y : ℝ, x * (r * y) = r * (x * y) :=
    fun _ _ => mul_left_comm _ _ _
  have hcomm2 : ∀ x y : ℝ, x * (r ^ 2 * y) = r ^ 2 * (x * y) :=
    fun _ _ => mul_left_comm _ _ _
  have hcorr : ∀ s t z, (microDilate D r).corrFn s t z = r ^ s * D.corrFn s t z :=
    fun _ _ _ => rfl
  have hinv : (microDilate D r).Nbar⁻¹ = r * D.Nbar⁻¹ := by
    rw [micro_dilate_Nbar, inv_div, div_eq_mul_inv]
  simp only [hcorr, pow_one, hsub, hsub2] at hi1 hi4 hi2 h1 h4 h2
  simp only [hcomm] at hi1 hi4 h1 h4
  simp only [hcomm2] at hi2 h2
  simp only [integral_const_mul, hinv] at h1 h4 h2
  refine ⟨hcancel hr hi1, hcancel hr hi4, hcancel (sq_pos_of_pos hr) hi2,
    ?_, ?_, ?_⟩
  · rw [mul_assoc]
    apply hscale _ _ (by positivity)
    rw [← mul_assoc]
    exact h1
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    calc
      _ = (r * D.Nbar⁻¹) * (r * (∫ x in unitCube3, ∫ v : Vel,
          (1 + ‖v‖ ^ 4) * D.corrFn 1 t (fun _ => (x, v)))) := by ring
      _ ≤ C * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := h4
      _ = _ := by field_simp
  · apply le_of_mul_le_mul_left _ (sq_pos_of_pos hr)
    exact h2.trans_eq (by
      change C * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ = _
      field_simp)

lemma micro_density_slice {n0 : Vel → Vel → ℝ}
    {n : ℝ → Vel → Vel → ℝ} {S b N A α : ℝ}
    (hn : MicroDensity n0 n S b N A α) (t : ℝ) :
    Measurable (Function.uncurry (n t)) := by
  exact hn.meas.comp
    (show Measurable (fun p : Vel × Vel => (t, p)) from
      measurable_const.prodMk measurable_id)

lemma micro_uniform_moments {b N a P : ℝ}
    (hb : 0 < b) (hN : 0 < N) (ha : 0 < a) (hP : 0 < P) :
    ∃ Cm > 0, ∃ Ce > 0,
      ∀ {Ω : Type u} [MeasurableSpace Ω]
      {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ}
      {n : ℝ → Vel → Vel → ℝ} {S A L T : ℝ}
      (dhm : DHM2025Input D n0 S),
      0 < S → 0 < D.εHS → D.εHS < 1 / 2 → a ≤ D.α →
      0 < L → D.L = L → S = T / L → 0 < D.Mbar → D.Mbar ≤ P →
      MicroDensity n0 n S b N A D.α →
      MicroChaos D n S dhm.θ →
      MicroWeighted D n S dhm.θ Cm ∧ MicroEmpirical D n L T dhm.θ Ce := by
  obtain ⟨K, hK, H, hH, g, hg, hgi, hgm, hgr, hgb, hmean⟩ :=
    micro_gaussian_profile hb hN
  obtain ⟨r, hr, hcut⟩ := micro_diameter_cutoff K
  obtain ⟨C1, hC1, hup⟩ := prop_moment_upgrade.{u} hb hN ha
  obtain ⟨C2, hC2, hcoarse⟩ := micro_coarse_moments.{u} hb hN ha hr
  let Cm := max H (max C1 C2)
  have hCm : 0 < Cm := lt_of_lt_of_le hH (le_max_left _ _)
  obtain ⟨Ce, hCe, hemp⟩ := prop_emp_fields_L2.{u} hCm hP
  refine ⟨Cm, hCm, Ce, hCe, ?_⟩
  intro Ω inst D n0 n S A L T dhm hS he he1 hα hL hDL hST hM hMP hn hchaos
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 S := ⟨le_rfl, hS.le⟩
  have hnn0 : ∀ x v, 0 ≤ n0 x v := by
    intro x v
    rw [← hn.init x v]
    exact hn.nn 0 ht0 x v
  have hgb0 : ∀ x v, n0 x v ≤ N * Real.exp (-(2 * b * ‖v‖ ^ 2)) := by
    intro x v
    rw [← hn.init x v]
    exact hn.bound 0 ht0 x v
  have hnm : ∀ t ∈ Set.Icc 0 S, Measurable (Function.uncurry (n t)) :=
    fun t _ => micro_density_slice hn t
  have hm := fun t (ht : t ∈ Set.Icc 0 S) =>
    hmean (n t) (hnm t ht) (hn.nn t ht) (hn.bound t ht)
  have hw : MicroWeighted D n S dhm.θ Cm := by
    by_cases hes : D.εHS ≤ r
    · obtain ⟨hlog, hs⟩ := hcut D.εHS he hes
      have hexc := prop_dhm_exclusion_bound (n := fun _ v => g v)
        (s := 2) he he1 (fun _ v => hg v) hgm hgr
      have hexc' : (∫ z : Fin 2 → Vel × Vel,
          (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain 2 D.εHS
           then ∏ i : Fin 2, g (z i).2 else 0)) ≤ 20 * D.εHS ^ 3 := by
        convert hexc using 1 <;> norm_num
      have hsmall := micro_small_diameter he he1 dhm.hθ_le hs
      have hpair := micro_remove_indicator (n := n) dhm hK hg hgi hnm hn.nn
        (fun t ht x v => (hn.bound t ht x v).trans (hgb v))
        (fun t ht => (hm t ht).1) hchaos hlog hexc' hsmall
      have hu : MicroWeighted D n S dhm.θ C1 :=
        hup (n := n) dhm hS he he1 hα hn.meas0 hnn0 hgb0 hnm hn.nn hn.bound
          hn.mass hn.energy hpair.1 hpair.2
      exact micro_weighted_mono he hu
        ((le_max_left C1 C2).trans (le_max_right H (max C1 C2)))
    · have hc : MicroWeighted D n S dhm.θ C2 :=
        hcoarse (n := n) dhm hS (lt_of_not_ge hes) he1 hα hn
          (fun s z => prop_gc_initial_dominance dhm hS.le hnn0 s z)
      exact micro_weighted_mono he hc
        ((le_max_right C1 C2).trans (le_max_right H (max C1 C2)))
  refine ⟨hw, ?_⟩
  have hDLp : 0 < D.L := by rw [hDL]; exact hL
  intro t ψ Mψ ht hMψ hψ hψb
  have htt : t / D.L ∈ Set.Icc 0 S := by
    rw [hDL, hST]
    exact micro_time hL ht
  have hres := hemp (n := n) dhm hDLp hM hMP (ha.trans_le hα) he he1 hw
    (fun s hs => ⟨hnm s hs, (hm s hs).1, (hm s hs).2.trans (le_max_left H (max C1 C2))⟩)
    (t := t) (ψ := ψ) (Mψ := Mψ) htt hMψ hψ hψb
  simpa only [hDL] using hres

lemma micro_dhm_apply {Ω : Type u} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ}
    {n : ℝ → Vel → Vel → ℝ} {S b N A : ℝ}
    (dhm : DHM2025Input D n0 S)
    (hb : 0 < b) (hA : 0 < A) (hNA : N ≤ A)
    (hn : MicroDensity n0 n S b N A D.α)
    (hw : max 1 D.α * max 1 A * max 1 S ≤
      dhm.cDHM b * Real.sqrt (Real.log |Real.log D.εHS|)) :
    MicroChaos D n S dhm.θ := by
  have hgauss : ∀ t ∈ Set.Icc 0 S, ∀ x v,
      Real.exp (2 * b * ‖v‖ ^ 2) * n t x v ≤ A := by
    intro t ht x v
    calc
      Real.exp (2 * b * ‖v‖ ^ 2) * n t x v ≤
          Real.exp (2 * b * ‖v‖ ^ 2) *
            (N * Real.exp (-(2 * b * ‖v‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left (hn.bound t ht x v) (Real.exp_pos _).le
      _ = N := by
        rw [Real.exp_neg]
        have hp := (Real.exp_pos (2 * b * ‖v‖ ^ 2)).ne'
        field_simp
      _ ≤ A := hNA
  exact dhm.thm1_boltzmann_grad n b A hb hA hn.meas hn.per hn.nn hn.init
    hn.mild hn.mass0 hn.diff hgauss hn.grad hw

lemma micro_integral_div (f : ℝ → ℝ) {ℓ : ℝ} (hl : 0 < ℓ) :
    (∫ z : ℝ, f (z / ℓ)) = ℓ * ∫ z : ℝ, f z := by
  first
  | simpa only [smul_eq_mul, abs_of_pos hl] using Measure.integral_comp_div f ℓ
  | simpa only [smul_eq_mul, abs_of_pos hl] using integral_comp_div f ℓ
  | simpa only [smul_eq_mul, abs_of_pos hl] using Real.integral_comp_div f ℓ

lemma micro_kernel_mass {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hl : 0 < ℓ) :
    (∫ z : ℝ, scaledMollifier φ ℓ z) = 1 := by
  unfold scaledMollifier
  rw [integral_const_mul, micro_integral_div φ hl, hφ.integral_one, mul_one,
    inv_mul_cancel₀ hl.ne']

lemma micro_kernel_representation {φ : ℝ → ℝ} {ℓ : ℝ}
    (F : ℝ → Vel → ℝ) (x : ℝ) (v : Vel) :
    kineticConv1D φ ℓ F x v =
      ∫ z : ℝ, scaledMollifier φ ℓ z * F (x - z) v := by
  let H := fun z : ℝ => scaledMollifier φ ℓ z * F (x - z) v
  calc
    kineticConv1D φ ℓ F x v = ∫ y : ℝ, H (x - y) := by
      unfold kineticConv1D conv1D
      simp only [H, sub_sub_cancel]
    _ = ∫ z : ℝ, H z := by rw [integral_sub_left_eq_self]

lemma micro_kernel_average {k f : ℝ → ℝ} {a r : ℝ}
    (hk : ∀ z, 0 ≤ k z) (hk1 : (∫ z : ℝ, k z) = 1)
    (hf : Measurable f) (hr : 0 ≤ r) (hb : ∀ z, |f z - a| ≤ r) :
    |(∫ z : ℝ, k z * f z) - a| ≤ r := by
  have hki : Integrable k := by
    by_contra h
    rw [integral_undef h] at hk1
    norm_num at hk1
  have hki' : Integrable (fun z => k z * r) := hki.mul_const r
  have hsub : Integrable (fun z => k z * (f z - a)) := by
    apply hki'.mono' (hki.aestronglyMeasurable.mul
      (hf.sub measurable_const).aestronglyMeasurable)
    filter_upwards with z
    change ‖k z * (f z - a)‖ ≤ k z * r
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk z)]
    exact mul_le_mul_of_nonneg_left (hb z) (hk z)
  have hfa : Integrable (fun z => k z * f z) := by
    have he : (fun z => k z * f z) =
        (fun z => k z * (f z - a)) + (fun z => k z * a) := by
      funext z
      simp only [Pi.add_apply]
      ring
    rw [he]
    exact hsub.add (hki.mul_const a)
  have he : (∫ z : ℝ, k z * (f z - a)) =
      (∫ z : ℝ, k z * f z) - a := by
    simp only [mul_sub]
    rw [integral_sub hfa (hki.mul_const a), integral_mul_const, hk1, one_mul]
  rw [← he, ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  calc
    (∫ z : ℝ, ‖k z * (f z - a)‖) ≤ ∫ z : ℝ, k z * r := by
      apply integral_mono hsub.norm hki'
      intro z
      change ‖k z * (f z - a)‖ ≤ k z * r
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hk z)]
      exact mul_le_mul_of_nonneg_left (hb z) (hk z)
    _ = r := by rw [integral_mul_const, hk1, one_mul]

lemma micro_mollification {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {q ℓ d : ℝ} {F : ℝ → Vel → ℝ}
    (hl : 0 < ℓ) (hd : 0 ≤ d)
    (hm : Measurable (Function.uncurry F))
    (hn : ∀ x v, 0 ≤ F x v)
    (hg : ∀ x v, weightQ q U.bulkVel v * |F x v - localMaxwellian U v| ≤ d) :
    Measurable (Function.uncurry (kineticConv1D φ ℓ F)) ∧
    (∀ x v, 0 ≤ kineticConv1D φ ℓ F x v) ∧
    (∀ x v, weightQ q U.bulkVel v *
      |kineticConv1D φ ℓ F x v - localMaxwellian U v| ≤ d) ∧
    (∀ L, IsPeriodic1D L F → IsPeriodic1D L (kineticConv1D φ ℓ F)) ∧
    (∀ R > 0, (∀ x, R < |x| → ∀ v, F x v = localMaxwellian U v) →
      ∀ x, R + ℓ < |x| → ∀ v, kineticConv1D φ ℓ F x v = localMaxwellian U v) := by
  let k := scaledMollifier φ ℓ
  have hk : ∀ z, 0 ≤ k z := fun z =>
    mul_nonneg (inv_nonneg.mpr hl.le) (hφ.nonneg _)
  have hk1 : (∫ z : ℝ, k z) = 1 := micro_kernel_mass hφ hl
  have hkm : Measurable k := by
    have hp := hφ.smooth.continuous.measurable
    exact measurable_const.mul (hp.comp (measurable_id.div_const ℓ))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hmap : Measurable (fun p : (ℝ × Vel) × ℝ =>
        (p.1.1 - p.2, p.1.2)) := by fun_prop
    have hi : Measurable (fun p : (ℝ × Vel) × ℝ =>
        k p.2 * F (p.1.1 - p.2) p.1.2) :=
      (hkm.comp measurable_snd).mul (hm.comp hmap)
    have he : Function.uncurry (kineticConv1D φ ℓ F) =
        (fun p : ℝ × Vel => ∫ z : ℝ, k z * F (p.1 - z) p.2) := by
      funext p
      exact micro_kernel_representation F p.1 p.2
    rw [he]
    exact hi.stronglyMeasurable.integral_prod_right'.measurable
  · intro x v
    rw [micro_kernel_representation]
    exact integral_nonneg fun z => mul_nonneg (hk z) (hn _ _)
  · intro x v
    rw [micro_kernel_representation]
    have hw : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    have hf : Measurable (fun z : ℝ => F (x - z) v) :=
      hm.comp (show Measurable (fun z : ℝ => (x - z, v)) by fun_prop)
    rw [mul_comm, ← le_div_iff₀ hw]
    apply micro_kernel_average hk hk1 hf (div_nonneg hd hw.le)
    intro z
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact hg _ _
  · intro L hp x
    funext v
    rw [micro_kernel_representation, micro_kernel_representation]
    apply integral_congr_ae
    filter_upwards with z
    rw [show x + L - z = x - z + L by ring, hp (x - z)]
  · intro R hR hs x hx v
    rw [micro_kernel_representation]
    calc
      (∫ z : ℝ, scaledMollifier φ ℓ z * F (x - z) v) =
          ∫ z : ℝ, k z * localMaxwellian U v := by
        apply integral_congr_ae
        filter_upwards with z
        by_cases hz : |z| ≤ ℓ
        · have ht := abs_add_le (x - z) z
          rw [sub_add_cancel] at ht
          have hout : R < |x - z| := by linarith
          rw [hs _ hout v]
        · have hz' : 1 < |z / ℓ| := by
            rw [abs_div, abs_of_pos hl]
            exact (one_lt_div hl).mpr (lt_of_not_ge hz)
          simp [k, scaledMollifier, hφ.supp _ hz']
      _ = localMaxwellian U v := by
        rw [integral_mul_const, hk1, one_mul]

lemma micro_average_sq {k : ℝ → ℝ} {V : Type*}
    [MeasureSpace V] [SigmaFinite (volume : Measure V)]
    {w : V → ℝ} {f : ℝ → V → ℝ} {C : ℝ}
    (hkm : Measurable k) (hkn : ∀ z, 0 ≤ k z)
    (hk1 : (∫ z : ℝ, k z) = 1)
    (hwm : Measurable w) (hwn : ∀ v, 0 ≤ w v)
    (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ z, Integrable (fun v => w v * f z v ^ 2))
    (hC : ∀ᵐ z : ℝ, Real.sqrt (∫ v, w v * f z v ^ 2) ≤ C) :
    Integrable (fun v => w v * (∫ z : ℝ, k z * f z v) ^ 2) ∧
    Integrable (fun z : ℝ => k z * Real.sqrt (∫ v, w v * f z v ^ 2)) ∧
    Real.sqrt (∫ v, w v * (∫ z : ℝ, k z * f z v) ^ 2) ≤
      ∫ z : ℝ, k z * Real.sqrt (∫ v, w v * f z v ^ 2) := by
  let m := fun z => Real.sqrt (∫ v, w v * f z v ^ 2)
  let g := fun v => ∫ z : ℝ, k z * f z v
  have hm0 : ∀ z, 0 ≤ m z := fun _ => Real.sqrt_nonneg _
  have hm2 : ∀ z, m z ^ 2 = ∫ v, w v * f z v ^ 2 := by
    intro z
    exact Real.sq_sqrt (integral_nonneg fun v =>
      mul_nonneg (hwn v) (sq_nonneg _))
  have hmm : Measurable m := by
    have hm : Measurable (fun p : ℝ × V => w p.2 * f p.1 p.2 ^ 2) :=
      (hwm.comp measurable_snd).mul (hfm.pow_const 2)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable.sqrt
  have hgm : Measurable g := by
    have hm : Measurable (fun p : V × ℝ => k p.2 * f p.2 p.1) :=
      (hkm.comp measurable_snd).mul (hfm.comp measurable_swap)
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hki : Integrable k := by
    by_contra he
    rw [integral_undef he] at hk1
    norm_num at hk1
  have hmi : Integrable (fun z => k z * m z) := by
    apply (hki.mul_const C).mono' (hkm.mul hmm).aestronglyMeasurable
    filter_upwards [hC] with z hz
    change ‖k z * m z‖ ≤ k z * C
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkn z) (hm0 z))]
    exact mul_le_mul_of_nonneg_left hz (hkn z)
  let I := ∫ z : ℝ, k z * m z
  have hI : 0 ≤ I := integral_nonneg fun z => mul_nonneg (hkn z) (hm0 z)
  have haux : ∀ η : ℝ, 0 < η →
      Integrable (fun v => w v * g v ^ 2) ∧
      Real.sqrt (∫ v, w v * g v ^ 2) ≤ I + η := by
    intro η hη
    let A := I + η
    have hA : 0 < A := add_pos_of_nonneg_of_pos hI hη
    let r := fun z => m z + η
    have hr : ∀ z, 0 < r z := fun z => add_pos_of_nonneg_of_pos (hm0 z) hη
    have hrm : Measurable r := hmm.add measurable_const
    have hri : Integrable (fun z => k z * r z) := by
      simp only [r, mul_add]
      exact hmi.add (hki.mul_const η)
    have hir : (∫ z : ℝ, k z * r z) = A := by
      simp only [r, mul_add]
      rw [integral_add hmi (hki.mul_const η), integral_mul_const, hk1, one_mul]
    let P := fun z v => (k z / r z) * (w v * f z v ^ 2)
    have hp0 : ∀ z v, 0 ≤ P z v := fun z v =>
      mul_nonneg (div_nonneg (hkn z) (hr z).le)
        (mul_nonneg (hwn v) (sq_nonneg _))
    have hpm : Measurable (Function.uncurry P) := by
      exact ((hkm.div hrm).comp measurable_fst).mul
        ((hwm.comp measurable_snd).mul (hfm.pow_const 2))
    have hpi : ∀ z, Integrable (P z) :=
      fun z => (hfi z).const_mul (k z / r z)
    have hpint : ∀ z, (∫ v, P z v) ≤ k z * m z := by
      intro z
      dsimp [P]
      rw [integral_const_mul, ← hm2]
      rw [div_mul_eq_mul_div, div_le_iff₀ (hr z)]
      have h := mul_nonneg (mul_nonneg (hkn z) (hm0 z)) hη.le
      dsimp [r]
      nlinarith
    have hpmi : Integrable (fun z => ∫ v, P z v) := by
      apply hmi.mono' hpm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      filter_upwards with z
      change ‖∫ v, P z v‖ ≤ k z * m z
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg (hp0 z))]
      exact hpint z
    have hp : Integrable (Function.uncurry P)
        ((volume : Measure ℝ).prod (volume : Measure V)) := by
      apply (integrable_prod_iff hpm.aestronglyMeasurable).mpr
      refine ⟨Eventually.of_forall hpi, ?_⟩
      change Integrable (fun z => ∫ v, ‖P z v‖)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hp0 _ _)] using hpmi
    have hpv : ∀ᵐ v, Integrable (fun z => P z v) := by
      first
      | exact hp.prod_left_ae
      | exact hp.prod_right_ae
    have hpis : Integrable (fun v => ∫ z : ℝ, P z v) := by
      first
      | exact hp.swap.integral_prod_left
      | exact hp.integral_prod_left
      | exact hp.integral_prod_right
    have htotal : (∫ v, ∫ z : ℝ, P z v) ≤ I := by
      have he : (∫ v, ∫ z : ℝ, P z v) = ∫ z : ℝ, ∫ v, P z v := by
        first
        | exact (integral_integral_swap hp).symm
        | exact (integral_integral_swap P hp).symm
        | exact (integral_prod_symm _ hp).symm.trans (integral_prod _ hp)
      rw [he]
      exact integral_mono hpmi hmi hpint
    have hpoint : ∀ᵐ v, w v * g v ^ 2 ≤ A * ∫ z : ℝ, P z v := by
      filter_upwards [hpv] with v hv
      by_cases hf : Integrable (fun z => k z * f z v)
      · have hquad : ∀ z,
            2 * A * w v * g v * (k z * f z v) ≤
              A ^ 2 * P z v + w v * g v ^ 2 * (k z * r z) := by
          intro z
          have hn := mul_nonneg (mul_nonneg (hkn z) (hwn v))
            (sq_nonneg (A * f z v - g v * r z))
          dsimp [P]
          have hrz := hr z
          field_simp
          <;> nlinarith
        have hh := integral_mono (hf.const_mul (2 * A * w v * g v))
          ((hv.const_mul (A ^ 2)).add (hri.const_mul (w v * g v ^ 2))) hquad
        change (∫ z : ℝ, 2 * A * w v * g v * (k z * f z v)) ≤
          ∫ z : ℝ, (A ^ 2 * P z v + w v * g v ^ 2 * (k z * r z)) at hh
        rw [integral_add (hv.const_mul (A ^ 2)) (hri.const_mul (w v * g v ^ 2)),
          integral_const_mul, integral_const_mul, integral_const_mul, hir] at hh
        change 2 * A * w v * g v * g v ≤
          A ^ 2 * (∫ z : ℝ, P z v) + w v * g v ^ 2 * A at hh
        apply le_of_mul_le_mul_left _ hA
        nlinarith
      · have hg : g v = 0 := integral_undef hf
        rw [hg, zero_pow (by decide : 2 ≠ 0), mul_zero]
        exact mul_nonneg hA.le (integral_nonneg fun z => hp0 z v)
    have hgi : Integrable (fun v => w v * g v ^ 2) := by
      apply (hpis.const_mul A).mono' (hwm.mul (hgm.pow_const 2)).aestronglyMeasurable
      filter_upwards [hpoint] with v hv
      change ‖w v * g v ^ 2‖ ≤ A * ∫ z : ℝ, P z v
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hwn v) (sq_nonneg _))]
      exact hv
    refine ⟨hgi, Real.sqrt_le_iff.mpr ⟨hA.le, ?_⟩⟩
    calc
      (∫ v, w v * g v ^ 2) ≤ ∫ v, A * ∫ z : ℝ, P z v :=
        integral_mono_ae hgi (hpis.const_mul A) hpoint
      _ = A * (∫ v, ∫ z : ℝ, P z v) := integral_const_mul _ _
      _ ≤ A * A := mul_le_mul_of_nonneg_left
        (htotal.trans (show I ≤ A by dsimp [A]; linarith)) hA.le
      _ = (I + η) ^ 2 := by dsimp [A]; ring
  refine ⟨(haux 1 zero_lt_one).1, hmi, ?_⟩
  exact le_of_forall_pos_le_add fun η hη => (haux η hη).2

lemma micro_H_average {μ : Vel → ℝ} {β C : ℝ}
    {k : ℝ → ℝ} {f : ℝ → Vel → ℝ}
    (hμm : Measurable μ) (hμn : ∀ v, 0 ≤ μ v)
    (hkm : Measurable k) (hkn : ∀ z, 0 ≤ k z)
    (hk1 : (∫ z : ℝ, k z) = 1)
    (hfm : Measurable (Function.uncurry f))
    (hfi : ∀ z, Integrable (fun v =>
      Real.exp (2 * β * ‖v‖ ^ 2) * f z v ^ 2 / μ v))
    (hC : ∀ᵐ z : ℝ, normHbeta μ β (f z) ≤ C) :
    Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) *
      (∫ z : ℝ, k z * f z v) ^ 2 / μ v) ∧
    Integrable (fun z => k z * normHbeta μ β (f z)) ∧
    normHbeta μ β (fun v => ∫ z : ℝ, k z * f z v) ≤
      ∫ z : ℝ, k z * normHbeta μ β (f z) := by
  let w := fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) / μ v
  have hwm : Measurable w := by
    dsimp [w]
    fun_prop
  have hwn : ∀ v, 0 ≤ w v := fun v =>
    div_nonneg (Real.exp_pos _).le (hμn v)
  have hw : ∀ v (a : ℝ), w v * a ^ 2 =
      Real.exp (2 * β * ‖v‖ ^ 2) * a ^ 2 / μ v := by
    intro v a
    dsimp [w]
    ring
  have hfi' : ∀ z, Integrable (fun v => w v * f z v ^ 2) := by
    simpa only [hw] using hfi
  have hC' : ∀ᵐ z : ℝ, Real.sqrt (∫ v, w v * f z v ^ 2) ≤ C := by
    simpa only [hw, normHbeta] using hC
  have h := micro_average_sq (f := f) hkm hkn hk1 hwm hwn hfm hfi' hC'
  simpa only [hw, normHbeta] using h

lemma micro_partition_bound {μ : Vel → ℝ} {β : ℝ}
    {F : ℝ → Vel → ℝ} (ht : kineticTV μ β F Set.univ ≠ ⊤)
    (n : ℕ) (p : Fin (n + 1) → ℝ) (hp : Monotone p) :
    (∑ i : Fin n, normHbeta μ β
      (fun v => F (p i.succ) v - F (p i.castSucc) v)) ≤
      (kineticTV μ β F Set.univ).toReal := by
  have hh : (∑ i : Fin n, ENNReal.ofReal (normHbeta μ β
      (fun v => F (p i.succ) v - F (p i.castSucc) v))) ≤
      kineticTV μ β F Set.univ := by
    unfold kineticTV
    exact le_iSup_of_le n (le_iSup_of_le p (le_iSup_of_le hp
      (le_iSup_of_le (fun _ => Set.mem_univ _) le_rfl)))
  have hnn : ∀ i : Fin n, i ∈ Finset.univ → 0 ≤ normHbeta μ β
      (fun v => F (p i.succ) v - F (p i.castSucc) v) :=
    fun _ _ => Real.sqrt_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg hnn] at hh
  exact (ENNReal.ofReal_le_iff_le_toReal ht).mp hh

lemma micro_pair_bound {μ : Vel → ℝ} {β : ℝ}
    {F : ℝ → Vel → ℝ} (ht : kineticTV μ β F Set.univ ≠ ⊤)
    (x y : ℝ) :
    normHbeta μ β (fun v => F x v - F y v) ≤
      (kineticTV μ β F Set.univ).toReal := by
  have haux : ∀ a b : ℝ, a ≤ b →
      normHbeta μ β (fun v => F b v - F a v) ≤
        (kineticTV μ β F Set.univ).toReal := by
    intro a b hab
    let p : Fin 2 → ℝ := ![a, b]
    have hp : Monotone p := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢ <;> exact hab
    have h := micro_partition_bound ht 1 p hp
    simpa [Fin.sum_univ_one, p] using h
  rcases le_total y x with h | h
  · exact haux y x h
  · have he : normHbeta μ β (fun v => F x v - F y v) =
        normHbeta μ β (fun v => F y v - F x v) := by
      unfold normHbeta
      congr 1
      apply integral_congr_ae
      filter_upwards with v
      rw [sub_sq_comm (F x v) (F y v)]
    rw [he]
    exact haux x y h

lemma micro_enorm_real (x : ℝ) :
    ‖x‖ₑ = ENNReal.ofReal |x| := by
  have he : ‖x‖ₑ.toReal = |x| := by
    change (↑‖x‖₊ : ℝ≥0∞).toReal = |x|
    rw [ENNReal.coe_toReal, coe_nnnorm, Real.norm_eq_abs]
  rw [← he, ENNReal.ofReal_toReal (by finiteness)]

lemma micro_maxwellian_meas (U : EulerState) :
    Measurable (localMaxwellian U) := by
  change Measurable (fun v : Vel =>
    U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
      Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)))
  fun_prop

lemma micro_H_meas {μ : Vel → ℝ} {β : ℝ}
    {F : ℝ → Vel → ℝ} (hμ : Measurable μ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (fun x => normHbeta μ β (fun v => F x v - μ v)) := by
  have h : Measurable (fun p : ℝ × Vel =>
      Real.exp (2 * β * ‖p.2‖ ^ 2) * (F p.1 p.2 - μ p.2) ^ 2 / μ p.2) := by
    have h1 : Measurable (fun p : ℝ × Vel =>
        Real.exp (2 * β * ‖p.2‖ ^ 2)) := by fun_prop
    exact (h1.mul ((hF.sub (hμ.comp measurable_snd)).pow_const 2)).div
      (hμ.comp measurable_snd)
  exact h.stronglyMeasurable.integral_prod_right'.measurable.sqrt

open MeasureTheory.Measure in
lemma micro_sub_preserving (x : ℝ) :
    MeasurePreserving (fun z : ℝ => x - z) volume volume := by
  have ha : MeasurePreserving (fun z : ℝ => x + z) volume volume := by
    first
    | exact measurePreserving_add_left volume x
    | exact measurePreserving_add_left x volume
  have hn : MeasurePreserving (fun z : ℝ => -z) volume volume := by
    first
    | exact measurePreserving_neg volume
    | exact ⟨measurable_neg, by simp⟩
  simpa only [Function.comp_def, sub_eq_add_neg] using ha.comp hn

lemma micro_mollified_small {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {q β ℓ d : ℝ} {F : ℝ → Vel → ℝ}
    (hl : 0 < ℓ) (hd : 0 ≤ d)
    (hm : Measurable (Function.uncurry F))
    (hev : ∀ x, IsTransverselyEven (F x))
    (hn : ∀ x v, 0 ≤ F x v)
    (hg : ∀ x v, weightQ q U.bulkVel v * |F x v - localMaxwellian U v| ≤ d)
    (hs : HasSmallKineticData (localMaxwellian U) β F d) :
    HasSmallKineticData (localMaxwellian U) β (kineticConv1D φ ℓ F) d := by
  let μ := localMaxwellian U
  let G := kineticConv1D φ ℓ F
  let k := scaledMollifier φ ℓ
  let H := normHbeta μ β
  let E := fun x => H (fun v => F x v - μ v)
  let L := (eLpNorm E ⊤ volume).toReal
  let V := (kineticTV μ β F Set.univ).toReal
  have ht : 0 < U.temp := by
    unfold EulerState.temp
    exact div_pos (sub_pos.mpr hU.2) (mul_pos (by norm_num) (pow_pos hU.1 _))
  have hμm : Measurable μ := micro_maxwellian_meas U
  have hμn : ∀ v, 0 ≤ μ v := by
    intro v
    have hρ := hU.1
    dsimp [μ, localMaxwellian]
    positivity
  have hkn : ∀ z, 0 ≤ k z := fun z =>
    mul_nonneg (inv_nonneg.mpr hl.le) (hφ.nonneg _)
  have hk1 : (∫ z : ℝ, k z) = 1 := micro_kernel_mass hφ hl
  have hkm : Measurable k :=
    measurable_const.mul (hφ.smooth.continuous.measurable.comp
      (measurable_id.div_const ℓ))
  have hki : Integrable k := by
    by_contra he
    rw [integral_undef he] at hk1
    norm_num at hk1
  have hH : ∀ f, 0 ≤ H f := fun _ => Real.sqrt_nonneg _
  have hEt : eLpNorm E ⊤ volume ≠ ⊤ := hs.2.2.1
  have hVt : kineticTV μ β F Set.univ ≠ ⊤ := hs.2.2.2.1
  have hEm : Measurable E := micro_H_meas (β := β) hμm hm
  have hE : ∀ᵐ x : ℝ, E x ≤ L := by
    have hh : ∀ᵐ x : ℝ, ‖E x‖ₑ ≤ eLpNorm E ⊤ volume := by
      rw [eLpNorm_exponent_top]
      · exact ae_le_eLpNormEssSup
      all_goals exact hEm.aestronglyMeasurable
    filter_upwards [hh] with x hx
    have hx0 : 0 ≤ E x := hH _
    rw [micro_enorm_real, abs_of_nonneg hx0] at hx
    exact (ENNReal.ofReal_le_iff_le_toReal hEt).mp hx
  have hshift : ∀ x, Measurable (fun p : ℝ × Vel => F (x - p.1) p.2) := by
    intro x
    exact hm.comp (show Measurable (fun p : ℝ × Vel => (x - p.1, p.2)) by fun_prop)
  have hkiF : ∀ x v, Integrable (fun z => k z * F (x - z) v) := by
    intro x v
    have hw : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    have hfm : Measurable (fun z => F (x - z) v) :=
      hm.comp (show Measurable (fun z : ℝ => (x - z, v)) by fun_prop)
    apply (hki.mul_const (d / weightQ q U.bulkVel v + μ v)).mono'
      (hkm.mul hfm).aestronglyMeasurable
    filter_upwards with z
    have hb : |F (x - z) v - μ v| ≤ d / weightQ q U.bulkVel v := by
      rw [le_div_iff₀ hw, mul_comm]
      exact hg (x - z) v
    change ‖k z * F (x - z) v‖ ≤ k z * (d / weightQ q U.bulkVel v + μ v)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hkn z) (hn _ _))]
    apply mul_le_mul_of_nonneg_left _ (hkn z)
    linarith [le_abs_self (F (x - z) v - μ v)]
  have hsingle : ∀ x,
      Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) *
        (G x v - μ v) ^ 2 / μ v) ∧
      H (fun v => G x v - μ v) ≤ L := by
    intro x
    let f := fun z v => F (x - z) v - μ v
    have hfm : Measurable (Function.uncurry f) :=
      (hshift x).sub (hμm.comp measurable_snd)
    have hfc : ∀ᵐ z : ℝ, H (f z) ≤ L := by
      exact (micro_sub_preserving x).quasiMeasurePreserving.ae hE
    have hh := micro_H_average (β := β) (f := f) hμm hμn hkm hkn hk1
      hfm (fun z => hs.1 (x - z)) hfc
    have he : (fun v => ∫ z : ℝ, k z * f z v) = (fun v => G x v - μ v) := by
      funext v
      dsimp [f]
      simp only [mul_sub]
      rw [integral_sub (hkiF x v) (hki.mul_const (μ v)), integral_mul_const,
        hk1, one_mul]
      exact congrArg (fun a => a - μ v)
        (micro_kernel_representation (φ := φ) (ℓ := ℓ) F x v).symm
    have hle : (∫ z : ℝ, k z * H (f z)) ≤ L := by
      calc
        (∫ z : ℝ, k z * H (f z)) ≤ ∫ z : ℝ, k z * L := by
          apply integral_mono_ae hh.2.1 (hki.mul_const L)
          filter_upwards [hfc] with z hz
          exact mul_le_mul_of_nonneg_left hz (hkn z)
        _ = L := by rw [integral_mul_const, hk1, one_mul]
    have hi := hh.1
    have hb := hh.2.2.trans hle
    change Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) *
      ((fun w => ∫ z : ℝ, k z * f z w) v) ^ 2 / μ v) at hi
    rw [he] at hi hb
    exact ⟨hi, hb⟩
  have hpair : ∀ x y,
      Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) *
        (G x v - G y v) ^ 2 / μ v) ∧
      Integrable (fun z => k z * H (fun v => F (x - z) v - F (y - z) v)) ∧
      H (fun v => G x v - G y v) ≤
        ∫ z : ℝ, k z * H (fun v => F (x - z) v - F (y - z) v) := by
    intro x y
    let f := fun z v => F (x - z) v - F (y - z) v
    have hfm : Measurable (Function.uncurry f) := (hshift x).sub (hshift y)
    have hfc : ∀ᵐ z : ℝ, H (f z) ≤ V :=
      Eventually.of_forall fun z => micro_pair_bound hVt (x - z) (y - z)
    have hh := micro_H_average (β := β) (f := f) hμm hμn hkm hkn hk1
      hfm (fun z => hs.2.1 (x - z) (y - z)) hfc
    have he : (fun v => ∫ z : ℝ, k z * f z v) = (fun v => G x v - G y v) := by
      funext v
      dsimp [f]
      simp only [mul_sub]
      rw [integral_sub (hkiF x v) (hkiF y v)]
      exact congrArg₂ (fun a b : ℝ => a - b)
        (micro_kernel_representation (φ := φ) (ℓ := ℓ) F x v).symm
        (micro_kernel_representation (φ := φ) (ℓ := ℓ) F y v).symm
    have hi := hh.1
    have hb := hh.2.2
    change Integrable (fun v => Real.exp (2 * β * ‖v‖ ^ 2) *
      ((fun w => ∫ z : ℝ, k z * f z w) v) ^ 2 / μ v) at hi
    rw [he] at hi hb
    exact ⟨hi, hh.2.1, hb⟩
  have hTV : kineticTV μ β G Set.univ ≤ kineticTV μ β F Set.univ := by
    unfold kineticTV
    refine iSup_le fun n => iSup_le fun p => iSup_le fun hp => iSup_le fun _ => ?_
    let a := fun (i : Fin n) (z : ℝ) =>
      k z * H (fun v => F (p i.succ - z) v - F (p i.castSucc - z) v)
    have hai : ∀ i, Integrable (a i) :=
      fun i => (hpair (p i.succ) (p i.castSucc)).2.1
    have hsum : (∑ i : Fin n, H (fun v => G (p i.succ) v - G (p i.castSucc) v)) ≤ V := by
      calc
        (∑ i : Fin n, H (fun v => G (p i.succ) v - G (p i.castSucc) v)) ≤
            ∑ i : Fin n, ∫ z : ℝ, a i z :=
          Finset.sum_le_sum fun i _ => (hpair (p i.succ) (p i.castSucc)).2.2
        _ = ∫ z : ℝ, ∑ i : Fin n, a i z := by
          rw [integral_finsetSum _ (fun i _ => hai i)]
        _ ≤ ∫ z : ℝ, k z * V := by
          apply integral_mono (integrable_finsetSum _ (fun i _ => hai i))
            (hki.mul_const V)
          intro z
          dsimp [a]
          rw [← Finset.mul_sum]
          apply mul_le_mul_of_nonneg_left _ (hkn z)
          exact micro_partition_bound hVt n (fun i => p i - z)
            (fun _ _ hij => sub_le_sub_right (hp hij) z)
        _ = V := by rw [integral_mul_const, hk1, one_mul]
    have hnn : ∀ i : Fin n, i ∈ Finset.univ → 0 ≤ normHbeta μ β
        (fun v => G (p i.succ) v - G (p i.castSucc) v) :=
      fun _ _ => Real.sqrt_nonneg _
    rw [← ENNReal.ofReal_sum_of_nonneg hnn]
    exact (ENNReal.ofReal_le_iff_le_toReal hVt).mpr hsum
  let E' := fun x => H (fun v => G x v - μ v)
  have hGm : Measurable (Function.uncurry G) :=
    (micro_mollification hU hφ hl hd hm hn hg).1
  have hE'm : Measurable E' := micro_H_meas (β := β) hμm hGm
  have hLp : eLpNorm E' ⊤ volume ≤ eLpNorm E ⊤ volume := by
    rw [eLpNorm_exponent_top]
    · have hae : ∀ᵐ x : ℝ, ‖E' x‖ₑ ≤ eLpNorm E ⊤ volume := by
        filter_upwards with x
        rw [micro_enorm_real, abs_of_nonneg (show 0 ≤ E' x from hH _)]
        exact (ENNReal.ofReal_le_iff_le_toReal hEt).mpr (hsingle x).2
      exact essSup_le_of_ae_le (μ := (volume : Measure ℝ))
        (f := fun x : ℝ => ‖E' x‖ₑ) (eLpNorm E ⊤ volume) hae
        (hfbdd := ⟨⊥, fun _ _ => bot_le⟩)
    all_goals exact hE'm.aestronglyMeasurable
  refine ⟨fun x => (hsingle x).1, fun x y => (hpair x y).1,
    ne_top_of_le_ne_top hEt hLp, ne_top_of_le_ne_top hVt hTV, ?_⟩
  exact (add_le_add (ENNReal.toReal_mono hEt hLp)
    (ENNReal.toReal_mono hVt hTV)).trans hs.2.2.2.2

lemma micro_conv_even {φ : ℝ → ℝ} {ℓ : ℝ} {F : ℝ → Vel → ℝ}
    (hev : ∀ x, IsTransverselyEven (F x)) :
    ∀ x, IsTransverselyEven (kineticConv1D φ ℓ F x) := by
  intro x
  constructor
  · intro v
    unfold kineticConv1D conv1D
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (fun a => scaledMollifier φ ℓ (x - y) * a) ((hev y).1 v))
  · intro v
    unfold kineticConv1D conv1D
    exact integral_congr_ae (Eventually.of_forall fun y =>
      congrArg (fun a => scaledMollifier φ ℓ (x - y) * a) ((hev y).2 v))

lemma micro_kernel_deriv {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {ℓ : ℝ} (hl : 0 < ℓ) :
    HasCompactSupport (scaledMollifier φ ℓ) ∧
    ContDiff ℝ 1 (scaledMollifier φ ℓ) ∧
    Integrable (deriv (scaledMollifier φ ℓ)) ∧
    (∫ z : ℝ, |deriv (scaledMollifier φ ℓ) z|) =
      (∫ z : ℝ, |deriv φ z|) * ℓ⁻¹ := by
  let k := scaledMollifier φ ℓ
  have hkc : HasCompactSupport k := by
    change IsCompact (closure (Function.support k))
    apply (isCompact_Icc (a := -ℓ) (b := ℓ)).of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_Icc
    intro z hz
    change k z ≠ 0 at hz
    by_contra hout
    have hlt : ℓ < |z| := lt_of_not_ge fun h => hout (abs_le.mp h)
    have hdiv : 1 < |z / ℓ| := by
      rw [abs_div, abs_of_pos hl]
      exact (one_lt_div hl).mpr hlt
    exact hz (by simp [k, scaledMollifier, hφ.supp _ hdiv])
  have hk : ContDiff ℝ 1 k := by
    have hp : ContDiff ℝ 1 φ := hφ.smooth.of_le (by simp)
    exact contDiff_const.mul (hp.comp (contDiff_id.div_const ℓ))
  have hdi : Integrable (deriv k) :=
    (hk.continuous_deriv le_rfl).integrable_of_hasCompactSupport hkc.deriv
  have hd : ∀ z : ℝ,
      deriv k z = ℓ⁻¹ * (deriv φ (z / ℓ) * (1 / ℓ)) := by
    intro z
    have hp := (hφ.smooth.differentiable (by simp) (z / ℓ)).hasDerivAt
    have hx : HasDerivAt (fun y : ℝ => y / ℓ) (1 / ℓ) z :=
      (hasDerivAt_id' z).div_const ℓ
    exact ((hp.comp z hx).const_mul ℓ⁻¹).deriv
  refine ⟨hkc, hk, hdi, ?_⟩
  change (∫ z : ℝ, |deriv k z|) = _
  simp only [hd, abs_mul, abs_inv, abs_div, abs_one, abs_of_pos hl]
  rw [integral_const_mul, integral_mul_const,
    micro_integral_div (fun y => |deriv φ y|) hl]
  field_simp

lemma micro_periodic_gradient {U : EulerState} (hU : U.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {q ℓ d : ℝ} {F : ℝ → Vel → ℝ}
    (hl : 0 < ℓ) (hl1 : ℓ ≤ 1) (hd : 0 ≤ d)
    (hm : Measurable (Function.uncurry F))
    (hp : IsPeriodic1D 1 F)
    (hn : ∀ x v, 0 ≤ F x v)
    (hg : ∀ x v, weightQ q U.bulkVel v * |F x v - localMaxwellian U v| ≤ d) :
    ∀ x v, DifferentiableAt ℝ (fun y => kineticConv1D φ ℓ F y v) x ∧
      weightQ q U.bulkVel v * |deriv (fun y => kineticConv1D φ ℓ F y v) x| ≤
        (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d := by
  intro x v
  let k := scaledMollifier φ ℓ
  let a := localMaxwellian U v
  let w := weightQ q U.bulkVel v
  let g : ℝ → ℝ := fun y => F y v - a
  have hw : 0 < w := Real.exp_pos _
  have hgm : Measurable g :=
    (hm.comp (show Measurable (fun y : ℝ => (y, v)) by fun_prop)).sub
      measurable_const
  have hgb : ∀ y, |g y| ≤ d / w := by
    intro y
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    exact hg y v
  have hloc : LocallyIntegrable g volume := by
    intro y
    refine ⟨Set.Icc (y - 1) (y + 1),
      Icc_mem_nhds (by linarith) (by linarith), ?_⟩
    apply (integrable_const (μ := volume.restrict (Set.Icc (y - 1) (y + 1)))
      (d / w)).mono' hgm.aestronglyMeasurable
    filter_upwards with z
    change ‖g z‖ ≤ d / w
    rw [Real.norm_eq_abs]
    exact hgb z
  obtain ⟨hkc, hk, hdi, hdn⟩ := micro_kernel_deriv hφ hl
  have hk1 : (∫ z : ℝ, k z) = 1 := micro_kernel_mass hφ hl
  have hki : Integrable k := hk.continuous.integrable_of_hasCompactSupport hkc
  have hi : ∀ (u : ℝ → ℝ), Integrable u → ∀ y : ℝ,
      Integrable (fun z => u z * g (y - z)) := by
    intro u hu y
    have hmeas : Measurable (fun z : ℝ => g (y - z)) :=
      hgm.comp (measurable_const.sub measurable_id)
    apply (hu.abs.mul_const (d / w)).mono'
      (hu.aestronglyMeasurable.mul hmeas.aestronglyMeasurable)
    filter_upwards with z
    change ‖u z * g (y - z)‖ ≤ |u z| * (d / w)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left (hgb _) (abs_nonneg _)
  have he : (fun y => kineticConv1D φ ℓ F y v) =
      (fun y => (∫ z : ℝ, k z * g (y - z)) + a) := by
    funext y
    rw [micro_kernel_representation]
    calc
      (∫ z : ℝ, scaledMollifier φ ℓ z * F (y - z) v) =
          ∫ z : ℝ, (k z * g (y - z) + k z * a) := by
        apply integral_congr_ae
        filter_upwards with z
        dsimp [g, k]
        ring
      _ = _ := by
        rw [integral_add (hi k hki y) (hki.mul_const a),
          integral_mul_const, hk1, one_mul]
  have hconv : HasDerivAt (fun y => ∫ z : ℝ, k z * g (y - z))
      (∫ z : ℝ, deriv k z * g (x - z)) x := by
    exact hkc.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℝ) hk hloc x
  have hdv := hconv.add_const a
  rw [he]
  refine ⟨hdv.differentiableAt, ?_⟩
  rw [hdv.deriv]
  change w * |∫ z : ℝ, deriv k z * g (x - z)| ≤ _
  have hi' := hi (deriv k) hdi x
  have hnorm : |∫ z : ℝ, deriv k z * g (x - z)| ≤
      ∫ z : ℝ, |deriv k z * g (x - z)| := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun z : ℝ => deriv k z * g (x - z))
  calc
    w * |∫ z : ℝ, deriv k z * g (x - z)| ≤
        w * ∫ z : ℝ, |deriv k z * g (x - z)| :=
      mul_le_mul_of_nonneg_left hnorm hw.le
    _ = ∫ z : ℝ, w * |deriv k z * g (x - z)| := by
      rw [integral_const_mul]
    _ ≤ ∫ z : ℝ, |deriv k z| * d := by
      apply integral_mono (hi'.abs.const_mul w) (hdi.abs.mul_const d)
      intro z
      change w * |deriv k z * g (x - z)| ≤ |deriv k z| * d
      rw [abs_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hg (x - z) v) (abs_nonneg _)
    _ = _ := by
      rw [integral_mul_const]
      exact congrArg (fun c : ℝ => c * d) hdn

lemma micro_gradient_weaken {φ : ℝ → ℝ} {ℓ d z : ℝ}
    (hl : 0 < ℓ) (hd : d ≤ 1)
    (hz : z ≤ (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d) :
    z ≤ ((∫ y : ℝ, |deriv φ y|) + 1) * ℓ⁻¹ := by
  have hi : 0 ≤ ∫ y : ℝ, |deriv φ y| :=
    integral_nonneg fun _ => abs_nonneg _
  calc
    z ≤ (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * d := hz
    _ ≤ (∫ y : ℝ, |deriv φ y|) * ℓ⁻¹ * 1 :=
      mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ ((∫ y : ℝ, |deriv φ y|) + 1) * ℓ⁻¹ := by
      rw [mul_one]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

lemma micro_periodized_trace {U : EulerState}
    {q L ℓ J d R : ℝ} {G : ℝ → Vel → ℝ}
    (hL : 0 < L) (hsize : 4 * R ≤ L)
    (hm : Measurable (Function.uncurry G))
    (hn : ∀ x v, 0 ≤ G x v)
    (hg : ∀ x v, weightQ q U.bulkVel v * |G x v - localMaxwellian U v| ≤ d)
    (hs : ∀ x, R < |x| → ∀ v, G x v = localMaxwellian U v)
    (hder : ∀ x v, DifferentiableAt ℝ (fun y => G y v) x ∧
      weightQ q U.bulkVel v * |deriv (fun y => G y v) x| ≤ J * ℓ⁻¹) :
    MicroTrace U q L ℓ J d (fun x v => localMaxwellian U v +
      periodizedSum L (fun _ y w => G y w - localMaxwellian U w) 0 x v) := by
  let H := fun x v => localMaxwellian U v +
    periodizedSum L (fun _ y w => G y w - localMaxwellian U w) 0 x v
  have hlocal : ∀ (x : ℝ) (k : ℤ), |x - (k : ℝ) * L| < 3 * L / 4 →
      ∀ v, H x v = G (x - (k : ℝ) * L) v := by
    intro x k hx v
    have hzero : ∀ i : ℤ, i ≠ k →
        G (x - (i : ℝ) * L) v - localMaxwellian U v = 0 := by
      intro i hi
      have hik : 1 ≤ |(k : ℝ) - (i : ℝ)| := by
        have hki : (1 : ℤ) ≤ |k - i| := by
          have hpos : (0 : ℤ) < |k - i| :=
            abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hi))
          omega
        exact_mod_cast hki
      have hdist : L ≤ |(x - (i : ℝ) * L) - (x - (k : ℝ) * L)| := by
        rw [show x - (i : ℝ) * L - (x - (k : ℝ) * L) =
          ((k : ℝ) - (i : ℝ)) * L by ring, abs_mul, abs_of_pos hL]
        simpa using mul_le_mul_of_nonneg_right hik hL.le
      have htri : |(x - (i : ℝ) * L) - (x - (k : ℝ) * L)| ≤
          |x - (i : ℝ) * L| + |x - (k : ℝ) * L| := by
        simpa only [sub_eq_add_neg, abs_neg] using
          abs_add_le (x - (i : ℝ) * L) (-(x - (k : ℝ) * L))
      have hout : R < |x - (i : ℝ) * L| := by linarith
      exact sub_eq_zero.mpr (hs _ hout v)
    change localMaxwellian U v +
      (∑' i : ℤ, (G (x - (i : ℝ) * L) v - localMaxwellian U v)) =
        G (x - (k : ℝ) * L) v
    rw [tsum_eq_single k hzero]
    ring
  let k : ℝ → ℤ := fun x => ⌊x / L + 1 / 2⌋
  have hk : ∀ x, |x - (k x : ℝ) * L| < 3 * L / 4 := by
    intro x
    have h1 : (k x : ℝ) ≤ x / L + 1 / 2 := Int.floor_le _
    have h2 : x / L + 1 / 2 < (k x : ℝ) + 1 := Int.lt_floor_add_one _
    have h3 : ((k x : ℝ) - 1 / 2) * L ≤ x :=
      (le_div_iff₀ hL).mp (by linarith)
    have h4 : x < ((k x : ℝ) + 1 / 2) * L :=
      (div_lt_iff₀ hL).mp (by linarith)
    rw [abs_lt]
    constructor <;> linarith
  have heq : ∀ x v, H x v = G (x - (k x : ℝ) * L) v :=
    fun x => hlocal x (k x) (hk x)
  have hde : ∀ x v, DifferentiableAt ℝ (fun y => H y v) x ∧
      weightQ q U.bulkVel v * |deriv (fun y => H y v) x| ≤ J * ℓ⁻¹ := by
    intro x v
    have he : (fun y => H y v) =ᶠ[𝓝 x]
        (fun y => G (y - (k x : ℝ) * L) v) := by
      have hc : Continuous (fun y : ℝ => |y - (k x : ℝ) * L|) := by fun_prop
      have he' : ∀ᶠ y in 𝓝 x, |y - (k x : ℝ) * L| < 3 * L / 4 :=
        (isOpen_lt hc continuous_const).mem_nhds (hk x)
      filter_upwards [he'] with y hy
      exact hlocal y (k x) hy v
    obtain ⟨hd, hb⟩ := hder (x - (k x : ℝ) * L) v
    have hshift : HasDerivAt (fun y : ℝ => y - (k x : ℝ) * L) 1 x := by
      simpa using (hasDerivAt_id' x).sub_const ((k x : ℝ) * L)
    have hcomp : HasDerivAt (fun y => G (y - (k x : ℝ) * L) v)
        (deriv (fun y => G y v) (x - (k x : ℝ) * L)) x := by
      simpa only [Function.comp_def, mul_one] using hd.hasDerivAt.comp x hshift
    have hh := hcomp.congr_of_eventuallyEq he
    exact ⟨hh.differentiableAt, by rw [hh.deriv]; exact hb⟩
  change MicroTrace U q L ℓ J d H
  constructor
  · have hkm : Measurable k := by
      dsimp [k]
      fun_prop
    have hmap : Measurable (fun p : ℝ × Vel => (p.1 - (k p.1 : ℝ) * L, p.2)) := by
      fun_prop
    have he : Function.uncurry H =
        Function.uncurry G ∘ (fun p : ℝ × Vel => (p.1 - (k p.1 : ℝ) * L, p.2)) := by
      funext p
      exact heq p.1 p.2
    rw [he]
    exact hm.comp hmap
  · intro x
    funext v
    have hx : |x + L - ((k x + 1 : ℤ) : ℝ) * L| < 3 * L / 4 := by
      push_cast
      rw [show x + L - ((k x : ℝ) + 1) * L = x - (k x : ℝ) * L by ring]
      exact hk x
    rw [hlocal (x + L) (k x + 1) hx v, heq x v]
    push_cast
    rw [show x + L - ((k x : ℝ) + 1) * L = x - (k x : ℝ) * L by ring]
  · intro x v
    rw [heq x v]
    exact hn _ _
  · intro x v
    rw [heq x v]
    exact hg _ _
  · exact fun x v => (hde x v).1
  · exact fun x v => (hde x v).2

lemma micro_temperature {U : EulerState} (hU : U.IsPhysical) :
    0 < U.temp := by
  unfold EulerState.temp
  exact div_pos (sub_pos.mpr hU.2) (mul_pos (by norm_num) (pow_pos hU.1 _))

lemma micro_exponents {U : EulerState} (hU : U.IsPhysical)
    {β ϱ : ℝ} (hβ : 0 < β)
    (hβ' : β < min (3 * ϱ / 2) (1 / (4 * U.temp))) :
    0 < 1 / (8 * U.temp) ∧
    2 * (1 / (8 * U.temp)) < 1 / (4 * U.temp) + β ∧
    1 / (4 * U.temp) + β < 1 / (2 * U.temp) := by
  have ht := micro_temperature hU
  have hb := lt_of_lt_of_le hβ' (min_le_right _ _)
  have ha : 2 * (1 / (8 * U.temp)) = 1 / (4 * U.temp) := by
    field_simp
    <;> ring
  have hc : 1 / (2 * U.temp) = 2 * (1 / (4 * U.temp)) := by
    field_simp
    <;> ring
  exact ⟨by positivity, by linarith, by linarith⟩

lemma micro_inverse_weight {q : ℝ} (hq : 0 < q) (u : ℝ) :
    Integrable (fun v : Vel => (weightQ q u v)⁻¹) ∧
    0 < ∫ v : Vel, (weightQ q u v)⁻¹ := by
  let w := fun v : Vel => Real.exp (-(q * ‖v‖ ^ 2))
  have hp : 0 < ∫ v : Vel, (weightQ q u v)⁻¹ := by
    simp only [weightQ, ← Real.exp_neg, sub_eq_add_neg]
    change 0 < ∫ v : Vel, w (v + -(u • e1))
    rw [integral_add_right_eq_self]
    exact micro_gaussian_pos hq
  refine ⟨?_, hp⟩
  by_contra h
  rw [integral_undef h] at hp
  exact lt_irrefl _ hp

lemma micro_maxwellian_integral {U : EulerState} (hU : U.IsPhysical) :
    Integrable (localMaxwellian U) ∧ 0 < ∫ v : Vel, localMaxwellian U v := by
  have ht := micro_temperature hU
  have hρ := hU.1
  let c := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  let q := 1 / (2 * U.temp)
  have hq : 0 < q := by
    dsimp [q]
    positivity
  obtain ⟨hi, hp⟩ := micro_inverse_weight hq U.bulkVel
  have he : localMaxwellian U =
      (fun v : Vel => c * (weightQ q U.bulkVel v)⁻¹) := by
    funext v
    unfold localMaxwellian weightQ
    rw [← Real.exp_neg]
    dsimp [c, q]
    congr 2
    ring
  rw [he]
  refine ⟨hi.const_mul c, ?_⟩
  rw [integral_const_mul]
  exact mul_pos hc hp

lemma micro_mass_calibration {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq : 0 < q) :
    ∃ d > 0, ∃ a > 0, ∃ P ≥ 1,
      ∀ {L : ℝ} {G : ℝ → Vel → ℝ}, 0 < L →
      Measurable (Function.uncurry G) →
      (∀ x v, 0 ≤ G x v) →
      (∀ x v, weightQ q U.bulkVel v * |G x v - localMaxwellian U v| ≤ d) →
      a ≤ L⁻¹ * (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, G x v) ∧
      L⁻¹ * (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, G x v) ≤ P := by
  let μ := localMaxwellian U
  let w := fun v : Vel => (weightQ q U.bulkVel v)⁻¹
  let m := ∫ v : Vel, μ v
  let Z := ∫ v : Vel, w v
  obtain ⟨hμi, hμp⟩ := micro_maxwellian_integral hU
  obtain ⟨hwi, hwp⟩ := micro_inverse_weight hq U.bulkVel
  have hm : 0 < m := hμp
  have hZ : 0 < Z := hwp
  let d := m / (2 * Z)
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hdZ : d * Z = m / 2 := by
    dsimp [d]
    field_simp
  let P := max 1 (m + d * Z)
  have hP : 1 ≤ P := le_max_left _ _
  have hPp : 0 < P := zero_lt_one.trans_le hP
  refine ⟨d, hd, m / 2, by positivity, P, hP, ?_⟩
  intro L G hL hGm hGn hGb
  let I := Set.Icc (-(L / 2)) (L / 2)
  let ρ := fun x : ℝ => ∫ v : Vel, G x v
  have hρm : Measurable ρ :=
    hGm.stronglyMeasurable.integral_prod_right'.measurable
  have hdi : Integrable (fun v => d * w v) := hwi.const_mul d
  have hupper : Integrable (fun v => μ v + d * w v) := hμi.add hdi
  have hlower : Integrable (fun v => μ v - d * w v) := hμi.sub hdi
  have hpoint : ∀ x v, μ v - d * w v ≤ G x v ∧ G x v ≤ μ v + d * w v := by
    intro x v
    have hw : 0 < weightQ q U.bulkVel v := Real.exp_pos _
    have hh : |G x v - μ v| ≤ d * w v := by
      dsimp [w]
      rw [← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
      exact hGb x v
    obtain ⟨h1, h2⟩ := abs_le.mp hh
    constructor <;> linarith
  have hGi : ∀ x, Integrable (G x) := by
    intro x
    have hmeas : Measurable (G x) :=
      hGm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
    apply hupper.mono' hmeas.aestronglyMeasurable
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (hGn x v)]
    exact (hpoint x v).2
  have hρ : ∀ x, m / 2 ≤ ρ x ∧ ρ x ≤ P := by
    intro x
    have h1 := integral_mono hlower (hGi x) (fun v => (hpoint x v).1)
    have h2 := integral_mono (hGi x) hupper (fun v => (hpoint x v).2)
    rw [integral_sub hμi hdi, integral_const_mul] at h1
    rw [integral_add hμi hdi, integral_const_mul] at h2
    change m - d * Z ≤ ρ x at h1
    change ρ x ≤ m + d * Z at h2
    exact ⟨by linarith, h2.trans (le_max_right _ _)⟩
  have hρi : Integrable ρ (volume.restrict I) := by
    apply (integrable_const (μ := volume.restrict I) P).mono'
      hρm.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ ρ x := (by positivity : 0 ≤ m / 2).trans (hρ x).1
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    exact (hρ x).2
  have hconst : ∀ c : ℝ, (∫ _x in I, c) = L * c := by
    intro c
    rw [setIntegral_const, smul_eq_mul]
    simp only [I, measureReal_def, Real.volume_Icc,
      show L / 2 - -(L / 2) = L by ring, ENNReal.toReal_ofReal hL.le]
  have h1 := integral_mono
    (integrable_const (μ := volume.restrict I) (m / 2)) hρi
    (fun x => (hρ x).1)
  have h2 := integral_mono hρi
    (integrable_const (μ := volume.restrict I) P)
    (fun x => (hρ x).2)
  rw [hconst] at h1 h2
  change m / 2 ≤ L⁻¹ * (∫ x in I, ρ x) ∧
    L⁻¹ * (∫ x in I, ρ x) ≤ P
  constructor
  · calc
      m / 2 = L⁻¹ * (L * (m / 2)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
  · calc
      L⁻¹ * (∫ x in I, ρ x) ≤ L⁻¹ * (L * P) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hL.le)
      _ = P := by field_simp

lemma micro_interval_scale (f : ℝ → ℝ) {L t : ℝ}
    (hL : 0 < L) (ht : 0 ≤ t) :
    (∫ s in (0 : ℝ)..t, f (L * s)) =
      L⁻¹ * ∫ s in (0 : ℝ)..L * t, f s := by
  open scoped Pointwise in
    have he : L • Set.Ioc (0 : ℝ) t = Set.Ioc 0 (L * t) := by
      ext x
      rw [mem_smul_set_iff_inv_smul_mem₀ hL.ne', smul_eq_mul, inv_mul_eq_div,
        Set.mem_Ioc, Set.mem_Ioc, div_le_iff₀ hL, mul_comm t L]
      constructor
      · rintro ⟨hx, hx'⟩
        exact ⟨(div_pos_iff_of_pos_right hL).mp hx, hx'⟩
      · rintro ⟨hx, hx'⟩
        exact ⟨div_pos hx hL, hx'⟩
    rw [intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_of_le (mul_nonneg hL.le ht)]
    have h := Measure.setIntegral_comp_smul_of_pos
      (volume : Measure ℝ) f (Set.Ioc (0 : ℝ) t) hL
    simpa only [smul_eq_mul, Module.finrank_self, pow_one, he] using h

lemma micro_period_integral {L : ℝ} (hL : 0 < L)
    (f : ℝ → ℝ) (hm : Measurable f) (hp : Function.Periodic f L) :
    (∫ x in unitCube3, f (L * x 0)) =
      L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2), f x := by
  have hper := hp.intervalIntegral_add_eq 0 (-(L / 2))
  rw [zero_add, show -(L / 2) + L = L / 2 by ring] at hper
  have hs := micro_interval_scale f hL (show (0 : ℝ) ≤ 1 by norm_num)
  rw [mul_one] at hs
  rw [micro_cube_projection (fun x => f (L * x))
    (hm.comp (measurable_const.mul measurable_id))]
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    hs, hper, intervalIntegral.integral_of_le (by linarith : -(L / 2) ≤ L / 2),
    integral_Icc_eq_integral_Ioc]

lemma micro_project_moment {L M : ℝ} (hL : 0 < L)
    {G : ℝ → Vel → ℝ} (hm : Measurable (Function.uncurry G))
    (hp : IsPeriodic1D L G) (w : Vel → ℝ) (hw : Measurable w) :
    (∫ x in unitCube3, ∫ v : Vel, w v * (M⁻¹ * G (L * x 0) v)) =
      M⁻¹ * (L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2),
        ∫ v : Vel, w v * G x v) := by
  let f := fun x => ∫ v : Vel, w v * G x v
  have hfm : Measurable f := by
    have hh : Measurable (fun p : ℝ × Vel => w p.2 * G p.1 p.2) :=
      (hw.comp measurable_snd).mul hm
    exact hh.stronglyMeasurable.integral_prod_right'.measurable
  have hfp : Function.Periodic f L := by
    intro x
    dsimp [f]
    rw [hp x]
  calc
    (∫ x in unitCube3, ∫ v : Vel, w v * (M⁻¹ * G (L * x 0) v)) =
        ∫ x in unitCube3, M⁻¹ * f (L * x 0) := by
      apply integral_congr_ae
      filter_upwards with x
      dsimp [f]
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with v
      ring
    _ = _ := by
      rw [integral_const_mul, micro_period_integral hL f hfm hfp]

lemma micro_rescaled_periodic {L M : ℝ} {G : ℝ → Vel → ℝ}
    (hp : IsPeriodic1D L G) :
    IsPeriodic3D (fun x v => M⁻¹ * G (L * x 0) v) := by
  intro x v k
  have hp' : Function.Periodic G L := hp
  have he := hp'.zsmul (k 0) (L * x 0)
  rw [zsmul_eq_mul] at he
  change M⁻¹ * G (L * (x 0 + (k 0 : ℝ))) v = M⁻¹ * G (L * x 0) v
  rw [mul_add, mul_comm L (k 0 : ℝ), he]

lemma micro_rescaled_deriv {G : ℝ → Vel → ℝ} {M L : ℝ}
    (hM : 0 < M) (hL : 0 < L)
    (hd : ∀ x v, DifferentiableAt ℝ (fun y => G y v) x) (x v : Vel) :
    DifferentiableAt ℝ (fun y : Vel => M⁻¹ * G (L * y 0) v) x ∧
    ‖fderiv ℝ (fun y : Vel => M⁻¹ * G (L * y 0) v) x‖ ≤
      (M⁻¹ * |deriv (fun y => G y v) (L * x 0)|) * L := by
  let P : Vel →L[ℝ] ℝ := L • EuclideanSpace.proj 0
  let f := fun y => M⁻¹ * G y v
  have hP : ‖P‖ ≤ L := by
    apply P.opNorm_le_bound hL.le
    intro y
    change ‖L * y 0‖ ≤ L * ‖y‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le y 0) hL.le
  have hf : HasDerivAt f (M⁻¹ * deriv (fun y => G y v) (L * x 0)) (P x) :=
    (hd (L * x 0) v).hasDerivAt.const_mul M⁻¹
  change DifferentiableAt ℝ (f ∘ P) x ∧ ‖fderiv ℝ (f ∘ P) x‖ ≤ _
  refine ⟨hf.differentiableAt.comp x P.differentiableAt, ?_⟩
  rw [fderiv_comp x hf.differentiableAt P.differentiableAt, P.fderiv]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  apply (mul_le_mul_of_nonneg_left hP (norm_nonneg _)).trans
  rw [← norm_deriv_eq_norm_fderiv, hf.deriv, Real.norm_eq_abs, abs_mul,
    abs_of_pos (inv_pos.mpr hM)]

lemma micro_swap_ae {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P : X → Y → Prop} (hm : MeasurableSet {p : X × Y | P p.1 p.2})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P x y) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P x y := by
  have hp : ∀ᵐ p ∂μ.prod ν, P p.1 p.2 :=
    (Measure.ae_prod_iff_ae_ae hm).mpr h
  have hs : MeasurePreserving (Prod.swap : Y × X → X × Y)
      (ν.prod μ) (μ.prod ν) := by
    exact ⟨measurable_swap, Measure.prod_swap⟩
  exact Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae hp)

open MeasureTheory.Measure in
lemma micro_prod_invariant {X Y : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasureSpace X] [MeasureSpace Y]
    [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [IsAddLeftInvariant (volume : Measure X)]
    [IsAddLeftInvariant (volume : Measure Y)] :
    IsAddLeftInvariant (volume : Measure (X × Y)) := by
  change IsAddLeftInvariant ((volume : Measure X).prod (volume : Measure Y))
  first
  | infer_instance
  | constructor
    intro a
    have hx := measurePreserving_add_left (volume : Measure X) a.1
    have hy := measurePreserving_add_left (volume : Measure Y) a.2
    change Measure.map
      (Prod.map (fun x : X => a.1 + x) (fun y : Y => a.2 + y))
      ((volume : Measure X).prod (volume : Measure Y)) =
        (volume : Measure X).prod (volume : Measure Y)
    first
    | exact (hx.prod hy).map_eq
    | exact (hx.prodMap hy).map_eq
    | rw [← Measure.map_prod_map hx.measurable hy.measurable,
        hx.map_eq, hy.map_eq]

lemma micro_real_vel_ne_zero :
    NeZero (volume : Measure (ℝ × Vel)) := by
  constructor
  intro hz
  have hp : 0 < volume ((Set.univ : Set ℝ) ×ˢ (Set.univ : Set Vel)) := by
    change 0 < ((volume : Measure ℝ).prod (volume : Measure Vel))
      (Set.univ ×ˢ Set.univ)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos
      (isOpen_univ.measure_pos (volume : Measure ℝ) Set.univ_nonempty).ne'
      (isOpen_univ.measure_pos (volume : Measure Vel) Set.univ_nonempty).ne'
  rw [hz] at hp
  simp at hp

attribute [local instance] micro_prod_invariant micro_real_vel_ne_zero

open MeasureTheory.Measure in
lemma micro_affine_ae {X Y : Type}
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasureSpace X] [MeasureSpace Y]
    [BorelSpace X] [BorelSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [SigmaFinite (volume : Measure X)] [SigmaFinite (volume : Measure Y)]
    [IsAddLeftInvariant (volume : Measure X)]
    [IsAddLeftInvariant (volume : Measure Y)]
    [NeZero (volume : Measure Y)]
    {f : X → Y} (hm : Measurable f)
    (hs : ∀ y : Y, ∃ a : X, ∀ x : X, f (a + x) = f x + y)
    {P : Y → Prop} (h : ∀ᵐ y, P y) :
    ∀ᵐ x, P (f x) := by
  let A := toMeasurable volume {y | ¬ P y}
  have hA : MeasurableSet A := measurableSet_toMeasurable _ _
  have hnull : volume A = 0 := by
    dsimp [A]
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have ha : ∀ᵐ y, y ∉ A := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hnull
  have hxy : ∀ᵐ x : X, ∀ᵐ y : Y, f x + y ∉ A := by
    filter_upwards with x
    have hp : MeasurePreserving (fun y : Y => f x + y) volume volume := by
      first
      | exact measurePreserving_add_left volume (f x)
      | exact measurePreserving_add_left (f x) volume
    exact hp.quasiMeasurePreserving.ae ha
  have hyx : ∀ᵐ y : Y, ∀ᵐ x : X, f x + y ∉ A :=
    micro_swap_ae (P := fun x y => f x + y ∉ A)
      (((hm.comp measurable_fst).add measurable_snd) hA).compl hxy
  obtain ⟨y, hy⟩ := hyx.exists
  obtain ⟨a, ha'⟩ := hs (-y)
  have hp : MeasurePreserving (fun x : X => a + x) volume volume := by
    first
    | exact measurePreserving_add_left volume a
    | exact measurePreserving_add_left a volume
  filter_upwards [hp.quasiMeasurePreserving.ae hy] with x hx
  change f (a + x) + y ∉ A at hx
  rw [ha', neg_add_cancel_right] at hx
  by_contra hbad
  exact hx (subset_toMeasurable volume {z | ¬ P z} hbad)

lemma micro_characteristic_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p, P p) (a : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - a * p.2 0, p.2) := by
  apply micro_affine_ae (f := fun p : ℝ × Vel => (p.1 - a * p.2 0, p.2))
    (by fun_prop) _ h
  intro y
  refine ⟨(y.1 + a * y.2 0, y.2), ?_⟩
  intro p
  apply Prod.ext
  · change y.1 + a * y.2 0 + p.1 - a * (y.2 0 + p.2 0) =
      p.1 - a * p.2 0 + y.1
    ring
  · exact add_comm _ _

lemma micro_lift_ae {L : ℝ} (hL : 0 < L)
    {P : ℝ × Vel → Prop} (h : ∀ᵐ p, P p) :
    ∀ᵐ p : Vel × Vel, P (L * p.1 0, p.2) := by
  apply micro_affine_ae (f := fun p : Vel × Vel => (L * p.1 0, p.2))
    (by fun_prop) _ h
  intro y
  refine ⟨(WithLp.toLp 2 (fun _ : Fin 3 => y.1 / L), y.2), ?_⟩
  intro p
  apply Prod.ext
  · change L * (y.1 / L + p.1 0) = L * p.1 0 + y.1
    field_simp
    <;> ring
  · exact add_comm _ _

lemma micro_surface_finite_bridge :
    IsFiniteMeasure (sphereSurfaceMeasure 3) :=
  instIsFiniteMeasureSphereSurfaceMeasure 3

lemma micro_collision_ae {f g : ℝ → Vel → ℝ}
    (hf : Measurable (Function.uncurry f))
    (hg : Measurable (Function.uncurry g))
    (he : ∀ᵐ p : ℝ × Vel, f p.1 p.2 = g p.1 p.2) :
    ∀ᵐ p : ℝ × Vel, boltzmannQ (f p.1) (f p.1) p.2 =
      boltzmannQ (g p.1) (g p.1) p.2 := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure 3) := micro_surface_finite_bridge
  letI hbaseInv : Measure.IsAddLeftInvariant (volume : Measure (ℝ × Vel)) :=
    micro_prod_invariant (X := ℝ) (Y := Vel)
  letI hprodInv : Measure.IsAddLeftInvariant
      (volume : Measure ((ℝ × Vel) × Vel)) :=
    micro_prod_invariant (X := ℝ × Vel) (Y := Vel)
  let X := (ℝ × Vel) × Vel
  let P := fun p : ℝ × Vel => f p.1 p.2 = g p.1 p.2
  have hP : MeasurableSet {p | P p} := measurableSet_eq_fun hf hg
  let post := fun (σ : Vel) (p : (ℝ × Vel) × Vel) =>
    (p.1.1, elasticPostVel p.1.2 p.2 σ)
  let star := fun (σ : Vel) (p : (ℝ × Vel) × Vel) =>
    (p.1.1, elasticPostVelStar p.1.2 p.2 σ)
  have hpost : Measurable (fun p : Vel × ((ℝ × Vel) × Vel) =>
      post p.1 p.2) := by
    dsimp [post, elasticPostVel]
    fun_prop
  have hstar : Measurable (fun p : Vel × ((ℝ × Vel) × Vel) =>
      star p.1 p.2) := by
    dsimp [star, elasticPostVelStar]
    fun_prop
  have hp : ∀ᵐ σ ∂sphereSurfaceMeasure 3, ∀ᵐ p : (ℝ × Vel) × Vel,
      P (post σ p) ∧ P (star σ p) := by
    filter_upwards with σ
    have hm : Measurable (fun p : (ℝ × Vel) × Vel => (σ, p)) := by fun_prop
    refine Filter.Eventually.and ?_ ?_
    · apply micro_affine_ae (f := post σ) (hpost.comp hm) _ he
      intro y
      refine ⟨((y.1, y.2), y.2), ?_⟩
      intro p
      apply Prod.ext
      · exact add_comm _ _
      · change elasticPostVel (y.2 + p.1.2) (y.2 + p.2) σ =
          elasticPostVel p.1.2 p.2 σ + y.2
        unfold elasticPostVel
        rw [add_sub_add_left_eq_sub]
        abel
    · apply micro_affine_ae (f := star σ) (hstar.comp hm) _ he
      intro y
      refine ⟨((y.1, y.2), y.2), ?_⟩
      intro p
      apply Prod.ext
      · exact add_comm _ _
      · change elasticPostVelStar (y.2 + p.1.2) (y.2 + p.2) σ =
          elasticPostVelStar p.1.2 p.2 σ + y.2
        unfold elasticPostVelStar
        rw [add_sub_add_left_eq_sub]
        abel
  have hs : ∀ᵐ p : (ℝ × Vel) × Vel, ∀ᵐ σ ∂sphereSurfaceMeasure 3,
      P (post σ p) ∧ P (star σ p) :=
    micro_swap_ae (P := fun σ p => P (post σ p) ∧ P (star σ p))
      ((hpost hP).inter (hstar hP)) hp
  have hsecond : ∀ᵐ p : (ℝ × Vel) × Vel, P (p.1.1, p.2) := by
    apply micro_affine_ae (f := fun p : (ℝ × Vel) × Vel => (p.1.1, p.2))
      (by fun_prop) _ he
    intro y
    refine ⟨((y.1, 0), y.2), ?_⟩
    intro p
    exact Prod.ext (add_comm _ _) (add_comm _ _)
  have hprod : ∀ᵐ p ∂((volume : Measure (ℝ × Vel)).prod (volume : Measure Vel)),
      P (p.1.1, p.2) ∧ (∀ᵐ σ ∂sphereSurfaceMeasure 3,
        P (post σ p) ∧ P (star σ p)) := hsecond.and hs
  filter_upwards [he, Measure.ae_ae_of_ae_prod hprod] with p hp hp'
  unfold boltzmannQ
  congr 1
  apply integral_congr_ae
  filter_upwards [hp'] with w hw
  apply integral_congr_ae
  filter_upwards [hw.2] with σ hσ
  have hw' : f p.1 w = g p.1 w := hw.1
  have h1 : f p.1 (elasticPostVel p.2 w σ) =
      g p.1 (elasticPostVel p.2 w σ) := hσ.1
  have h2 : f p.1 (elasticPostVelStar p.2 w σ) =
      g p.1 (elasticPostVelStar p.2 w σ) := hσ.2
  rw [hp, hw', h1, h2]

lemma micro_Q_meas {X : Type} [MeasurableSpace X]
    {f : X → Vel → ℝ} {v : X → Vel}
    (hf : Measurable (Function.uncurry f)) (hv : Measurable v) :
    Measurable (fun x => boltzmannQ (f x) (f x) (v x)) := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure 3) := micro_surface_finite_bridge
  let H := fun (p : (X × Vel) × Vel) =>
    |inner ℝ (v p.1.1 - p.1.2) p.2| *
      (f p.1.1 (elasticPostVel (v p.1.1) p.1.2 p.2) *
        f p.1.1 (elasticPostVelStar (v p.1.1) p.1.2 p.2) +
       f p.1.1 (elasticPostVel (v p.1.1) p.1.2 p.2) *
        f p.1.1 (elasticPostVelStar (v p.1.1) p.1.2 p.2) -
       f p.1.1 (v p.1.1) * f p.1.1 p.1.2 -
       f p.1.1 (v p.1.1) * f p.1.1 p.1.2)
  have h1 : Measurable (fun p : (X × Vel) × Vel =>
      (p.1.1, elasticPostVel (v p.1.1) p.1.2 p.2)) := by
    unfold elasticPostVel
    fun_prop
  have h2 : Measurable (fun p : (X × Vel) × Vel =>
      (p.1.1, elasticPostVelStar (v p.1.1) p.1.2 p.2)) := by
    unfold elasticPostVelStar
    fun_prop
  have h3 : Measurable (fun p : (X × Vel) × Vel => (p.1.1, v p.1.1)) := by
    fun_prop
  have h4 : Measurable (fun p : (X × Vel) × Vel => p.1) := measurable_fst
  have h5 : Measurable (fun p : (X × Vel) × Vel =>
      |inner ℝ (v p.1.1 - p.1.2) p.2|) := by fun_prop
  have ha := (hf.comp h1).mul (hf.comp h2)
  have hb := (hf.comp h3).mul (hf.comp h4)
  have hH : Measurable H := h5.mul (((ha.add ha).sub hb).sub hb)
  have hi : Measurable (fun p : X × Vel =>
      ∫ σ, H (p, σ) ∂sphereSurfaceMeasure 3) :=
    hH.stronglyMeasurable.integral_prod_right'.measurable
  exact measurable_const.mul hi.stronglyMeasurable.integral_prod_right'.measurable

lemma micro_clean_signed {ε T : ℝ}
    {F F' : ℝ → ℝ → Vel → ℝ}
    (hFm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hF'm : Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2))
    (hsol : IsSignedIntegralSolOn ε 0 T F)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2) :
    IsSignedIntegralSolOn ε 0 T F' := by
  intro t ht
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, ht.1.trans ht.2⟩
  let Q := fun (G : ℝ → ℝ → Vel → ℝ) (s : ℝ) (p : ℝ × Vel) =>
    boltzmannQ (G s (p.1 - (t - s) * p.2 0))
      (G s (p.1 - (t - s) * p.2 0)) p.2
  have hqm : ∀ G : ℝ → ℝ → Vel → ℝ,
      Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) →
      Measurable (Function.uncurry (Q G)) := by
    intro G hG
    have hmap : Measurable (fun p : (ℝ × ℝ × Vel) × Vel =>
        (p.1.1, p.1.2.1 - (t - p.1.1) * p.1.2.2 0, p.2)) := by fun_prop
    exact micro_Q_meas
      (f := fun p : ℝ × ℝ × Vel => G p.1 (p.2.1 - (t - p.1) * p.2.2 0))
      (v := fun p => p.2.2) (hG.comp hmap) (by fun_prop)
  have hq : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), ∀ᵐ p : ℝ × Vel,
      Q F' s p = Q F s p := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs' : s ∈ Set.Icc 0 T := ⟨hs.1.le, hs.2.trans ht.2⟩
    have hmap : Measurable (fun p : ℝ × Vel => (s, p)) := by fun_prop
    have hh := micro_collision_ae (f := F' s) (g := F s)
      (hF'm.comp hmap) (hFm.comp hmap) (heq s hs')
    exact micro_characteristic_ae hh (t - s)
  have hq' : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      Q F' s p = Q F s p :=
    micro_swap_ae (P := fun s p => Q F' s p = Q F s p)
      (measurableSet_eq_fun (hqm F' hF'm) (hqm F hFm)) hq
  filter_upwards [heq t ht, hsol t ht,
    micro_characteristic_ae (heq 0 ht0) (t - 0), hq'] with p hp hs hi hq''
  have he : (∫ s in (0 : ℝ)..t, Q F' s p) = ∫ s in (0 : ℝ)..t, Q F s p := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
    exact integral_congr_ae hq''
  change F' t p.1 p.2 = F' 0 (p.1 - (t - 0) * p.2 0) p.2 +
    ε⁻¹ * ∫ s in (0 : ℝ)..t, Q F' s p
  change F' 0 (p.1 - (t - 0) * p.2 0) p.2 =
    F 0 (p.1 - (t - 0) * p.2 0) p.2 at hi
  rw [hp, hi, he]
  exact hs

lemma micro_Q_scale (f : Vel → ℝ) (v : Vel) (c : ℝ) :
    boltzmannQ_DHM (fun w => c * f w) v = c ^ 2 * boltzmannQ_DHM f v := by
  unfold boltzmannQ_DHM
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with σ
  ring

lemma micro_Q_match {f : Vel → ℝ} {C : ℝ}
    (hm : Measurable f) (hb : ∀ v, |f v| ≤ C) (v : Vel) :
    boltzmannQ f f v = boltzmannQ_DHM f v := by
  letI : IsFiniteMeasure (sphereSurfaceMeasure 3) := micro_surface_finite_bridge
  apply boltzmannQ_eq_DHM
  intro w
  have hpost : Measurable (fun σ => elasticPostVel v w σ) := by
    unfold elasticPostVel
    fun_prop
  have hstar : Measurable (fun σ => elasticPostVelStar v w σ) := by
    unfold elasticPostVelStar
    fun_prop
  have hmeas : Measurable (fun σ : Vel => |inner ℝ (v - w) σ| *
      (f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ) - f v * f w)) :=
    (show Measurable (fun σ : Vel => |inner ℝ (v - w) σ|) by fun_prop).mul
      (((hm.comp hpost).mul (hm.comp hstar)).sub measurable_const)
  have hC : 0 ≤ C := (abs_nonneg _).trans (hb v)
  have hprod : ∀ a b, |f a * f b| ≤ C ^ 2 := by
    intro a b
    rw [abs_mul, sq]
    exact mul_le_mul (hb a) (hb b) (abs_nonneg _) hC
  apply (integrable_const (μ := sphereSurfaceMeasure 3)
    (‖v - w‖ * (C ^ 2 + C ^ 2))).mono' hmeas.aestronglyMeasurable
  filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
  rw [Real.norm_eq_abs, abs_mul, abs_abs]
  have hi : |inner ℝ (v - w) σ| ≤ ‖v - w‖ := by
    simpa only [hσ, mul_one] using abs_real_inner_le_norm (v - w) σ
  apply mul_le_mul hi _ (abs_nonneg _) (norm_nonneg _)
  exact (abs_sub _ _).trans (add_le_add (hprod _ _) (hprod _ _))

lemma micro_clean_dynamics {L ε T M C : ℝ}
    {G : ℝ → Vel → ℝ} {F F' : ℝ → ℝ → Vel → ℝ}
    (hL : 0 < L) (he : 0 < ε) (hT : 0 < T) (hM : 0 < M)
    (hFm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hF'm : Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2))
    (hsol : IsSignedIntegralSolOn ε 0 T F)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2)
    (hi : ∀ x v, F' 0 x v = G x v)
    (hb : ∀ t ∈ Set.Icc 0 T, ∀ x v, |F' t x v| ≤ C) :
    IsSignedIntegralSolOn ε 0 T F' ∧
    (∀ t ∈ Set.Icc 0 (T / L), ∀ᵐ p : Vel × Vel,
      rescaledBoltzmann L M F' t p.1 p.2 =
        M⁻¹ * G (L * (p.1 - t • p.2) 0) p.2 +
        (M * L / ε) * ∫ s in (0 : ℝ)..t,
          boltzmannQ_DHM (rescaledBoltzmann L M F' s (p.1 - (t - s) • p.2)) p.2) := by
  have hs := micro_clean_signed hFm hF'm hsol heq
  refine ⟨hs, ?_⟩
  intro t ht
  have htime : L * t ∈ Set.Icc 0 T := by
    refine ⟨mul_nonneg hL.le ht.1, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hL).mp ht.2
  filter_upwards [micro_lift_ae hL (hs (L * t) htime)] with p hp
  let x := p.1
  let v := p.2
  let f := fun s : ℝ => F' s (L * x 0 - (L * t - s) * v 0)
  let q := fun s : ℝ => boltzmannQ (f s) (f s) v
  have hinit : F' (L * t) (L * x 0) v =
      G (L * (x - t • v) 0) v + ε⁻¹ * ∫ s in (0 : ℝ)..L * t, q s := by
    change F' (L * t) (L * x 0) v =
      F' 0 (L * x 0 - (L * t - 0) * v 0) v +
        ε⁻¹ * ∫ s in (0 : ℝ)..L * t, q s at hp
    rw [hi, sub_zero] at hp
    have hx : L * (x - t • v) 0 = L * x 0 - L * t * v 0 := by
      change L * (x 0 - t * v 0) = _
      ring
    rw [hx]
    exact hp
  have hq : ∀ s ∈ Set.Ioc 0 t,
      boltzmannQ_DHM (rescaledBoltzmann L M F' s (x - (t - s) • v)) v =
        M⁻¹ ^ 2 * q (L * s) := by
    intro s hst
    have hsT : L * s ∈ Set.Icc 0 T :=
      ⟨mul_nonneg hL.le hst.1.le,
        (mul_le_mul_of_nonneg_left hst.2 hL.le).trans htime.2⟩
    have hx : L * (x - (t - s) • v) 0 =
        L * x 0 - (L * t - L * s) * v 0 := by
      change L * (x 0 - (t - s) * v 0) = _
      ring
    have hfm : Measurable (f (L * s)) := by
      exact hF'm.comp (show Measurable (fun w : Vel =>
        (L * s, L * x 0 - (L * t - L * s) * v 0, w)) by fun_prop)
    have hmatch := micro_Q_match hfm (fun w => hb _ hsT _ w) v
    have he : rescaledBoltzmann L M F' s (x - (t - s) • v) =
        (fun w => M⁻¹ * f (L * s) w) := by
      funext w
      unfold rescaledBoltzmann
      rw [hx]
    rw [he, micro_Q_scale, ← hmatch]
  have hint : (∫ s in (0 : ℝ)..t,
      boltzmannQ_DHM (rescaledBoltzmann L M F' s (x - (t - s) • v)) v) =
      M⁻¹ ^ 2 * (L⁻¹ * ∫ s in (0 : ℝ)..L * t, q s) := by
    rw [← micro_interval_scale q hL ht.1,
      intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hst
    exact hq s hst
  change M⁻¹ * F' (L * t) (L * x 0) v =
    M⁻¹ * G (L * (x - t • v) 0) v +
      (M * L / ε) * ∫ s in (0 : ℝ)..t,
        boltzmannQ_DHM (rescaledBoltzmann L M F' s (x - (t - s) • v)) v
  rw [hinit, hint]
  field_simp
  <;> ring

lemma micro_rescale_solution {U : EulerState} (hU : U.IsPhysical)
    {q b B J a : ℝ} (hb : 0 < b) (hbq : 2 * b < q)
    (hq : q < 1 / (2 * U.temp)) (hB : 0 < B) (hJ : 0 < J) (ha : 0 < a) :
    ∃ N ≥ 1, ∀ {L ε ℓ T M d : ℝ}
      {G : ℝ → Vel → ℝ} {F : ℝ → ℝ → Vel → ℝ},
      1 ≤ L → 0 < ε → 0 < ℓ → ℓ ≤ 1 → 0 < T → a ≤ M → d ≤ B →
      M = L⁻¹ * (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, G x v) →
      MicroTrace U q L ℓ J d G → MicroFlow U q B L ε T G F →
      ∃ F' : ℝ → ℝ → Vel → ℝ,
        MicroFlow U q B L ε T G F' ∧
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2) ∧
        (∀ t x v, weightQ q U.bulkVel v * |F' t x v - localMaxwellian U v| ≤ B) ∧
        MicroDensity (fun x v => M⁻¹ * G (L * x 0) v)
          (rescaledBoltzmann L M F') (T / L) b N (N * L / ℓ) (M * L / ε) := by
  let μ := localMaxwellian U
  let w := weightQ q U.bulkVel
  let E := fun v : Vel => Real.exp (2 * b * ‖v‖ ^ 2)
  let m := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have ht := micro_temperature hU
  have hρ := hU.1
  have hm : 0 < m := by
    dsimp [m]
    positivity
  have hq0 : 0 < q := by linarith
  obtain ⟨c, hc, c', hc', hw⟩ := weightQ_equiv_unshifted
    (ubar := U.bulkVel) (show 0 < 2 * b by positivity) hbq hq
  have hw1 : ∀ v, 1 ≤ w v := fun v =>
    Real.one_le_exp_iff.mpr (mul_nonneg hq0.le (sq_nonneg _))
  have hwμ : ∀ v, w v * μ v ≤ m := by
    intro v
    let r := ‖v - U.bulkVel • e1‖ ^ 2
    have hr : 0 ≤ r := sq_nonneg _
    have hex : q * r + -r / (2 * U.temp) ≤ 0 := by
      have hh := mul_le_mul_of_nonneg_right hq.le hr
      rw [show 1 / (2 * U.temp) * r = r / (2 * U.temp) by ring] at hh
      rw [neg_div, ← sub_eq_add_neg]
      exact sub_nonpos.mpr hh
    change Real.exp (q * r) * (m * Real.exp (-r / (2 * U.temp))) ≤ m
    rw [mul_left_comm, ← Real.exp_add]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.exp_le_one_iff.mpr hex) hm.le
  let C := m + B
  have hC : 0 < C := add_pos hm hB
  let N := max 1 ((C + J) / (c * a))
  have hN : 1 ≤ N := le_max_left _ _
  have hNp : 0 < N := zero_lt_one.trans_le hN
  have hNc : C + J ≤ N * (c * a) :=
    (div_le_iff₀ (mul_pos hc ha)).mp (le_max_right _ _)
  refine ⟨N, hN, ?_⟩
  intro L ε ℓ T M d G F hL he hl hl1 hT haM hd hmass hG hF
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hM : 0 < M := ha.trans_le haM
  have hfactor : ∀ (v : Vel) (z k : ℝ), 0 ≤ z → 0 ≤ k →
      w v * z ≤ (C + J) * k → E v * (M⁻¹ * z) ≤ N * k := by
    intro v z k hz hk hbound
    apply le_of_mul_le_mul_left _ (mul_pos hc hM)
    calc
      c * M * (E v * (M⁻¹ * z)) = c * E v * z := by field_simp
      _ ≤ w v * z := mul_le_mul_of_nonneg_right (hw v).1 hz
      _ ≤ (C + J) * k := hbound
      _ ≤ N * (c * a) * k := mul_le_mul_of_nonneg_right hNc hk
      _ ≤ N * (c * M) * k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haM hc.le) hNp.le) hk
      _ = c * M * (N * k) := by ring
  let good := fun (t x : ℝ) (v : Vel) =>
    t ≠ 0 ∧ 0 ≤ F t x v ∧ w v * |F t x v - μ v| ≤ B
  let F' := fun t x v => if good t x v then F t x v else G x v
  have hinit : ∀ x v, F' 0 x v = G x v := by
    intro x v
    simp [F', good]
  have hgood : ∀ t x v, 0 ≤ F' t x v ∧ w v * |F' t x v - μ v| ≤ B := by
    intro t x v
    dsimp [F']
    split
    · next h => exact h.2
    · exact ⟨hG.nn x v, (hG.bound x v).trans hd⟩
  have hbound : ∀ t x v, w v * F' t x v ≤ C := by
    intro t x v
    have hw0 : 0 ≤ w v := zero_le_one.trans (hw1 v)
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (F' t x v - μ v)) hw0
    have hb' := hh.trans (hgood t x v).2
    rw [mul_sub] at hb'
    dsimp [C]
    linarith [hwμ v]
  have habs : ∀ t x v, |F' t x v| ≤ C := by
    intro t x v
    rw [abs_of_nonneg (hgood t x v).1]
    exact (show F' t x v ≤ w v * F' t x v by
      simpa using mul_le_mul_of_nonneg_right (hw1 v) (hgood t x v).1).trans
        (hbound t x v)
  have hmeas : Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) := by
    have hwm : Measurable w := by
      change Measurable (fun v : Vel => Real.exp (q * ‖v - U.bulkVel • e1‖ ^ 2))
      fun_prop
    have hμm : Measurable μ := micro_maxwellian_meas U
    have hvm : Measurable (fun p : ℝ × ℝ × Vel => p.2.2) := by fun_prop
    have hgm : MeasurableSet {p : ℝ × ℝ × Vel | good p.1 p.2.1 p.2.2} := by
      have h0 : MeasurableSet {p : ℝ × ℝ × Vel | p.1 ≠ 0} :=
        (measurable_fst (measurableSet_singleton (0 : ℝ))).compl
      exact h0.inter ((measurableSet_le measurable_const hF.meas).inter
        (measurableSet_le ((hwm.comp hvm).mul
          (hF.meas.sub (hμm.comp hvm)).abs) measurable_const))
    exact Measurable.ite hgm hF.meas (hG.meas.comp measurable_snd)
  have hper : IsSpatiallyPeriodic L F' := by
    intro t x v
    dsimp [F', good]
    rw [hF.per t x v, hG.per x]
  have heq : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
      F' t p.1 p.2 = F t p.1 p.2 := by
    intro t htt
    by_cases ht0 : t = 0
    · subst t
      filter_upwards [hF.init] with p hp
      exact (hinit p.1 p.2).trans hp.symm
    · filter_upwards [hF.mild.1 t htt, hF.bound t htt] with p hn hb'
      exact if_pos (show good t p.1 p.2 from ⟨ht0, hn, hb'⟩)
  have hmoment : ∀ t ∈ Set.Icc 0 T, ∀ f : Vel → ℝ,
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, f v * F' t x v) =
      (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, f v * F t x v) := by
    intro t htt f
    have hprod : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Vel)),
        F' t p.1 p.2 = F t p.1 p.2 := heq t htt
    have hh := Measure.ae_ae_of_ae_prod hprod
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hh] with x hx
    apply integral_congr_ae
    filter_upwards [hx] with v hv
    rw [hv]
  obtain ⟨hsol, hres⟩ := micro_clean_dynamics (G := G) (F := F) (F' := F')
    hLp he hT hM hF.meas hmeas hF.mild.2 heq hinit
    (fun t _ x v => habs t x v)
  have hflow : MicroFlow U q B L ε T G F' := by
    refine ⟨hmeas, hper, ⟨?_, hsol⟩, Eventually.of_forall fun p => hinit p.1 p.2,
      ?_, ?_, ?_⟩
    · exact fun t _ => Eventually.of_forall fun p => (hgood t p.1 p.2).1
    · exact fun t _ => Eventually.of_forall fun p => (hgood t p.1 p.2).2
    · intro t htt
      have hh := hmoment t htt (fun _ => 1)
      simp only [one_mul] at hh
      exact hh.trans (hF.mass t htt)
    · intro t htt
      exact (hmoment t htt (fun v => ‖v‖ ^ 2)).trans (hF.energy t htt)
  have htime : ∀ t ∈ Set.Icc 0 (T / L), L * t ∈ Set.Icc 0 T := by
    intro t htt
    refine ⟨mul_nonneg hLp.le htt.1, ?_⟩
    rw [mul_comm]
    exact (le_div_iff₀ hLp).mp htt.2
  have hslice : ∀ t, Measurable (Function.uncurry (F' t)) := by
    intro t
    exact hmeas.comp (show Measurable (fun p : ℝ × Vel => (t, p)) by fun_prop)
  have hperiod : ∀ t, IsPeriodic1D L (F' t) := by
    intro t x
    funext v
    exact hper t x v
  have hproj : ∀ t (f : Vel → ℝ), Measurable f →
      (∫ x in unitCube3, ∫ v : Vel, f v * rescaledBoltzmann L M F' t x v) =
        M⁻¹ * (L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2),
          ∫ v : Vel, f v * F' (L * t) x v) := by
    intro t f hf
    exact micro_project_moment hLp (hslice (L * t)) (hperiod (L * t)) f hf
  have hproj0 : ∀ f : Vel → ℝ, Measurable f →
      (∫ x in unitCube3, ∫ v : Vel, f v * (M⁻¹ * G (L * x 0) v)) =
        M⁻¹ * (L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2),
          ∫ v : Vel, f v * G x v) := by
    intro f hf
    exact micro_project_moment hLp hG.meas hG.per f hf
  have h0 := hproj0 (fun _ => 1) measurable_const
  simp only [one_mul] at h0
  refine ⟨F', hflow, heq, fun t x v => (hgood t x v).2, ?_⟩
  constructor
  · have hmap : Measurable (fun p : ℝ × Vel × Vel =>
        (L * p.1, L * p.2.1 0, p.2.2)) := by fun_prop
    exact measurable_const.mul (hmeas.comp hmap)
  · have hmap : Measurable (fun p : Vel × Vel => (L * p.1 0, p.2)) := by fun_prop
    exact measurable_const.mul (hG.meas.comp hmap)
  · intro t htt
    exact micro_rescaled_periodic (M := M) (hperiod (L * t))
  · intro t htt x v
    exact mul_nonneg (inv_nonneg.mpr hM.le) (hgood _ _ _).1
  · intro x v
    simp only [rescaledBoltzmann, mul_zero, hinit]
  · exact hres
  · rw [h0, ← hmass, inv_mul_cancel₀ hM.ne']
  · intro x v
    exact (micro_rescaled_deriv hM hLp hG.diff x v).1
  · intro t htt x v
    have hfac := hfactor v (F' (L * t) (L * x 0) v) 1
      (hgood _ _ _).1 zero_le_one
      (by rw [mul_one]; exact (hbound _ _ _).trans (le_add_of_nonneg_right hJ.le))
    rw [mul_one] at hfac
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hfac
  · intro x v
    have hder := (micro_rescaled_deriv hM hLp hG.diff x v).2
    have hfac := hfactor v |deriv (fun y => G y v) (L * x 0)| ℓ⁻¹
      (abs_nonneg _) (inv_nonneg.mpr hl.le)
      ((hG.grad _ _).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC.le) (inv_nonneg.mpr hl.le)))
    calc
      Real.exp (2 * b * ‖v‖ ^ 2) *
          ‖fderiv ℝ (fun y : Vel => M⁻¹ * G (L * y 0) v) x‖ ≤
          E v * ((M⁻¹ * |deriv (fun y => G y v) (L * x 0)|) * L) :=
        mul_le_mul_of_nonneg_left hder (Real.exp_pos _).le
      _ ≤ N * L / ℓ := by
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hfac hLp.le).trans_eq (by ring)
  · intro t htt
    have hh := hproj t (fun _ => 1) measurable_const
    simp only [one_mul] at hh
    rw [hh, h0, hflow.mass _ (htime t htt)]
  · intro t htt
    have hw2 : Measurable (fun v : Vel => ‖v‖ ^ 2) := by fun_prop
    rw [hproj t _ hw2, hproj0 _ hw2, hflow.energy _ (htime t htt)]

def MicroResult {Ω : Type u} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (F : ℝ → ℝ → Vel → ℝ) (L T θ Cm Ce : ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
    (∫ z : Fin s → Vel × Vel,
      (if ∀ i, (z i).1 ∈ unitCube3 then
        |D.corrFn s (t / L) z -
          (if z ∈ hardSphereDomain s D.εHS
           then ∏ i : Fin s, rescaledBoltzmann L D.Mbar F (t / L) (z i).1 (z i).2 else 0)|
       else 0)) ≤ D.εHS ^ θ) ∧
  (∀ t ∈ Set.Icc 0 T,
    (∫ x in unitCube3, ∫ v : Vel,
      (1 + ‖v‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => (x, v)) -
        rescaledBoltzmann L D.Mbar F (t / L) x v|) ≤ Cm * |Real.log D.εHS| * D.εHS ^ θ) ∧
  MicroEmpirical D (rescaledBoltzmann L D.Mbar F) L T θ Ce

lemma micro_bridge_uniform (_Ω : Type u) {U : EulerState} (hU : U.IsPhysical)
    {q b B J : ℝ} (hb : 0 < b) (hbq : 2 * b < q)
    (hq : q < 1 / (2 * U.temp)) (hB : 0 < B) (hJ : 0 < J) :
    ∃ d0 > 0, ∃ K0 > 0, ∃ Cm > 0, ∃ Ce > 0,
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
          0 < D.Mbar ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = F t p.1 p.2) ∧
          (∀ t x v, weightQ q U.bulkVel v * |F' t x v - localMaxwellian U v| ≤ B) ∧
          MicroResult D F' L T dhm.θ Cm Ce := by
  have hqp : 0 < q := by linarith
  obtain ⟨d, hd, a, ha, P, hP, hcal⟩ := micro_mass_calibration hU hqp
  obtain ⟨N, hN, hlift⟩ := micro_rescale_solution hU hb hbq hq hB hJ ha
  have hNp : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hPp : 0 < P := lt_of_lt_of_le zero_lt_one hP
  obtain ⟨Cm, hCm, Ce, hCe, hmom⟩ := micro_uniform_moments.{u} hb hNp ha hPp
  refine ⟨min d B, lt_min hd hB, P * N, mul_pos hPp hNp, Cm, hCm, Ce, hCe, ?_⟩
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
  have hαa : a ≤ D.α := by
    rw [hα]
    exact micro_alpha_lower ha hMa hL he he1
  have hSp : 0 < S := by rw [hS]; exact div_pos hT hLp
  obtain ⟨F', hF', hF'eq, hF'pt, hn'⟩ :=
    hlift hL he hl hl1 hT hMa hdB hM hG hF
  let n := rescaledBoltzmann L D.Mbar F'
  have hn : MicroDensity n0 n S b N (N * L / ℓ) D.α := by
    rw [hn0, hS, hα]
    exact hn'
  have hNA : N ≤ N * L / ℓ :=
    micro_alpha_lower hNp le_rfl hL hl hl1
  have hAp : 0 < N * L / ℓ := hNp.trans_le hNA
  have hwindow : max 1 D.α * max 1 (N * L / ℓ) * max 1 S ≤
      dhm.cDHM b * Real.sqrt (Real.log |Real.log D.εHS|) := by
    conv_lhs => rw [hα, hS]
    exact micro_window hL he he1 hl hl1 hMP hP hN hK
      (dhm.hcDHM b hb) (Real.sqrt_nonneg _) hw
  have hchaos := micro_dhm_apply dhm hb hAp hNA hn hwindow
  obtain ⟨hweighted, hemp⟩ :=
    hmom (n := n) dhm hSp hehs hehs1 hαa hLp hDL hS hMp hMP hn hchaos
  refine ⟨F', hF', hMp, hF'eq, hF'pt, ?_, ?_, hemp⟩
  · intro t ht s hs hslog
    have htt : t / L ∈ Set.Icc 0 S := by
      rw [hS]
      exact micro_time hLp ht
    exact (hchaos (t / L) htt s hs hslog).2
  · intro t ht
    have htt : t / L ∈ Set.Icc 0 S := by
      rw [hS]
      exact micro_time hLp ht
    exact (hweighted (t / L) htt).2.2.2.1

lemma micro_small_data_mono {μ : Vel → ℝ} {β d d' : ℝ}
    {F : ℝ → Vel → ℝ}
    (h : HasSmallKineticData μ β F d) (hd : d ≤ d') :
    HasSmallKineticData μ β F d' := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hd⟩

lemma micro_periodic_data_mono {μ : Vel → ℝ} {β L d d' : ℝ}
    {F : ℝ → Vel → ℝ}
    (h : HasSmallPeriodicKineticData μ β F L d) (hd : d ≤ d') :
    HasSmallPeriodicKineticData μ β F L d' := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.trans hd⟩

lemma micro_unit_smallness {d d' K K' T : ℝ}
    (hd : 0 < d) (hdd : d ≤ d') (hK : 0 < K) (hKK : K ≤ K') (hT : 0 < T) :
    d / (K' * (1 + T)) ≤ d' / (K * (1 + T)) := by
  have hden : 0 < K * (1 + T) := by positivity
  have hden' : K * (1 + T) ≤ K' * (1 + T) :=
    mul_le_mul_of_nonneg_right hKK (by positivity)
  exact (div_le_div_of_nonneg_left hd.le hden hden').trans
    (div_le_div_of_nonneg_right hdd hden.le)


end HardSphereEuler
