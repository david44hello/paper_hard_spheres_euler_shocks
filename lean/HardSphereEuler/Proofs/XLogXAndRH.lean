-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Witness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Section 5 Analytic & Algebraic Core: Lemma 5.4 ($x\log x$ Stability), Cubic RH Law, and Regularized $D_H$ Lipschitz Bound

- `lem_xlogx_stab` (Lemma 5.4, eq. 5.13): Quantitative $x\log x$ stability requiring ONLY
  $(1 + |v|^2) L^1$ (no $|v|^3$ moment).
- `rhShockDissipation_cubic` (Theorem 1.4(iii)): Exact cubic Rankine–Hugoniot law
  $d(R) = \frac{3}{2}\log R - \frac{5}{2}\log\frac{4R+1}{R+4} = \frac{16}{25} z^3 + O(z^5)$
  for $z = (R - 1)/(R + 1) \in (0, 1)$, with explicit positive lower bound and explicit $O(z^5)$ error.
- `regDH_lipschitz` (Proof of Theorem 1.4(ii)): Quantitative $L^1$ Lipschitz bound
  $C(M_0) R_{\mathrm{cut}}^4 / (\varepsilon \lambda) \|g_1 - g_2\|_{L^1}$ for the regularized
  collision dissipation functional $D_{H, R_{\mathrm{cut}}}^{(\lambda)}$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

private noncomputable def rhRemainder (t : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.log ((1 + t) / (1 - t)) -
  (5 / 2 : ℝ) * Real.log ((5 + 3 * t) / (5 - 3 * t)) -
  (16 / 25 : ℝ) * t ^ 3

private noncomputable def rhRemainderDeriv (t : ℝ) : ℝ :=
  (48 * t ^ 4 * (34 - 9 * t ^ 2)) /
    (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2))

set_option maxHeartbeats 800000 in
private lemma hasDerivAt_rhRemainder {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasDerivAt rhRemainder (rhRemainderDeriv t) t := by
  have h1pt : 0 < 1 + t := by linarith
  have h1mt : 0 < 1 - t := by linarith
  have h5pt : 0 < 5 + 3 * t := by linarith
  have h5mt : 0 < 5 - 3 * t := by linarith
  have hd1 : HasDerivAt (fun s => (1 + s) / (1 - s)) (2 / (1 - t) ^ 2) t := by
    have h := ((hasDerivAt_id' t).const_add (1 : ℝ)).div
      ((hasDerivAt_id' t).const_sub (1 : ℝ)) h1mt.ne'
    convert h using 1
    field_simp [h1mt.ne']
    ring
  have hdlog1 :
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    have h := hd1.log (div_pos h1pt h1mt).ne'
    convert h using 1
    have hfact : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfact]
    field_simp [h1pt.ne', h1mt.ne']
  have hd2 :
      HasDerivAt (fun s => (5 + 3 * s) / (5 - 3 * s)) (30 / (5 - 3 * t) ^ 2) t := by
    have h := (((hasDerivAt_id' t).const_mul (3 : ℝ)).const_add (5 : ℝ)).div
      (((hasDerivAt_id' t).const_mul (3 : ℝ)).const_sub (5 : ℝ)) h5mt.ne'
    convert h using 1
    field_simp [h5mt.ne']
    ring
  have hdlog2 :
      HasDerivAt (fun s => Real.log ((5 + 3 * s) / (5 - 3 * s)))
        (30 / (25 - 9 * t ^ 2)) t := by
    have h := hd2.log (div_pos h5pt h5mt).ne'
    convert h using 1
    have hfact : 25 - 9 * t ^ 2 = (5 - 3 * t) * (5 + 3 * t) := by ring
    rw [hfact]
    field_simp [h5pt.ne', h5mt.ne']
  have hd3 :
      HasDerivAt (fun s => (16 / 25 : ℝ) * s ^ 3) ((48 / 25 : ℝ) * t ^ 2) t := by
    have h := (hasDerivAt_pow 3 t).const_mul (16 / 25 : ℝ)
    convert h using 1
    ring
  have hcomb := ((hdlog1.const_mul (3 / 2 : ℝ)).sub
    (hdlog2.const_mul (5 / 2 : ℝ))).sub hd3
  unfold rhRemainder rhRemainderDeriv
  convert hcomb using 1
  have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith
  have h25m : 25 - 9 * t ^ 2 ≠ 0 := by nlinarith
  have hden : 25 * (1 - t ^ 2) * (25 - 9 * t ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) h1mt2) h25m
  apply mul_right_cancel₀ hden
  calc
    (48 * t ^ 4 * (34 - 9 * t ^ 2)) / (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) *
        (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
        48 * t ^ 4 * (34 - 9 * t ^ 2) := div_mul_cancel₀ _ hden
    _ = 3 * 25 * (25 - 9 * t ^ 2) - 75 * 25 * (1 - t ^ 2) -
          48 * t ^ 2 * (1 - t ^ 2) * (25 - 9 * t ^ 2) := by ring
    _ = (3 / 2 * (2 / (1 - t ^ 2)) - 5 / 2 * (30 / (25 - 9 * t ^ 2)) -
          48 / 25 * t ^ 2) * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) := by
      have h1 : 3 / 2 * (2 / (1 - t ^ 2)) * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
          3 * 25 * (25 - 9 * t ^ 2) := by
        rw [show 3 / 2 * (2 / (1 - t ^ 2)) * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
          3 * 25 * (25 - 9 * t ^ 2) * ((1 - t ^ 2) / (1 - t ^ 2)) by ring,
          div_self h1mt2, mul_one]
      have h2 : 5 / 2 * (30 / (25 - 9 * t ^ 2)) * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
          75 * 25 * (1 - t ^ 2) := by
        rw [show 5 / 2 * (30 / (25 - 9 * t ^ 2)) * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
          75 * 25 * (1 - t ^ 2) * ((25 - 9 * t ^ 2) / (25 - 9 * t ^ 2)) by ring,
          div_self h25m, mul_one]
      have h3 : 48 / 25 * t ^ 2 * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
          48 * t ^ 2 * (1 - t ^ 2) * (25 - 9 * t ^ 2) := by ring
      rw [sub_mul, sub_mul, h1, h2, h3]

private lemma rhRemainderDeriv_pos {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < rhRemainderDeriv t := by
  have h34 : 0 < 34 - 9 * t ^ 2 := by nlinarith
  have h1 : 0 < 1 - t ^ 2 := by nlinarith
  have h2 : 0 < 25 - 9 * t ^ 2 := by nlinarith
  unfold rhRemainderDeriv
  positivity

private lemma rhRemainderDeriv_le {t z : ℝ} (ht0 : 0 ≤ t) (htz : t ≤ z) (hz1 : z < 1) :
    rhRemainderDeriv t ≤ (6 / (1 - z ^ 2)) * t ^ 4 := by
  have ht1 : t < 1 := lt_of_le_of_lt htz hz1
  have hz0 : 0 ≤ z := ht0.trans htz
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith
  have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
  have h25m : 0 < 25 - 9 * t ^ 2 := by nlinarith
  have h1m_le : 1 - z ^ 2 ≤ 1 - t ^ 2 := by nlinarith
  unfold rhRemainderDeriv
  rw [div_le_iff₀ (by positivity)]
  have h1 : 48 * (34 - 9 * t ^ 2) ≤ 6 * 25 * (25 - 9 * t ^ 2) := by
    nlinarith
  have h2 : 48 * (34 - 9 * t ^ 2) * (1 - z ^ 2) ≤
      6 * 25 * (25 - 9 * t ^ 2) * (1 - t ^ 2) :=
    mul_le_mul h1 h1m_le h1mz2.le (by positivity)
  have ht4 : 0 ≤ t ^ 4 := by positivity
  have h3 : (6 / (1 - z ^ 2)) * t ^ 4 * (25 * (1 - t ^ 2) * (25 - 9 * t ^ 2)) =
      (6 * 25 * (25 - 9 * t ^ 2) * (1 - t ^ 2)) * t ^ 4 / (1 - z ^ 2) := by
    field_simp [h1mz2.ne']
  rw [h3, le_div_iff₀ h1mz2]
  linarith only [mul_le_mul_of_nonneg_right h2 ht4]

/-- **Exact Rankine–Hugoniot cubic shock entropy law (Theorem 1.4(iii)).**
For every pressure ratio $R > 1$ with normalized jump $z = (R - 1)/(R + 1) \in (0, 1)$,
the monatomic shock entropy jump $d(R) = \frac{3}{2}\log R - \frac{5}{2}\log\frac{4R+1}{R+4}$
obeys the sharp two-sided cubic law
$$\frac{16}{25} z^3 < d(R) \le \frac{16}{25} z^3 + \frac{6}{5(1 - z^2)} z^5.$$ -/
theorem rhShockDissipation_cubic {R : ℝ} (hR : 1 < R) :
    let z := (R - 1) / (R + 1)
    0 < z ∧ z < 1 ∧
    (16 / 25 : ℝ) * z ^ 3 < rhShockDissipation R ∧
    rhShockDissipation R ≤ (16 / 25 : ℝ) * z ^ 3 + (6 / (5 * (1 - z ^ 2))) * z ^ 5 := by
  intro z
  have hRp1 : 0 < R + 1 := by linarith
  have hz0 : 0 < z := div_pos (by linarith) hRp1
  have hz1 : z < 1 := (div_lt_one hRp1).mpr (by linarith)
  have hR_eq : R = (1 + z) / (1 - z) := by
    have h1mz : 1 - z = 2 / (R + 1) := by
      dsimp only [z]
      field_simp [hRp1.ne']
      ring
    have h1pz : 1 + z = 2 * R / (R + 1) := by
      dsimp only [z]
      field_simp [hRp1.ne']
      ring
    rw [h1pz, h1mz]
    field_simp [hRp1.ne']
  have hfrac_eq : (4 * R + 1) / (R + 4) = (5 + 3 * z) / (5 - 3 * z) := by
    have h1mz : 1 - z ≠ 0 := by linarith
    have hden1 : R + 4 ≠ 0 := by linarith
    have hden2 : 5 - 3 * z ≠ 0 := by linarith
    rw [div_eq_div_iff hden1 hden2, hR_eq]
    field_simp [h1mz]
    ring
  have hf_val : rhRemainder z = rhShockDissipation R - (16 / 25 : ℝ) * z ^ 3 := by
    unfold rhRemainder rhShockDissipation
    rw [← hR_eq, ← hfrac_eq]
  have hf0 : rhRemainder 0 = 0 := by
    unfold rhRemainder
    norm_num
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt rhRemainder (rhRemainderDeriv t) t := by
    intro t ht
    exact hasDerivAt_rhRemainder ht.1 (lt_of_le_of_lt ht.2 hz1)
  have hcont : ContinuousOn rhRemainder (Set.Icc 0 z) :=
    fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
  refine ⟨hz0, hz1, ?_, ?_⟩
  · have hmono : StrictMonoOn rhRemainder (Set.Icc 0 z) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 z) hcont ?_
      intro t ht
      rw [interior_Icc] at ht
      rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
      exact rhRemainderDeriv_pos ht.1 (lt_trans ht.2 hz1)
    have hfz := hmono ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0
    linarith
  · let g : ℝ → ℝ := fun t =>
      rhRemainder t - (6 / (5 * (1 - z ^ 2))) * t ^ 5
    have hg0 : g 0 = 0 := by simp [g, hf0]
    have hgderiv : ∀ t ∈ Set.Icc (0 : ℝ) z,
        HasDerivAt g (rhRemainderDeriv t - (6 / (1 - z ^ 2)) * t ^ 4) t := by
      intro t ht
      have hd4 : HasDerivAt (fun s => (6 / (5 * (1 - z ^ 2))) * s ^ 5)
          ((6 / (1 - z ^ 2)) * t ^ 4) t := by
        have h := (hasDerivAt_pow 5 t).const_mul (6 / (5 * (1 - z ^ 2)))
        convert h using 1
        have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith
        field_simp [h1mz2]
        ring
      exact (hderiv t ht).sub hd4
    have hgcont : ContinuousOn g (Set.Icc 0 z) :=
      fun t ht => (hgderiv t ht).continuousAt.continuousWithinAt
    have hanti : AntitoneOn g (Set.Icc 0 z) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 z) hgcont
        (fun t ht => (hgderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
      intro t ht
      have htc : t ∈ Set.Icc (0 : ℝ) z := interior_subset ht
      rw [(hgderiv t htc).deriv]
      exact sub_nonpos.mpr (rhRemainderDeriv_le htc.1 htc.2 hz1)
    have hgz : g z ≤ g 0 := hanti ⟨le_rfl, hz0.le⟩ ⟨hz0.le, le_rfl⟩ hz0.le
    rw [hg0] at hgz
    dsimp only [g] at hgz
    linarith

private noncomputable def velUnitBallVolume : ℝ :=
  (volume (Metric.ball (0 : Vel) 1)).toReal

private lemma velUnitBallVolume_nonneg : 0 ≤ velUnitBallVolume :=
  ENNReal.toReal_nonneg

private lemma vel_ball_volume {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball (0 : Vel) r)).toReal = r ^ 3 * velUnitBallVolume := by
  rw [Measure.addHaar_ball, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)] <;>
    simp [Vel, velUnitBallVolume, hr]

private lemma vel_ball_integral_const {r : ℝ} (hr : 0 ≤ r) (c : ℝ) :
    (∫ _v in Metric.ball (0 : Vel) r, c) = r ^ 3 * velUnitBallVolume * c := by
  rw [integral_const, Measure.real, Measure.restrict_apply_univ, smul_eq_mul,
    vel_ball_volume hr]

private lemma nonneg_integrable_iff {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hm : Measurable f) (h0 : ∀ x, 0 ≤ f x) :
    Integrable f μ ↔ (∫⁻ x, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
  change (AEStronglyMeasurable f μ ∧ HasFiniteIntegral f μ) ↔ _
  rw [and_iff_right hm.aestronglyMeasurable]
  first
  | exact hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)
  | unfold HasFiniteIntegral
    simp_rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, fun x => abs_of_nonneg (h0 x)]

private lemma vel_exp_integrable :
    Integrable (fun v : Vel => Real.exp (-‖v‖)) volume := by
  let q : ℝ := Real.exp (-1)
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q < 1 := by
    dsimp only [q]
    rw [Real.exp_lt_one_iff]
    norm_num
  let u : ℕ → Vel → ℝ := fun n =>
    (Metric.ball (0 : Vel) (n : ℝ)).indicator
      (fun _ => Real.exp 1 * q ^ n)
  have hu0 (n : ℕ) (v : Vel) : 0 ≤ u n v := by
    by_cases hv : v ∈ Metric.ball (0 : Vel) (n : ℝ)
    · simp only [u, Set.indicator_of_mem hv]
      positivity
    · simp [u, hv]
  have hub (n : ℕ) (v : Vel) : u n v ≤ Real.exp 1 * q ^ n := by
    by_cases hv : v ∈ Metric.ball (0 : Vel) (n : ℝ)
    · simp [u, hv]
    · simp only [u, Set.indicator_of_notMem hv]
      positivity
  have hui (n : ℕ) : Integrable (u n) volume := by
    have hi : IntegrableOn (fun _ : Vel => Real.exp 1 * q ^ n)
        (Metric.ball (0 : Vel) (n : ℝ)) volume :=
      integrableOn_const measure_ball_lt_top.ne
    exact (integrable_indicator_iff measurableSet_ball).mpr hi
  have hqnorm : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos hq0]
    exact hq1
  have hs : Summable (fun n : ℕ => ∫ v : Vel, ‖u n v‖) := by
    have hgeom := ((summable_pow_mul_geometric_of_norm_lt_one 3 hqnorm).mul_left
      (Real.exp 1)).mul_right velUnitBallVolume
    refine hgeom.congr ?_
    intro n
    have heq : (fun v : Vel => ‖u n v‖) = u n := by
      funext v
      rw [Real.norm_eq_abs, abs_of_nonneg (hu0 n v)]
    rw [heq]
    dsimp only [u]
    rw [integral_indicator measurableSet_ball,
      vel_ball_integral_const (Nat.cast_nonneg n)]
    ring
  have hm : Measurable (fun v : Vel => Real.exp (-‖v‖)) :=
    (show Continuous (fun v : Vel => Real.exp (-‖v‖)) by fun_prop).measurable
  have hum (n : ℕ) : Measurable (u n) :=
    measurable_const.indicator measurableSet_ball
  let U : ℕ → Vel → ℝ≥0∞ := fun n v => ENNReal.ofReal (u n v)
  have hU (n : ℕ) : Measurable (U n) := (hum n).ennreal_ofReal
  refine (nonneg_integrable_iff hm (fun v => (Real.exp_pos _).le)).mpr ?_
  calc
    (∫⁻ v : Vel, ENNReal.ofReal (Real.exp (-‖v‖))) ≤
        ∫⁻ v : Vel, ∑' n : ℕ, U n v := by
      apply lintegral_mono
      intro v
      let n : ℕ := ⌊‖v‖⌋₊ + 1
      have hv : v ∈ Metric.ball (0 : Vel) (n : ℝ) := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [n]
        push_cast
        exact Nat.lt_floor_add_one _
      have hle : Real.exp (-‖v‖) ≤ u n v := by
        dsimp only [u]
        rw [Set.indicator_of_mem hv]
        dsimp only [q]
        rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
        dsimp only [n]
        push_cast
        linarith [Nat.floor_le (norm_nonneg v)]
      calc
        _ ≤ U n v := ENNReal.ofReal_le_ofReal hle
        _ ≤ ∑' k : ℕ, U k v := by
          have hterm (s : ℕ → ℝ≥0∞) : s n ≤ ∑' k, s k :=
            ENNReal.le_tsum n
          exact hterm (fun k => U k v)
    _ = ∑' n : ℕ, ∫⁻ v : Vel, U n v := by
      first
      | exact lintegral_tsum (fun n => (hU n).aemeasurable)
      | exact lintegral_tsum hU
    _ = ∑' n : ℕ, ENNReal.ofReal (∫ v : Vel, ‖u n v‖) := by
      refine tsum_congr fun n => ?_
      have he : (fun v : Vel => ‖u n v‖) = u n := by
        funext v
        rw [Real.norm_eq_abs, abs_of_nonneg (hu0 n v)]
      rw [he]
      exact (ofReal_integral_eq_lintegral_ofReal (hui n)
        (Filter.Eventually.of_forall (hu0 n))).symm
    _ < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n => integral_nonneg (fun v => norm_nonneg (u n v))) hs]
      exact ENNReal.ofReal_lt_top

private lemma mul_log_ratio_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x * (Real.log y - Real.log x) ≤ y - x := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp [hy.le]
  · rw [← Real.log_div hy.ne' hx.ne']
    calc
      x * Real.log (y / x) ≤ x * (y / x - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hy hx)) hx.le
      _ = y - x := by field_simp [hx.ne'] <;> ring

private lemma mul_log_mono_right {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x * Real.log x ≤ x * Real.log y := by
  rcases hx.eq_or_lt with hx | hx
  · subst x
    simp
  · exact mul_le_mul_of_nonneg_left (Real.log_le_log hx hxy) hx.le

private lemma xlogx_ordered_bound {a b M D r : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ M) (hM : 0 ≤ M)
    (hD : 0 < D) (hr : 0 ≤ r) :
    |xlogx a - xlogx b| ≤
      (1 + M + |Real.log D| + 2 * r) * (b - a) + D * Real.exp (-(2 * r)) := by
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have hq : 0 < D * Real.exp (-(2 * r)) := by positivity
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp [hq.le]
  have hb0 : 0 < b := lt_of_le_of_lt ha hlt
  have hlogb : Real.log b ≤ M := by
    linarith [Real.log_le_sub_one_of_pos hb0]
  have hlarge : b * Real.log b - a * Real.log a ≤ (1 + M) * (b - a) := by
    linarith only [mul_log_ratio_le ha hb0, mul_le_mul_of_nonneg_left hlogb hd]
  have hsmall : a * Real.log a - b * Real.log b ≤
      (|Real.log D| + 2 * r) * (b - a) + D * Real.exp (-(2 * r)) := by
    have h1 := mul_log_mono_right ha hab
    have h2 := mul_log_mono_right hd (show b - a ≤ b by linarith)
    have h3 := mul_log_ratio_le hd hq
    rw [Real.log_mul hD.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
    linarith only [h1, h2, h3, hd,
      mul_le_mul_of_nonneg_left (neg_le_abs (Real.log D)) hd]
  unfold xlogx
  apply abs_le.mpr
  constructor
  · have h := mul_nonneg (show 0 ≤ |Real.log D| + 2 * r by positivity) hd
    linarith only [hlarge, h, hq]
  · have h := mul_nonneg (show 0 ≤ 1 + M by positivity) hd
    linarith only [hsmall, h]

private lemma xlogx_bound {a b M D r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hM : 0 ≤ M) (hD : 0 < D) (hr : 0 ≤ r) :
    |xlogx a - xlogx b| ≤
      (1 + M + |Real.log D| + 2 * r) * |a - b| + D * Real.exp (-(2 * r)) := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact xlogx_ordered_bound ha.1 hab hb.2 hM hD hr
  · rw [abs_sub_comm (xlogx a) (xlogx b), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact xlogx_ordered_bound hb.1 hba ha.2 hM hD hr

private lemma xlogx_weight_bound {M r L : ℝ}
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hL : 0 ≤ L) :
    (1 + r) * (1 + M + L + 2 * r) ≤
      (6 + 2 * M) * (1 + L) * (1 + r ^ 2) := by
  have h1 : 1 + r ≤ 2 * (1 + r ^ 2) := by
    nlinarith [sq_nonneg (r - 1)]
  have h2 : (1 + r) * (2 * r) ≤ 4 * (1 + r ^ 2) := by
    nlinarith [sq_nonneg (r - 1)]
  have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 1 + M + L by positivity)
  have h4 : 0 ≤ (4 + 2 * M) * L * (1 + r ^ 2) := by positivity
  linarith only [h2, h3, h4]

private lemma xlogx_exp_bound {r : ℝ} :
    (1 + r) * Real.exp (-(2 * r)) ≤ Real.exp (-r) := by
  calc
    (1 + r) * Real.exp (-(2 * r)) ≤ Real.exp r * Real.exp (-(2 * r)) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp r])
        (Real.exp_pos _).le
    _ = Real.exp (-r) := by
      rw [← Real.exp_add]
      congr 1
      ring

private lemma xlogx_weighted_bound {a b M D r : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hM : 0 ≤ M) (hD : 0 < D) (hr : 0 ≤ r) :
    (1 + r) * |xlogx a - xlogx b| ≤
      ((6 + 2 * M) * (1 + |Real.log D|)) * ((1 + r ^ 2) * |a - b|) +
      D * Real.exp (-r) := by
  have h1 := mul_le_mul_of_nonneg_left (xlogx_bound ha hb hM hD hr)
    (show 0 ≤ 1 + r by positivity)
  have h2 := mul_le_mul_of_nonneg_right
    (xlogx_weight_bound hM hr (abs_nonneg (Real.log D))) (abs_nonneg (a - b))
  have h3 := mul_le_mul_of_nonneg_left (xlogx_exp_bound (r := r)) hD.le
  linarith only [h1, h2, h3]

private lemma entropy_integral_bound {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {F w T : X → ℝ} {K D : ℝ}
    (hw : Integrable w μ) (hT : Integrable T μ)
    (hD : 0 < D) (hwD : (∫ x, w x ∂μ) = D)
    (hF : ∀ x, 0 ≤ F x)
    (hbound : ∀ x, F x ≤ (K * (1 + |Real.log D|)) * w x + D * T x) :
    (∫ x, F x ∂μ) ≤
      (K + |∫ x, T x ∂μ|) * (D * (1 + |Real.log D|)) := by
  have hi1 := hw.const_mul (K * (1 + |Real.log D|))
  have hi2 := hT.const_mul D
  calc
    (∫ x, F x ∂μ) ≤
        ∫ x, (K * (1 + |Real.log D|)) * w x + D * T x ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall hF) (hi1.add hi2)
        (Filter.Eventually.of_forall hbound)
    _ = K * (1 + |Real.log D|) * D + D * (∫ x, T x ∂μ) := by
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hwD]
    _ ≤ (K + |∫ x, T x ∂μ|) * (D * (1 + |Real.log D|)) := by
      have h1 := mul_le_mul_of_nonneg_left (le_abs_self (∫ x, T x ∂μ)) hD.le
      have h2 : 0 ≤ D * |Real.log D| * |∫ x, T x ∂μ| := by positivity
      linarith only [h1, h2]

private lemma nonneg_prod_integral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hm : Measurable f) (h0 : ∀ p, 0 ≤ f p) :
    Measurable (fun x => ∫ y, f (x, y) ∂ν) ∧
    (Integrable f (μ.prod ν) ↔
      (∀ᵐ x ∂μ, Integrable (fun y => f (x, y)) ν) ∧
      Integrable (fun x => ∫ y, f (x, y) ∂ν) μ) ∧
    (Integrable f (μ.prod ν) →
      (∫ p, f p ∂(μ.prod ν)) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ) := by
  let A : X → ℝ≥0∞ := fun x => ∫⁻ y, ENNReal.ofReal (f (x, y)) ∂ν
  let I : X → ℝ := fun x => ∫ y, f (x, y) ∂ν
  have hA : Measurable A := by
    first
    | exact hm.ennreal_ofReal.lintegral_prod_right'
    | exact hm.ennreal_ofReal.lintegral_prod_right
    | exact hm.ennreal_ofReal.lintegral_prod_left'
    | exact hm.ennreal_ofReal.lintegral_prod_left
  have hmx (x : X) : Measurable (fun y => f (x, y)) :=
    hm.comp (measurable_const.prodMk measurable_id)
  have hIx (x : X) : I x = (A x).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun y => h0 (x, y))
      (hmx x).aestronglyMeasurable
  have hmI : Measurable I := by
    rw [show I = fun x => (A x).toReal from funext hIx]
    exact hA.ennreal_toReal
  have hI0 (x : X) : 0 ≤ I x :=
    integral_nonneg (fun y => h0 (x, y))
  have ht : (∫⁻ p, ENNReal.ofReal (f p) ∂(μ.prod ν)) =
      ∫⁻ x, A x ∂μ := by
    first
    | exact lintegral_prod _ hm.ennreal_ofReal.aemeasurable
    | exact lintegral_prod _ hm.ennreal_ofReal
  have hf : Integrable f (μ.prod ν) ↔ (∫⁻ x, A x ∂μ) < ⊤ := by
    rw [nonneg_integrable_iff hm h0, ht]
  have hx (x : X) : Integrable (fun y => f (x, y)) ν ↔ A x < ⊤ :=
    nonneg_integrable_iff (hmx x) (fun y => h0 (x, y))
  have hae (hi : Integrable f (μ.prod ν)) : ∀ᵐ x ∂μ, A x < ⊤ := by
    first
    | exact ae_lt_top hA.aemeasurable (hf.mp hi).ne
    | exact ae_lt_top hA (hf.mp hi).ne
    | exact ae_lt_top' hA (hf.mp hi).ne
  have he (ha : ∀ᵐ x ∂μ, A x < ⊤) :
      (∫⁻ x, ENNReal.ofReal (I x) ∂μ) = ∫⁻ x, A x ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ha] with x h
    rw [hIx, ENNReal.ofReal_toReal h.ne]
  refine ⟨hmI, ⟨?_, ?_⟩, ?_⟩
  · intro hi
    have ha := hae hi
    refine ⟨ha.mono (fun x h => (hx x).mpr h), ?_⟩
    change Integrable I μ
    rw [nonneg_integrable_iff hmI hI0, he ha]
    exact hf.mp hi
  · rintro ⟨hs, hi⟩
    have ha : ∀ᵐ x ∂μ, A x < ⊤ :=
      hs.mono (fun x h => (hx x).mp h)
    change Integrable I μ at hi
    rw [nonneg_integrable_iff hmI hI0, he ha] at hi
    exact hf.mpr hi
  · intro hi
    change (∫ p, f p ∂(μ.prod ν)) = ∫ x, I x ∂μ
    rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall h0) hm.aestronglyMeasurable,
        integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall hI0) hmI.aestronglyMeasurable,
        ht, he (hae hi)]

private lemma measurable_abs_real_comp {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun x => |f x|) :=
  (show Continuous (fun t : ℝ => |t|) by fun_prop).measurable.comp hf

private lemma real_prod_integral {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hm : Measurable f) (hi : Integrable f (μ.prod ν)) :
    (∫ p, f p ∂(μ.prod ν)) = ∫ x, ∫ y, f (x, y) ∂ν ∂μ := by
  let u : X × Y → ℝ := fun p => f p + |f p|
  let v : X × Y → ℝ := fun p => |f p|
  have hu : Integrable u (μ.prod ν) := hi.add hi.abs
  have hv : Integrable v (μ.prod ν) := hi.abs
  have hu0 (p : X × Y) : 0 ≤ u p := by
    dsimp only [u]
    linarith [neg_le_abs (f p)]
  have hv0 (p : X × Y) : 0 ≤ v p := abs_nonneg _
  have hmv : Measurable v := measurable_abs_real_comp hm
  have pu := nonneg_prod_integral μ ν (f := u) (hm.add hmv) hu0
  have pv := nonneg_prod_integral μ ν (f := v) hmv hv0
  obtain ⟨hsu, hiu⟩ := pu.2.1.mp hu
  obtain ⟨hsv, hiv⟩ := pv.2.1.mp hv
  calc
    (∫ p, f p ∂(μ.prod ν)) =
        ∫ p, u p - v p ∂(μ.prod ν) := by simp [u, v]
    _ = (∫ p, u p ∂(μ.prod ν)) - ∫ p, v p ∂(μ.prod ν) :=
      integral_sub hu hv
    _ = ∫ x, (∫ y, u (x, y) ∂ν) - (∫ y, v (x, y) ∂ν) ∂μ := by
      rw [pu.2.2 hu, pv.2.2 hv, integral_sub hiu hiv]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hsu, hsv] with x hx hy
      rw [← integral_sub hx hy]
      simp [u, v]

private lemma real_prod_integral_symm {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    {f : X × Y → ℝ} (hm : Measurable f) (hi : Integrable f (μ.prod ν)) :
    (∫ p, f p ∂(μ.prod ν)) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν := by
  have hs : MeasurePreserving (Prod.swap : Y × X → X × Y)
      (ν.prod μ) (μ.prod ν) := by
    first
    | exact Measure.measurePreserving_swap
    | exact measurePreserving_swap
    | exact ⟨measurable_swap, Measure.prod_swap⟩
    | exact ⟨measurable_swap, by simp⟩
  have hi' : Integrable (fun p : Y × X => f p.swap) (ν.prod μ) := by
    first
    | exact hi.comp_measurePreserving hs
    | exact hs.integrable_comp_of_integrable hi
  calc
    (∫ p, f p ∂(μ.prod ν)) =
        ∫ p, f p ∂((ν.prod μ).map Prod.swap) := by rw [hs.map_eq]
    _ = ∫ p, f p.swap ∂(ν.prod μ) :=
      integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable
    _ = _ := real_prod_integral ν μ (hm.comp hs.measurable) hi'

/-- **Lemma 5.4 (Quantitative stability of Boltzmann entropy density and flux, eq. 5.13).**
Requires ONLY $(1 + |v|^2) L^1$ control and a uniform $L^\infty$ ceiling $M_0 \ge 1$. -/
theorem lem_xlogx_stab {Ω : Type*} [MeasurableSpace Ω] (μΩ : Measure Ω) [IsFiniteMeasure μΩ]
    {M0 : ℝ} (hM0 : 1 ≤ M0) :
    ∃ C > 0, ∀ (a b : Ω → Vel → ℝ),
      Measurable (Function.uncurry a) →
      Measurable (Function.uncurry b) →
      (∀ ω v, 0 ≤ a ω v ∧ a ω v ≤ M0) →
      (∀ ω v, 0 ≤ b ω v ∧ b ω v ≤ M0) →
      Integrable (fun p : Ω × Vel => (1 + ‖p.2‖ ^ 2) * |a p.1 p.2 - b p.1 p.2|) (μΩ.prod volume) →
      let D := ∫ p : Ω × Vel, (1 + ‖p.2‖ ^ 2) * |a p.1 p.2 - b p.1 p.2| ∂(μΩ.prod volume)
      let σ := min (Real.exp (-1)) D
      (∫ p : Ω × Vel, (1 + ‖p.2‖) * |xlogx (a p.1 p.2) - xlogx (b p.1 p.2)| ∂(μΩ.prod volume)) ≤
        C * (D * (1 + |Real.log D|) +
          (μΩ Set.univ).toReal * σ * (1 + |Real.log σ|)) := by
  let μ : Measure (Ω × Vel) := μΩ.prod volume
  let T : Ω × Vel → ℝ := fun p => Real.exp (-‖p.2‖)
  have hT : Integrable T μ := by
    have hmT : Measurable T := by
      dsimp only [T]
      fun_prop
    have h0T (p : Ω × Vel) : 0 ≤ T p := (Real.exp_pos _).le
    refine (nonneg_prod_integral μΩ volume hmT h0T).2.1.mpr ⟨?_, ?_⟩
    · exact Filter.Eventually.of_forall (fun _ => vel_exp_integrable)
    · exact integrable_const (μ := μΩ) (∫ v : Vel, Real.exp (-‖v‖))
  have hM : 0 ≤ M0 := by linarith
  let K : ℝ := 6 + 2 * M0
  let C : ℝ := K + |∫ p, T p ∂μ|
  have hK : 0 < K := by dsimp only [K]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro a b _hma _hmb ha hb hw D σ
  let w : Ω × Vel → ℝ := fun p =>
    (1 + ‖p.2‖ ^ 2) * |a p.1 p.2 - b p.1 p.2|
  let F : Ω × Vel → ℝ := fun p =>
    (1 + ‖p.2‖) * |xlogx (a p.1 p.2) - xlogx (b p.1 p.2)|
  have hw0 (p : Ω × Vel) : 0 ≤ w p := by
    dsimp only [w]
    positivity
  have hF0 (p : Ω × Vel) : 0 ≤ F p := by
    dsimp only [F]
    positivity
  have hwi : Integrable w μ := hw
  have hwD : (∫ p, w p ∂μ) = D := rfl
  have hD : 0 ≤ D := hwD ▸ integral_nonneg hw0
  have hσ : 0 ≤ σ := le_min (Real.exp_pos _).le hD
  change (∫ p, F p ∂μ) ≤
    C * (D * (1 + |Real.log D|) +
      (μΩ Set.univ).toReal * σ * (1 + |Real.log σ|))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (by positivity :
      0 ≤ (μΩ Set.univ).toReal * σ * (1 + |Real.log σ|))) hC.le)
  rcases hD.eq_or_lt with hz | hp
  · have hwz : (∫ p, w p ∂μ) = 0 := hwD.trans hz.symm
    have hae : ∀ᵐ p ∂μ, w p = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall hw0) hwi).mp hwz
    have hFe : F =ᵐ[μ] 0 := by
      filter_upwards [hae] with p hp
      change (1 + ‖p.2‖ ^ 2) * |a p.1 p.2 - b p.1 p.2| = 0 at hp
      have hfac : 0 < 1 + ‖p.2‖ ^ 2 := by positivity
      have hab := (mul_eq_zero.mp hp).resolve_left hfac.ne'
      have heq : a p.1 p.2 = b p.1 p.2 :=
        sub_eq_zero.mp (abs_eq_zero.mp hab)
      simp [F, heq]
    rw [integral_congr_ae hFe, ← hz]
    simp
  · exact entropy_integral_bound (F := F) (T := T) (K := K)
      hwi hT hp hwD hF0 (fun p =>
        xlogx_weighted_bound (ha p.1 p.2) (hb p.1 p.2) hM hp (norm_nonneg p.2))

private lemma shifted_log_bound_one {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) :
    Real.log (a + l) - Real.log (b + l) ≤ |a - b| / l := by
  have ha' : 0 < a + l := by positivity
  have hb' : 0 < b + l := by positivity
  by_cases h : Real.log (a + l) - Real.log (b + l) ≤ 0
  · exact h.trans (by positivity)
  · have hpos := lt_of_not_ge h
    have h1 := mul_log_ratio_le hb'.le ha'
    have h2 := mul_nonneg hb hpos.le
    rw [le_div_iff₀ hl]
    linarith only [h1, h2, le_abs_self (a - b)]

private lemma shifted_log_bound {a b l : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : 0 < l) :
    |Real.log (a + l) - Real.log (b + l)| ≤ |a - b| / l := by
  refine abs_le.mpr ⟨?_, shifted_log_bound_one ha hb hl⟩
  have h := shifted_log_bound_one hb ha hl
  rw [abs_sub_comm b a] at h
  linarith

private lemma abs_sub_le_ceiling {a b M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M) :
    |a - b| ≤ M := by
  exact abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩

private lemma abs_four_sub (a b c d : ℝ) :
    |(a - b) - (c - d)| ≤ |a - c| + |b - d| := by
  rw [show (a - b) - (c - d) = (a - c) + -(b - d) by ring]
  simpa only [abs_neg] using abs_add_le (a - c) (-(b - d))

private lemma abs_mul_change {a b c d A B : ℝ}
    (ha : |a| ≤ A) (hd : |d| ≤ B) :
    |a * b - c * d| ≤ A * |b - d| + |a - c| * B := by
  calc
    |a * b - c * d| = |a * (b - d) + (a - c) * d| := by
      congr 1
      ring
    _ ≤ |a * (b - d)| + |(a - c) * d| := abs_add_le _ _
    _ ≤ A * |b - d| + |a - c| * B := by
      rw [abs_mul, abs_mul]
      exact add_le_add
        (mul_le_mul_of_nonneg_right ha (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hd (abs_nonneg _))

private lemma log_div_shift_bound {a b l M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M) (hl : 0 < l) :
    |Real.log ((a + l) / (b + l))| ≤ M / l := by
  have ha' : 0 < a + l := add_pos_of_nonneg_of_pos ha.1 hl
  have hb' : 0 < b + l := add_pos_of_nonneg_of_pos hb.1 hl
  rw [Real.log_div ha'.ne' hb'.ne']
  exact (shifted_log_bound ha.1 hb.1 hl).trans
    (div_le_div_of_nonneg_right (abs_sub_le_ceiling ha hb) hl.le)

private lemma phiLambda_bound {a b l M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M) (hl : 0 < l) :
    |phiLambda l a b| ≤ M * (M / l) := by
  have hM := ha.1.trans ha.2
  unfold phiLambda
  rw [abs_mul]
  exact mul_le_mul (abs_sub_le_ceiling ha hb) (log_div_shift_bound ha hb hl)
    (abs_nonneg _) hM

private lemma phiLambda_difference {a b c d l M : ℝ}
    (ha : 0 ≤ a ∧ a ≤ M) (hb : 0 ≤ b ∧ b ≤ M)
    (hc : 0 ≤ c ∧ c ≤ M) (hd : 0 ≤ d ∧ d ≤ M)
    (hl : 0 < l) :
    |phiLambda l a b - phiLambda l c d| ≤
      (2 * M / l) * (|a - c| + |b - d|) := by
  have hM := ha.1.trans ha.2
  have ha' : 0 < a + l := add_pos_of_nonneg_of_pos ha.1 hl
  have hb' : 0 < b + l := add_pos_of_nonneg_of_pos hb.1 hl
  have hc' : 0 < c + l := add_pos_of_nonneg_of_pos hc.1 hl
  have hd' : 0 < d + l := add_pos_of_nonneg_of_pos hd.1 hl
  have hlog :
      |Real.log ((a + l) / (b + l)) - Real.log ((c + l) / (d + l))| ≤
        |a - c| / l + |b - d| / l := by
    rw [Real.log_div ha'.ne' hb'.ne', Real.log_div hc'.ne' hd'.ne']
    exact (abs_four_sub _ _ _ _).trans
      (add_le_add (shifted_log_bound ha.1 hc.1 hl) (shifted_log_bound hb.1 hd.1 hl))
  unfold phiLambda
  calc
    _ ≤ M * |Real.log ((a + l) / (b + l)) - Real.log ((c + l) / (d + l))| +
        |(a - b) - (c - d)| * (M / l) :=
      abs_mul_change (abs_sub_le_ceiling ha hb) (log_div_shift_bound hc hd hl)
    _ ≤ M * (|a - c| / l + |b - d| / l) +
        (|a - c| + |b - d|) * (M / l) :=
      add_le_add (mul_le_mul_of_nonneg_left hlog hM)
        (mul_le_mul_of_nonneg_right (abs_four_sub a b c d) (by positivity))
    _ = (2 * M / l) * (|a - c| + |b - d|) := by ring

private noncomputable def postPair (p : Vel × Vel) (ω : Vel) : Vel × Vel :=
  (elasticPostVel p.1 p.2 ω, elasticPostVelStar p.1 p.2 ω)

private noncomputable def pairValue (f : Vel → ℝ) (p : Vel × Vel) : ℝ :=
  f p.1 * f p.2

private noncomputable def pairDifference (f g : Vel → ℝ) (p : Vel × Vel) : ℝ :=
  |f p.1 - g p.1| + |f p.2 - g p.2|

private noncomputable def regIntegrand (l : ℝ) (f : Vel → ℝ)
    (q : (Vel × Vel) × Vel) : ℝ :=
  |inner ℝ (q.1.1 - q.1.2) q.2| *
    phiLambda l (pairValue f (postPair q.1 q.2)) (pairValue f q.1)

private lemma pairValue_bound {M : ℝ} {f : Vel → ℝ}
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) (p : Vel × Vel) :
    0 ≤ pairValue f p ∧ pairValue f p ≤ M ^ 2 := by
  have hM := (hf p.1).1.trans (hf p.1).2
  unfold pairValue
  rw [sq]
  exact ⟨mul_nonneg (hf _).1 (hf _).1,
    mul_le_mul (hf _).2 (hf _).2 (hf _).1 hM⟩

private lemma pairValue_difference {M : ℝ} {f g : Vel → ℝ}
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ M)
    (p : Vel × Vel) :
    |pairValue f p - pairValue g p| ≤ M * pairDifference f g p := by
  have ha : |f p.1| ≤ M := by rw [abs_of_nonneg (hf _).1]; exact (hf _).2
  have hd : |g p.2| ≤ M := by rw [abs_of_nonneg (hg _).1]; exact (hg _).2
  unfold pairValue pairDifference
  calc
    _ ≤ M * |f p.2 - g p.2| + |f p.1 - g p.1| * M :=
      abs_mul_change ha hd
    _ = _ := by ring

private lemma inner_cut_bound {R : ℝ} {p : Vel × Vel} {ω : Vel}
    (hp : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) (hω : ‖ω‖ = 1) :
    |inner ℝ (p.1 - p.2) ω| ≤ 2 * R := by
  have h := norm_inner_le_norm (𝕜 := ℝ) (p.1 - p.2) ω
  rw [Real.norm_eq_abs, hω, mul_one] at h
  exact h.trans ((norm_sub_le _ _).trans (by linarith [hp.1, hp.2]))

private lemma postPair_cut_bound {R : ℝ} {p : Vel × Vel} {ω : Vel}
    (hR : 0 < R) (hp : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) (hω : ‖ω‖ = 1) :
    ‖(postPair p ω).1‖ < 2 * R ∧ ‖(postPair p ω).2‖ < 2 * R := by
  have he : ‖(postPair p ω).1‖ ^ 2 + ‖(postPair p ω).2‖ ^ 2 =
      ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 :=
    norm_sq_elasticPostVel_add_norm_sq p.1 p.2 hω
  have h1 : ‖p.1‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp.1 2
  have h2 : ‖p.2‖ ^ 2 ≤ R ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hp.2 2
  constructor
  · by_contra! hc
    nlinarith [sq_nonneg ‖(postPair p ω).2‖,
      pow_le_pow_left₀ (by positivity : 0 ≤ 2 * R) hc 2]
  · by_contra! hc
    nlinarith [sq_nonneg ‖(postPair p ω).1‖,
      pow_le_pow_left₀ (by positivity : 0 ≤ 2 * R) hc 2]

private lemma regIntegrand_bound {R l M : ℝ} {f : Vel → ℝ}
    (hR : 0 < R) (hl : 0 < l) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M)
    {p : Vel × Vel} {ω : Vel}
    (hp : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) (hω : ‖ω‖ = 1) :
    |regIntegrand l f (p, ω)| ≤ 2 * R * (M ^ 2 * (M ^ 2 / l)) := by
  unfold regIntegrand
  dsimp only
  rw [abs_mul, abs_abs]
  exact mul_le_mul (inner_cut_bound hp hω)
    (phiLambda_bound (pairValue_bound hf _) (pairValue_bound hf _) hl)
    (abs_nonneg _) (by positivity)

private lemma regIntegrand_difference {R l M : ℝ} {f g : Vel → ℝ}
    (hR : 0 < R) (hl : 0 < l) (hM : 0 ≤ M)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ M)
    {p : Vel × Vel} {ω : Vel}
    (hp : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) (hω : ‖ω‖ = 1) :
    |regIntegrand l f (p, ω) - regIntegrand l g (p, ω)| ≤
      (2 * R * (2 * M ^ 2 / l) * M) *
        (pairDifference f g (postPair p ω) + pairDifference f g p) := by
  have hphi := phiLambda_difference
    (pairValue_bound hf (postPair p ω)) (pairValue_bound hf p)
    (pairValue_bound hg (postPair p ω)) (pairValue_bound hg p) hl
  have hd := add_le_add (pairValue_difference hf hg (postPair p ω))
    (pairValue_difference hf hg p)
  unfold regIntegrand
  dsimp only
  rw [← mul_sub, abs_mul, abs_abs]
  calc
    _ ≤ 2 * R * ((2 * M ^ 2 / l) *
        (M * pairDifference f g (postPair p ω) + M * pairDifference f g p)) :=
      mul_le_mul (inner_cut_bound hp hω)
        (hphi.trans (mul_le_mul_of_nonneg_left hd (by positivity)))
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

private lemma measurable_regIntegrand {f : Vel → ℝ} (hf : Measurable f) (l : ℝ) :
    Measurable (regIntegrand l f) := by
  have hp : Measurable (fun q : (Vel × Vel) × Vel => postPair q.1 q.2) := by
    apply Continuous.measurable
    unfold postPair elasticPostVel elasticPostVelStar
    fun_prop
  have ha : Measurable (fun q : (Vel × Vel) × Vel => pairValue f (postPair q.1 q.2)) :=
    (hf.comp hp.fst).mul (hf.comp hp.snd)
  have hb : Measurable (fun q : (Vel × Vel) × Vel => pairValue f q.1) :=
    (hf.comp measurable_fst.fst).mul (hf.comp measurable_fst.snd)
  have hi : Measurable (fun q : (Vel × Vel) × Vel =>
      |inner ℝ (q.1.1 - q.1.2) q.2|) := by
    apply Continuous.measurable
    fun_prop
  have hlog : Measurable (fun q : (Vel × Vel) × Vel =>
      Real.log ((pairValue f (postPair q.1 q.2) + l) / (pairValue f q.1 + l))) :=
    Real.measurable_log.comp ((ha.add measurable_const).div (hb.add measurable_const))
  exact hi.mul ((ha.sub hb).mul hlog)

private lemma ae_both_prod {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P : X → Prop} {Q : Y → Prop}
    (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ z ∂μ.prod ν, P z.1 ∧ Q z.2 := by
  have h1 : ∀ᵐ z ∂μ.prod ν, P z.1 := by
    rw [ae_iff] at hP ⊢
    have he : μ.prod ν ({x | ¬ P x} ×ˢ (Set.univ : Set Y)) = 0 := by
      rw [Measure.prod_prod, hP, zero_mul]
    refine measure_mono_null ?_ he
    intro z hz
    exact ⟨hz, Set.mem_univ _⟩
  have h2 : ∀ᵐ z ∂μ.prod ν, Q z.2 := by
    rw [ae_iff] at hQ ⊢
    have he : μ.prod ν ((Set.univ : Set X) ×ˢ {y | ¬ Q y}) = 0 := by
      rw [Measure.prod_prod, hQ, mul_zero]
    refine measure_mono_null ?_ he
    intro z hz
    exact ⟨Set.mem_univ _, hz⟩
  filter_upwards [h1, h2] with z hz1 hz2
  exact ⟨hz1, hz2⟩

private lemma reg_integral_representation {R l M : ℝ} {f : Vel → ℝ}
    (μ : Measure Vel) [IsFiniteMeasure μ]
    (hμ : μ = volume.restrict (Metric.closedBall (0 : Vel) R))
    (hR : 0 < R) (hl : 0 < l)
    (hm : Measurable f) (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) :
    Integrable (regIntegrand l f) ((μ.prod μ).prod (sphereSurfaceMeasure 3)) ∧
    regCollisionDissipation R l f =
      (1 / 8 : ℝ) * ∫ q, regIntegrand l f q ∂((μ.prod μ).prod (sphereSurfaceMeasure 3)) := by
  have hvel : ∀ᵐ v ∂μ, ‖v‖ ≤ R := by
    rw [hμ]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Vel))
      (show MeasurableSet (Metric.closedBall (0 : Vel) R) from
        measurableSet_closedBall)] with v hv
    simpa only [Metric.mem_closedBall, dist_zero_right] using hv
  have hae := ae_both_prod (ae_both_prod hvel hvel)
    (ae_norm_eq_one_sphereSurfaceMeasure (d := 3))
  have hi : Integrable (regIntegrand l f) ((μ.prod μ).prod (sphereSurfaceMeasure 3)) := by
    refine (integrable_const (μ := (μ.prod μ).prod (sphereSurfaceMeasure 3))
      (2 * R * (M ^ 2 * (M ^ 2 / l)))).mono'
        (measurable_regIntegrand hm l).aestronglyMeasurable ?_
    filter_upwards [hae] with q hq
    rw [Real.norm_eq_abs]
    exact regIntegrand_bound hR hl hf hq.1 hq.2
  refine ⟨hi, ?_⟩
  have h0 (q : (Vel × Vel) × Vel) : 0 ≤ regIntegrand l f q :=
    mul_nonneg (abs_nonneg _)
      (phiLambda_nonneg hl (pairValue_bound hf _).1 (pairValue_bound hf _).1)
  have hp := nonneg_prod_integral (μ.prod μ) (sphereSurfaceMeasure 3)
    (measurable_regIntegrand hm l) h0
  have hi' := (hp.2.1.mp hi).2
  have he' := real_prod_integral μ μ hp.1 hi'
  rw [hp.2.2 hi, he', hμ] <;> rfl

private noncomputable def velBallIndicator (R : ℝ) : Vel → ℝ :=
  (Metric.ball (0 : Vel) (2 * R)).indicator (fun _ => (1 : ℝ))

private lemma velBallIndicator_integrable (R : ℝ) :
    Integrable (velBallIndicator R) volume := by
  have hi : IntegrableOn (fun _ : Vel => (1 : ℝ))
      (Metric.ball (0 : Vel) (2 * R)) volume :=
    integrableOn_const measure_ball_lt_top.ne
  exact (integrable_indicator_iff measurableSet_ball).mpr hi

private lemma velBallIndicator_nonneg (R : ℝ) (v : Vel) :
    0 ≤ velBallIndicator R v := by
  unfold velBallIndicator
  by_cases hv : v ∈ Metric.ball (0 : Vel) (2 * R) <;> simp [hv]

private lemma velBallIndicator_eq_one {R : ℝ} {v : Vel} (hv : ‖v‖ < 2 * R) :
    velBallIndicator R v = 1 := by
  have hm : v ∈ Metric.ball (0 : Vel) (2 * R) := by
    simpa only [Metric.mem_ball, dist_zero_right] using hv
  exact Set.indicator_of_mem hm _

private lemma velBallIndicator_integral {R : ℝ} (hR : 0 < R) :
    (∫ v : Vel, velBallIndicator R v) = (2 * R) ^ 3 * velUnitBallVolume := by
  unfold velBallIndicator
  rw [integral_indicator measurableSet_ball,
    vel_ball_integral_const (by positivity : 0 ≤ 2 * R), mul_one]

private noncomputable def pairMajorant (R : ℝ) (δ : Vel → ℝ) (p : Vel × Vel) : ℝ :=
  δ p.1 * velBallIndicator R p.2 + velBallIndicator R p.1 * δ p.2

private lemma pairMajorant_nonneg {δ : Vel → ℝ}
    (hδ : ∀ v, 0 ≤ δ v) (R : ℝ) (p : Vel × Vel) :
    0 ≤ pairMajorant R δ p :=
  add_nonneg (mul_nonneg (hδ _) (velBallIndicator_nonneg _ _))
    (mul_nonneg (velBallIndicator_nonneg _ _) (hδ _))

private lemma vel_tensor_aux {a b : Vel → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) :
    Integrable (fun p : Vel × Vel => a p.1 * b p.2) volume ∧
    (∫ p : Vel × Vel, a p.1 * b p.2) = (∫ v, a v) * (∫ v, b v) := by
  have ma := ha.aestronglyMeasurable.aemeasurable
  have mb := hb.aestronglyMeasurable.aemeasurable
  let a' := ma.mk a
  let b' := mb.mk b
  have ea : a =ᵐ[volume] a' := ma.ae_eq_mk
  have eb : b =ᵐ[volume] b' := mb.ae_eq_mk
  have ha' : Integrable a' volume := ha.congr ea
  have hb' : Integrable b' volume := hb.congr eb
  have ma' : Measurable a' := ma.measurable_mk
  have mb' : Measurable b' := mb.measurable_mk
  let F : Vel × Vel → ℝ := fun p => a' p.1 * b' p.2
  have hmF : Measurable F :=
    (ma'.comp measurable_fst).mul (mb'.comp measurable_snd)
  have e : (fun p : Vel × Vel => a p.1 * b p.2) =ᵐ[volume] F := by
    have hp := ae_both_prod (μ := (volume : Measure Vel))
      (ν := (volume : Measure Vel))
      (P := fun x => a x = a' x) (Q := fun y => b y = b' y) ea eb
    exact hp.mono fun p h => congrArg₂ (fun x y : ℝ => x * y) h.1 h.2
  have hiabs : Integrable (fun p => |F p|) (volume.prod volume) := by
    refine (nonneg_prod_integral volume volume (measurable_abs_real_comp hmF)
      (fun p => abs_nonneg (F p))).2.1.mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun x => ?_
      simp only [F, abs_mul]
      exact hb'.abs.const_mul |a' x|
    · simp only [F, abs_mul, integral_const_mul]
      exact ha'.abs.mul_const (∫ y, |b' y|)
  have hi : Integrable F (volume.prod volume) := by
    refine hiabs.mono' hmF.aestronglyMeasurable
      (Filter.Eventually.of_forall ?_)
    intro p
    exact le_of_eq (Real.norm_eq_abs _)
  refine ⟨hi.congr e.symm, ?_⟩
  rw [integral_congr_ae e, integral_congr_ae ea, integral_congr_ae eb]
  change (∫ p, F p ∂(volume.prod volume)) = _
  rw [real_prod_integral volume volume hmF hi]
  dsimp only [F]
  simp_rw [integral_const_mul, integral_mul_const]

private lemma pairMajorant_integrable {δ : Vel → ℝ}
    (hδ : Integrable δ volume) (R : ℝ) :
    Integrable (pairMajorant R δ) volume :=
  (vel_tensor_aux hδ (velBallIndicator_integrable R)).1.add
    (vel_tensor_aux (velBallIndicator_integrable R) hδ).1

private lemma integral_vel_tensor {a b : Vel → ℝ}
    (ha : Integrable a volume) (hb : Integrable b volume) :
    (∫ p : Vel × Vel, a p.1 * b p.2) = (∫ v, a v) * (∫ v, b v) := by
  exact (vel_tensor_aux ha hb).2

private lemma pairMajorant_integral {δ : Vel → ℝ}
    (hδ : Integrable δ volume) {R : ℝ} (hR : 0 < R) :
    (∫ p : Vel × Vel, pairMajorant R δ p) =
      2 * ((2 * R) ^ 3 * velUnitBallVolume) * (∫ v, δ v) := by
  have hi := velBallIndicator_integrable R
  unfold pairMajorant
  rw [integral_add (vel_tensor_aux hδ hi).1 (vel_tensor_aux hi hδ).1,
    integral_vel_tensor hδ hi, integral_vel_tensor hi hδ,
    velBallIndicator_integral hR]
  ring

private lemma pairMajorant_eq_difference {R : ℝ} {f g : Vel → ℝ} {p : Vel × Vel}
    (hp : ‖p.1‖ < 2 * R ∧ ‖p.2‖ < 2 * R) :
    pairMajorant R (fun v => |f v - g v|) p = pairDifference f g p := by
  unfold pairMajorant pairDifference
  rw [velBallIndicator_eq_one hp.1, velBallIndicator_eq_one hp.2, mul_one, one_mul]

private lemma postPair_integrable {H : Vel × Vel → ℝ}
    (hH : Integrable H volume) {ω : Vel} (hω : ‖ω‖ = 1) :
    Integrable (fun p : Vel × Vel => H (postPair p ω)) volume := by
  have hmp := measurePreserving_elasticCollisionEquiv ω hω
  first
  | exact hH.comp_measurePreserving hmp
  | exact hmp.integrable_comp_of_integrable hH

private lemma postPair_integral (H : Vel × Vel → ℝ) {ω : Vel} (hω : ‖ω‖ = 1) :
    (∫ p : Vel × Vel, H (postPair p ω)) = ∫ p : Vel × Vel, H p :=
  integral_elasticPostVel_eq hω (fun v w => H (v, w))

private lemma cut_pair_integral_bound {R K : ℝ} {F H : Vel × Vel → ℝ}
    {ω : Vel} (hω : ‖ω‖ = 1) (hK : 0 ≤ K)
    (hH : Integrable H volume) (hH0 : ∀ p, 0 ≤ H p)
    (hbound : ∀ p : Vel × Vel, ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R →
      |F p| ≤ K * (H (postPair p ω) + H p)) :
    let μ := volume.restrict (Metric.closedBall (0 : Vel) R)
    |∫ p, F p ∂(μ.prod μ)| ≤
      K * ((∫ p : Vel × Vel, H p) + ∫ p : Vel × Vel, H p) := by
  intro μ
  let B := Metric.closedBall (0 : Vel) R
  have hB : MeasurableSet B := measurableSet_closedBall
  have hμ : μ.prod μ = (volume : Measure (Vel × Vel)).restrict (B ×ˢ B) := by
    dsimp only [μ, B]
    rw [Measure.prod_restrict] <;> rfl
  have hp := postPair_integrable hH hω
  have hi := (hp.add hH).const_mul K
  rw [hμ, ← integral_indicator (hB.prod hB)]
  calc
    _ ≤ ∫ p : Vel × Vel, K * (H (postPair p ω) + H p) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hi (Filter.Eventually.of_forall ?_)
      intro p
      rw [Real.norm_eq_abs]
      by_cases h : p ∈ B ×ˢ B
      · rw [Set.indicator_of_mem h]
        have h1 : ‖p.1‖ ≤ R := by
          simpa only [B, Metric.mem_closedBall, dist_zero_right] using h.1
        have h2 : ‖p.2‖ ≤ R := by
          simpa only [B, Metric.mem_closedBall, dist_zero_right] using h.2
        exact hbound p ⟨h1, h2⟩
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact mul_nonneg hK (add_nonneg (hH0 _) (hH0 _))
    _ = _ := by
      rw [integral_const_mul, integral_add hp hH, postPair_integral H hω]

private lemma reg_pair_integral_bound {R l M : ℝ} {f g : Vel → ℝ}
    (hR : 0 < R) (hl : 0 < l) (hM : 0 ≤ M)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ M)
    (hδ : Integrable (fun v => |f v - g v|) volume)
    {ω : Vel} (hω : ‖ω‖ = 1) :
    let μ := volume.restrict (Metric.closedBall (0 : Vel) R)
    |∫ p, regIntegrand l f (p, ω) - regIntegrand l g (p, ω) ∂(μ.prod μ)| ≤
      (2 * R * (2 * M ^ 2 / l) * M) *
        (4 * ((2 * R) ^ 3 * velUnitBallVolume) * (∫ v, |f v - g v|)) := by
  intro μ
  let δ : Vel → ℝ := fun v => |f v - g v|
  let H := pairMajorant R δ
  let K := 2 * R * (2 * M ^ 2 / l) * M
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hH : Integrable H volume := pairMajorant_integrable hδ R
  have hH0 : ∀ p, 0 ≤ H p := pairMajorant_nonneg (fun v => abs_nonneg _) R
  have hbound (p : Vel × Vel) (hp : ‖p.1‖ ≤ R ∧ ‖p.2‖ ≤ R) :
      |regIntegrand l f (p, ω) - regIntegrand l g (p, ω)| ≤
        K * (H (postPair p ω) + H p) := by
    have hp' : ‖p.1‖ < 2 * R ∧ ‖p.2‖ < 2 * R :=
      ⟨by linarith [hp.1], by linarith [hp.2]⟩
    have hpost := postPair_cut_bound hR hp hω
    dsimp only [H, δ]
    rw [pairMajorant_eq_difference hpost, pairMajorant_eq_difference hp']
    exact regIntegrand_difference hR hl hM hf hg hp hω
  have h := cut_pair_integral_bound
    (F := fun p => regIntegrand l f (p, ω) - regIntegrand l g (p, ω))
    (R := R) hω hK hH hH0 hbound
  have hI : (∫ p : Vel × Vel, H p) =
      2 * ((2 * R) ^ 3 * velUnitBallVolume) * (∫ v, |f v - g v|) :=
    pairMajorant_integral hδ hR
  change |∫ p, regIntegrand l f (p, ω) - regIntegrand l g (p, ω) ∂(μ.prod μ)| ≤
    K * (4 * ((2 * R) ^ 3 * velUnitBallVolume) * (∫ v, |f v - g v|))
  refine le_trans h ?_
  rw [hI]
  exact le_of_eq (by ring)

private noncomputable def regLipschitzConstant (M : ℝ) : ℝ :=
  16 * M ^ 3 * (sphereSurfaceMeasure 3 Set.univ).toReal * velUnitBallVolume

private lemma regLipschitzConstant_nonneg {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ regLipschitzConstant M := by
  have hV := velUnitBallVolume_nonneg
  unfold regLipschitzConstant
  positivity

set_option maxHeartbeats 800000 in
private lemma reg_velocity_bound {R l M : ℝ} {f g : Vel → ℝ}
    (hR : 0 < R) (hl : 0 < l) (hM : 0 ≤ M)
    (hmf : Measurable f) (hmg : Measurable g)
    (hf : ∀ v, 0 ≤ f v ∧ f v ≤ M) (hg : ∀ v, 0 ≤ g v ∧ g v ≤ M)
    (hδ : Integrable (fun v => |f v - g v|) volume) :
    |regCollisionDissipation R l f - regCollisionDissipation R l g| ≤
      regLipschitzConstant M * (R ^ 4 / l) * (∫ v, |f v - g v|) := by
  let μ := volume.restrict (Metric.closedBall (0 : Vel) R)
  let ν := sphereSurfaceMeasure 3
  letI : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    dsimp only [μ]
    rw [Measure.restrict_apply_univ]
    exact measure_closedBall_lt_top
  obtain ⟨hi1, he1⟩ := reg_integral_representation μ rfl hR hl hmf hf
  obtain ⟨hi2, he2⟩ := reg_integral_representation μ rfl hR hl hmg hg
  let F : (Vel × Vel) × Vel → ℝ :=
    fun q => regIntegrand l f q - regIntegrand l g q
  have hi : Integrable F ((μ.prod μ).prod ν) := hi1.sub hi2
  let A := (2 * R * (2 * M ^ 2 / l) * M) *
    (4 * ((2 * R) ^ 3 * velUnitBallVolume) * (∫ v, |f v - g v|))
  have hmain : |∫ q, F q ∂((μ.prod μ).prod ν)| ≤
      (ν Set.univ).toReal * A := by
    have hmF : Measurable F :=
      (measurable_regIntegrand hmf l).sub (measurable_regIntegrand hmg l)
    rw [real_prod_integral_symm (μ.prod μ) ν hmF hi]
    calc
      _ ≤ ∫ _ω : Vel, A ∂ν := by
        rw [← Real.norm_eq_abs]
        refine norm_integral_le_of_norm_le (integrable_const A) ?_
        filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with ω hω
        rw [Real.norm_eq_abs]
        exact reg_pair_integral_bound hR hl hM hf hg hδ hω
      _ = _ := by rw [integral_const, Measure.real, smul_eq_mul]
  rw [he1, he2, ← mul_sub, ← integral_sub hi1 hi2, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  calc
    _ ≤ (1 / 8 : ℝ) * ((ν Set.univ).toReal * A) :=
      mul_le_mul_of_nonneg_left hmain (by norm_num)
    _ = _ := by
      dsimp only [ν, A, regLipschitzConstant]
      ring

private lemma measurable_velocity_section {g : ℝ → Vel → ℝ}
    (hg : Measurable (Function.uncurry g)) (x : ℝ) :
    Measurable (g x) :=
  hg.comp (measurable_const.prodMk measurable_id)

/-- **Section 5.3: Quantitative $L^1$ Lipschitz bound for regularized collision dissipation.** -/
theorem regDH_lipschitz {M0 : ℝ} (hM0 : 1 ≤ M0) :
    ∃ C > 0, ∀ {Rcut lam ε : ℝ} {S : Set ℝ} {g1 g2 : ℝ → Vel → ℝ},
      0 < Rcut → 0 < lam → 0 < ε → MeasurableSet S →
      Measurable (Function.uncurry g1) → Measurable (Function.uncurry g2) →
      (∀ x v, 0 ≤ g1 x v ∧ g1 x v ≤ M0) →
      (∀ x v, 0 ≤ g2 x v ∧ g2 x v ≤ M0) →
      Integrable (fun p : ℝ × Vel => |g1 p.1 p.2 - g2 p.1 p.2|) ((volume.restrict S).prod volume) →
      (∫ x in S, ε⁻¹ * |regCollisionDissipation Rcut lam (g1 x) -
          regCollisionDissipation Rcut lam (g2 x)|) ≤
        C * (Rcut ^ 4 / (ε * lam)) *
          (∫ p : ℝ × Vel, |g1 p.1 p.2 - g2 p.1 p.2| ∂((volume.restrict S).prod volume)) := by
  have hM : 0 ≤ M0 := by linarith
  let C := regLipschitzConstant M0 + 1
  have hC0 := regLipschitzConstant_nonneg hM
  have hC : 0 < C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Rcut lam ε S g1 g2 hR hl hε _hS hm1 hm2 hg1 hg2 hi
  let μ := volume.restrict S
  let δ : ℝ × Vel → ℝ := fun p => |g1 p.1 p.2 - g2 p.1 p.2|
  let d : ℝ → ℝ := fun x => ∫ v : Vel, |g1 x v - g2 x v|
  have hδ : Integrable δ (μ.prod volume) := hi
  have hmδ : Measurable δ := measurable_abs_real_comp (hm1.sub hm2)
  have h0δ (p : ℝ × Vel) : 0 ≤ δ p := abs_nonneg _
  have hp := nonneg_prod_integral μ volume hmδ h0δ
  have hd : Integrable d μ := (hp.2.1.mp hδ).2
  have hae : ∀ᵐ x ∂μ, Integrable (fun v : Vel => |g1 x v - g2 x v|) volume :=
    (hp.2.1.mp hδ).1
  have he : (∫ p, δ p ∂(μ.prod volume)) = ∫ x, d x ∂μ :=
    hp.2.2 hδ
  let K := C * (Rcut ^ 4 / (ε * lam))
  have hbound : ∀ᵐ x ∂μ,
      ε⁻¹ * |regCollisionDissipation Rcut lam (g1 x) -
        regCollisionDissipation Rcut lam (g2 x)| ≤ K * d x := by
    filter_upwards [hae] with x hx
    have hh := reg_velocity_bound hR hl hM
      (measurable_velocity_section hm1 x) (measurable_velocity_section hm2 x)
      (hg1 x) (hg2 x) hx
    have hd0 : 0 ≤ d x := integral_nonneg (fun v => abs_nonneg _)
    have hc : regLipschitzConstant M0 ≤ C := by
      dsimp only [C]
      linarith
    calc
      _ ≤ ε⁻¹ * (regLipschitzConstant M0 * (Rcut ^ 4 / lam) * d x) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = regLipschitzConstant M0 * (Rcut ^ 4 / (ε * lam)) * d x := by
        ring
      _ ≤ K * d x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hc (by positivity)) hd0
  change (∫ x, ε⁻¹ * |regCollisionDissipation Rcut lam (g1 x) -
      regCollisionDissipation Rcut lam (g2 x)| ∂μ) ≤
    K * (∫ p, δ p ∂(μ.prod volume))
  rw [he, ← integral_const_mul]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => mul_nonneg (by positivity) (abs_nonneg _))
    (hd.const_mul K) hbound

end HardSphereEuler
