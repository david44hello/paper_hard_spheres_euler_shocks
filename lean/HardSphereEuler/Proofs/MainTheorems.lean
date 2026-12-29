-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.MainTheoremsLargeBox
public import HardSphereEuler.Proofs.MainTheoremsUnitTorus
import Mathlib

/-!
# Section 5.2: Main Theorems 1.1 and 1.3 and Simultaneous Scaling-Limit Corollaries

Re-exports the three-branch Main Theorems `thm_large_box` (Theorem 1.1, v2 eqs. 1.15–1.20)
and `thm_unit_torus` (Theorem 1.3, v2 eqs. 1.21–1.24) from `MainTheoremsLargeBox` and
`MainTheoremsUnitTorus`, and proves explicit `Filter.Tendsto ... (𝓝 0)` simultaneous scaling-limit
corollaries (`thm_large_box_scaling_limits` and `thm_unit_torus_scaling_limits`, covering both
fixed `(T, L)` and slowly growing `T(n), L(n)` as in v2 Remark 1.2).
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace HardSphereEuler

private lemma tendsto_abs_log_pow_mul_rpow_zero' {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    Tendsto (fun x : ℝ => |Real.log x| ^ k * x ^ θ) (𝓝[>] 0) (𝓝 0) := by
  have hexp : Tendsto (fun u : ℝ => u ^ k * Real.exp (-(θ * u))) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
    have hscale : Tendsto (fun u : ℝ => θ * u) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hθ tendsto_id
    have hcomp := (h1.comp hscale).const_mul (θ ^ k)⁻¹
    rw [mul_zero] at hcomp
    refine hcomp.congr fun u => ?_
    simp only [Function.comp_apply, mul_pow]
    have hne : θ ^ k ≠ 0 := pow_ne_zero k hθ.ne'
    field_simp [hne]
  have hneg : Tendsto (fun x : ℝ => -Real.log x) (𝓝[>] 0) atTop :=
    tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero
  refine (hexp.comp hneg).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
  simp only [Function.comp_apply]
  have hlog_neg : Real.log x < 0 := Real.log_neg hx.1 hx.2
  rw [abs_of_neg hlog_neg, Real.rpow_def_of_pos hx.1]
  congr 2; ring

private lemma L_mul_exp_neg_le {c L ε : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (hε : 0 < ε) :
    L * Real.exp (-(c * L / ε)) ≤ ε / c := by
  have h1 : c * L / ε ≤ Real.exp (c * L / ε) := by
    have := Real.add_one_le_exp (c * L / ε); linarith
  have hexp_pos : 0 < Real.exp (c * L / ε) := Real.exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ hexp_pos hc]
  have h2 := mul_le_mul_of_nonneg_left h1 hε.le
  have h3 : ε * (c * L / ε) = L * c := by field_simp [hε.ne']
  linarith

/-- **Simultaneous scaling-limit corollary for Main Theorem 1.1 & Remark 1.2.**
For any sequence `(εHS, ε, ℓ, L, T)` obeying `LargeBoxWindow c L ε ℓ_eff εHS` with
`εHS → 0⁺`, `ε → 0⁺`, `ℓ → 0`, `omegaRate T ε → 0`, and `L ≥ 1` (covering both fixed `(T, L)`
and slowly growing `T(n), L(n) → ∞` as in Remark 1.2), ALL quantitative error bounds of
`thm_large_box` — the fixed-order `s`-particle Euler + initial-layer product bound (v2 eq. 1.17),
the positive-time pure-Maxwellian product bound on `[τ, T]` for every `τ > 0`, the 3D &
transversely averaged physical one-particle moment bound (v2 eq. 1.19), and the Euler-target
Chebyshev probability bound (v2 eq. 1.20) — converge explicitly to `0` (`Tendsto ... atTop (𝓝 0)`). -/
theorem thm_large_box_scaling_limits
    {c cbox clay δ0 θ Cprod Ctrans Cemp Chyd Mψ ζ : ℝ}
    (hc : 0 < c) (hcbox : 0 < cbox) (hclay : 0 < clay) (hθ : 0 < θ)
    {εHS ε ℓ ℓeff L T : ℕ → ℝ}
    (hwin : ∀ n, LargeBoxWindow c (L n) (ε n) (ℓeff n) (εHS n))
    (hL1 : ∀ n, 1 ≤ L n)
    (hℓeff1 : ∀ n, ℓeff n ≤ 1)
    (hεHS_tend : Tendsto εHS atTop (𝓝 0))
    (hε_tend : Tendsto ε atTop (𝓝 0))
    (hℓ_tend : Tendsto ℓ atTop (𝓝 0))
    (hω_tend : Tendsto (fun n => omegaRate (T n) (ε n)) atTop (𝓝 0)) :
    (∀ s : ℕ, Tendsto (fun n =>
        Cprod ^ s * ((εHS n) ^ θ + (s : ℝ) ^ 2 * (εHS n) ^ 3 +
          (s : ℝ) * (Real.exp (-(cbox * L n / ε n)) + (omegaRate (T n) (ε n) + ℓ n) * δ0)))
      atTop (𝓝 0)) ∧
    (∀ (s : ℕ) {τ : ℝ}, 0 < τ → Tendsto (fun n =>
        Cprod ^ s * ((εHS n) ^ θ + (s : ℝ) ^ 2 * (εHS n) ^ 3 +
          (s : ℝ) * (Real.exp (-(cbox * L n / ε n)) + (omegaRate (T n) (ε n) + ℓ n) * δ0 +
            Real.exp (-(clay * (τ / ε n))) * δ0)))
      atTop (𝓝 0)) ∧
    Tendsto (fun n =>
        Ctrans * (L n * |Real.log (εHS n)| * (εHS n) ^ θ +
          L n * Real.exp (-(cbox * L n / ε n)) + (omegaRate (T n) (ε n) + ℓ n) * δ0))
      atTop (𝓝 0) ∧
    Tendsto (fun n =>
        ζ⁻¹ ^ 2 * (6 * (Cemp * Mψ ^ 2 * |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) +
          2 * (Mψ * Chyd * (Real.exp (-(cbox * L n / ε n)) + (omegaRate (T n) (ε n) + ℓ n) * δ0)) ^ 2))
      atTop (𝓝 0) := by
  have hεHS_gt : Tendsto εHS atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hεHS_tend
      (Eventually.of_forall fun n => (hwin n).1)
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend
      (Eventually.of_forall fun n => (hwin n).2.2.1)
  have hεHS_rpow : Tendsto (fun n => (εHS n) ^ θ) atTop (𝓝 0) := by
    have h0 := (tendsto_abs_log_pow_mul_rpow_zero' hθ 0).comp hεHS_gt
    simpa only [Function.comp_def, pow_zero, one_mul] using h0
  have hεHS_cube : Tendsto (fun n => (εHS n) ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using hεHS_tend.pow 3
  have hεHS_log2 : Tendsto (fun n => |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) atTop (𝓝 0) :=
    (tendsto_abs_log_pow_mul_rpow_zero' hθ 2).comp hεHS_gt
  have hL_exp : Tendsto (fun n => L n * Real.exp (-(cbox * L n / ε n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by have := hL1 n; positivity)
      (fun n => L_mul_exp_neg_le hcbox (by linarith [hL1 n]) (hwin n).2.2.1) ?_
    simpa only [zero_div] using hε_tend.div_const cbox
  have hexp_box : Tendsto (fun n => Real.exp (-(cbox * L n / ε n))) atTop (𝓝 0) :=
    squeeze_zero (fun n => (Real.exp_pos _).le) (fun n => by
      have h1 := hL1 n
      have h2 := Real.exp_pos (-(cbox * L n / ε n))
      nlinarith only [h1, h2]) hL_exp
  have hL_log_rpow : Tendsto (fun n => L n * |Real.log (εHS n)| * (εHS n) ^ θ) atTop (𝓝 0) := by
    have hbound : ∀ᶠ n in atTop, L n * |Real.log (εHS n)| * (εHS n) ^ θ ≤
        (c + 1) * (|Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) := by
      filter_upwards [hεHS_gt.eventually (Ioo_mem_nhdsGT (show (0 : ℝ) < Real.exp (-1) by positivity))] with n hn
      have hε1 : ε n ≤ 1 := (hwin n).2.2.2.1
      have hℓp : 0 < ℓeff n := (hwin n).2.2.2.2.1
      have hℓ1 : ℓeff n ≤ 1 := hℓeff1 n
      have hεp : 0 < ε n := (hwin n).2.2.1
      have hwin_n := (hwin n).2.2.2.2.2
      have hL2 : (L n) ^ 2 ≤ c * Real.sqrt (Real.log |Real.log (εHS n)|) := by
        have hden_le : ε n * ℓeff n ≤ 1 := mul_le_one₀ hε1 hℓp.le hℓ1
        have hden_pos : 0 < ε n * ℓeff n := mul_pos hεp hℓp
        calc (L n) ^ 2 = (L n) ^ 2 / (ε n * ℓeff n) * (ε n * ℓeff n) := by field_simp [hden_pos.ne']
          _ ≤ (L n) ^ 2 / (ε n * ℓeff n) * 1 :=
              mul_le_mul_of_nonneg_left hden_le (by positivity)
          _ ≤ c * Real.sqrt (Real.log |Real.log (εHS n)|) := by linarith
      have hlog_ge1 : 1 ≤ |Real.log (εHS n)| := by
        have h1 : Real.log (εHS n) < -1 := by
          have := Real.log_lt_log hn.1 hn.2; rwa [Real.log_exp] at this
        rw [abs_of_neg (by linarith)]; linarith
      have hsqrt_le : Real.sqrt (Real.log |Real.log (εHS n)|) ≤ |Real.log (εHS n)| := by
        have hlog_le : Real.log |Real.log (εHS n)| ≤ |Real.log (εHS n)| := by
          have := Real.log_le_sub_one_of_pos (by linarith : 0 < |Real.log (εHS n)|); linarith
        have hsq : Real.log |Real.log (εHS n)| ≤ |Real.log (εHS n)| ^ 2 := by
          nlinarith only [hlog_le, hlog_ge1]
        exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by linarith))
      have hL_le_sq : L n ≤ (L n) ^ 2 := by nlinarith only [hL1 n]
      have hL_le : L n ≤ (c + 1) * |Real.log (εHS n)| := by
        have h1 : L n ≤ c * |Real.log (εHS n)| :=
          hL_le_sq.trans (hL2.trans (mul_le_mul_of_nonneg_left hsqrt_le hc.le))
        nlinarith only [h1, hlog_ge1]
      have hmul := mul_le_mul_of_nonneg_right hL_le
        (mul_nonneg (abs_nonneg (Real.log (εHS n))) (Real.rpow_nonneg (hwin n).1.le θ))
      calc L n * |Real.log (εHS n)| * (εHS n) ^ θ
          = L n * (|Real.log (εHS n)| * (εHS n) ^ θ) := by ring
        _ ≤ (c + 1) * |Real.log (εHS n)| * (|Real.log (εHS n)| * (εHS n) ^ θ) := hmul
        _ = (c + 1) * (|Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) := by ring
    refine squeeze_zero' (Eventually.of_forall fun n => by
      have := hL1 n; have := (hwin n).1; positivity) hbound ?_
    simpa only [mul_zero] using hεHS_log2.const_mul (c + 1)
  have hhyd_tend : Tendsto (fun n => Real.exp (-(cbox * L n / ε n)) + (omegaRate (T n) (ε n) + ℓ n) * δ0)
      atTop (𝓝 0) := by
    have h1 := (hω_tend.add hℓ_tend).mul_const δ0
    simpa only [add_zero, zero_mul] using hexp_box.add h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have h1 := (hεHS_rpow.add (hεHS_cube.const_mul ((s : ℝ) ^ 2))).add (hhyd_tend.const_mul (s : ℝ))
    simpa only [mul_zero, add_zero] using h1.const_mul (Cprod ^ s)
  · intro s τ hτ
    have hexp_lay : Tendsto (fun n => Real.exp (-(clay * (τ / ε n)))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n => τ / ε n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hτ (tendsto_inv_nhdsGT_zero.comp hε_gt)
      have hneg : Tendsto (fun n => -(clay * (τ / ε n))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hclay hdiv)
      exact Real.tendsto_exp_atBot.comp hneg
    have hhyd2 := hhyd_tend.add (hexp_lay.mul_const δ0)
    have h1 := (hεHS_rpow.add (hεHS_cube.const_mul ((s : ℝ) ^ 2))).add (hhyd2.const_mul (s : ℝ))
    simpa only [mul_zero, zero_mul, add_zero] using h1.const_mul (Cprod ^ s)
  · have h1 := (hL_log_rpow.add hL_exp).add ((hω_tend.add hℓ_tend).mul_const δ0)
    simpa only [mul_zero, zero_mul, add_zero] using h1.const_mul Ctrans
  · have ht1 : Tendsto (fun n => 6 * (Cemp * Mψ ^ 2 * |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ)) atTop (𝓝 0) := by
      have h := hεHS_log2.const_mul (6 * (Cemp * Mψ ^ 2))
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have ht2 : Tendsto (fun n => 2 * (Mψ * Chyd * (Real.exp (-(cbox * L n / ε n)) +
        (omegaRate (T n) (ε n) + ℓ n) * δ0)) ^ 2) atTop (𝓝 0) := by
      have h := ((hhyd_tend.const_mul (Mψ * Chyd)).pow 2).const_mul 2
      simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0)] using h
    simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul (ζ⁻¹ ^ 2)

/-- **Simultaneous scaling-limit corollary for Main Theorem 1.3 (fixed unit torus $\mathbb{T}^3$).**
For any fixed `T > 0` and sequence `(εHS, ε, ℓ)` with `εHS → 0⁺`, `ε → 0⁺`, `ℓ → 0` (covering both
`ℓ > 0` and `ℓ = 0` exact smooth data), ALL quantitative error bounds of `thm_unit_torus` — the
fixed-order `s`-particle Euler + periodic initial-layer product bound (v2 eq. 1.23), the
positive-time pure-Maxwellian product bound on `[τ, T]` for every `τ > 0`, the 3D physical
one-particle moment bound (Thm 1.3(ii)), and the Euler-target Chebyshev probability bound
(v2 eq. 1.24) — converge explicitly to `0` (`Tendsto ... atTop (𝓝 0)`). -/
theorem thm_unit_torus_scaling_limits
    {T γ clay δ0 θ Cprod Ctrans Cemp Chyd Mψ ζ : ℝ}
    (hT : 0 < T) (hγ : 0 < γ) (hclay : 0 < clay) (hθ : 0 < θ)
    {εHS ε ℓ : ℕ → ℝ}
    (hεHS_pos : ∀ n, 0 < εHS n) (hε_pos : ∀ n, 0 < ε n)
    (hεHS_tend : Tendsto εHS atTop (𝓝 0))
    (hε_tend : Tendsto ε atTop (𝓝 0))
    (hℓ_tend : Tendsto ℓ atTop (𝓝 0)) :
    (∀ s : ℕ, Tendsto (fun n =>
        Cprod ^ s * ((εHS n) ^ θ + (s : ℝ) ^ 2 * (εHS n) ^ 3 +
          (s : ℝ) * (Real.exp (-((γ * T + 1) / ε n)) + (omegaRate T (ε n) + ℓ n) * δ0)))
      atTop (𝓝 0)) ∧
    (∀ (s : ℕ) {τ : ℝ}, 0 < τ → Tendsto (fun n =>
        Cprod ^ s * ((εHS n) ^ θ + (s : ℝ) ^ 2 * (εHS n) ^ 3 +
          (s : ℝ) * (Real.exp (-((γ * T + 1) / ε n)) + (omegaRate T (ε n) + ℓ n) * δ0 +
            Real.exp (-(clay * (τ / ε n))) * δ0)))
      atTop (𝓝 0)) ∧
    Tendsto (fun n =>
        Ctrans * (|Real.log (εHS n)| * (εHS n) ^ θ +
          Real.exp (-((γ * T + 1) / ε n)) + (omegaRate T (ε n) + ℓ n) * δ0))
      atTop (𝓝 0) ∧
    Tendsto (fun n =>
        ζ⁻¹ ^ 2 * (6 * (Cemp * Mψ ^ 2 * |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) +
          2 * (Mψ * Chyd * (Real.exp (-((γ * T + 1) / ε n)) + (omegaRate T (ε n) + ℓ n) * δ0)) ^ 2))
      atTop (𝓝 0) := by
  have hεHS_gt : Tendsto εHS atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hεHS_tend (Eventually.of_forall hεHS_pos)
  have hε_gt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hε_tend (Eventually.of_forall hε_pos)
  have hεHS_rpow : Tendsto (fun n => (εHS n) ^ θ) atTop (𝓝 0) := by
    have h0 := (tendsto_abs_log_pow_mul_rpow_zero' hθ 0).comp hεHS_gt
    simpa only [Function.comp_def, pow_zero, one_mul] using h0
  have hεHS_cube : Tendsto (fun n => (εHS n) ^ 3) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 3 ≠ 0)] using hεHS_tend.pow 3
  have hεHS_log1 : Tendsto (fun n => |Real.log (εHS n)| * (εHS n) ^ θ) atTop (𝓝 0) := by
    have h1 := (tendsto_abs_log_pow_mul_rpow_zero' hθ 1).comp hεHS_gt
    simpa only [Function.comp_def, pow_one] using h1
  have hεHS_log2 : Tendsto (fun n => |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ) atTop (𝓝 0) :=
    (tendsto_abs_log_pow_mul_rpow_zero' hθ 2).comp hεHS_gt
  have hω_tend : Tendsto (fun n => omegaRate T (ε n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by unfold omegaRate; exact le_min hT.le (by have := hε_pos n; positivity))
      (fun n => by unfold omegaRate; exact min_le_right _ _) ?_
    have h1 : Tendsto (fun n => (ε n) ^ ((1 : ℝ) / 4)) atTop (𝓝 0) := by
      have h0 := (tendsto_abs_log_pow_mul_rpow_zero' (show (0 : ℝ) < 1 / 4 by norm_num) 0).comp hε_gt
      simpa only [Function.comp_def, pow_zero, one_mul] using h0
    simpa only [mul_zero] using h1.const_mul (T ^ ((3 : ℝ) / 4))
  have hexp_unit : Tendsto (fun n => Real.exp (-((γ * T + 1) / ε n))) atTop (𝓝 0) := by
    have hpos : 0 < γ * T + 1 := by positivity
    have hdiv : Tendsto (fun n => (γ * T + 1) / ε n) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hpos (tendsto_inv_nhdsGT_zero.comp hε_gt)
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hdiv)
  have hhyd_tend : Tendsto (fun n => Real.exp (-((γ * T + 1) / ε n)) + (omegaRate T (ε n) + ℓ n) * δ0)
      atTop (𝓝 0) := by
    have h1 := (hω_tend.add hℓ_tend).mul_const δ0
    simpa only [add_zero, zero_mul] using hexp_unit.add h1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have h1 := (hεHS_rpow.add (hεHS_cube.const_mul ((s : ℝ) ^ 2))).add (hhyd_tend.const_mul (s : ℝ))
    simpa only [mul_zero, add_zero] using h1.const_mul (Cprod ^ s)
  · intro s τ hτ
    have hexp_lay : Tendsto (fun n => Real.exp (-(clay * (τ / ε n)))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n => τ / ε n) atTop atTop :=
        Filter.Tendsto.const_mul_atTop hτ (tendsto_inv_nhdsGT_zero.comp hε_gt)
      have hneg : Tendsto (fun n => -(clay * (τ / ε n))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (Filter.Tendsto.const_mul_atTop hclay hdiv)
      exact Real.tendsto_exp_atBot.comp hneg
    have hhyd2 := hhyd_tend.add (hexp_lay.mul_const δ0)
    have h1 := (hεHS_rpow.add (hεHS_cube.const_mul ((s : ℝ) ^ 2))).add (hhyd2.const_mul (s : ℝ))
    simpa only [mul_zero, zero_mul, add_zero] using h1.const_mul (Cprod ^ s)
  · have h1 := (hεHS_log1.add hexp_unit).add ((hω_tend.add hℓ_tend).mul_const δ0)
    simpa only [mul_zero, zero_mul, add_zero] using h1.const_mul Ctrans
  · have ht1 : Tendsto (fun n => 6 * (Cemp * Mψ ^ 2 * |Real.log (εHS n)| ^ 2 * (εHS n) ^ θ)) atTop (𝓝 0) := by
      have h := hεHS_log2.const_mul (6 * (Cemp * Mψ ^ 2))
      rw [mul_zero] at h
      exact h.congr fun n => by ring
    have ht2 : Tendsto (fun n => 2 * (Mψ * Chyd * (Real.exp (-((γ * T + 1) / ε n)) +
        (omegaRate T (ε n) + ℓ n) * δ0)) ^ 2) atTop (𝓝 0) := by
      have h := ((hhyd_tend.const_mul (Mψ * Chyd)).pow 2).const_mul 2
      simpa only [mul_zero, zero_pow (by decide : 2 ≠ 0)] using h
    simpa only [add_zero, mul_zero] using (ht1.add ht2).const_mul (ζ⁻¹ ^ 2)

end HardSphereEuler
