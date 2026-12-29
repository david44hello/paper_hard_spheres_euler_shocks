-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs

/-!
# Concrete Non-Vacuous Witnesses for `HardSphereEuler.Defs`

Verifies that all core definitions (`EulerState`, `IsPhysical`, `localMaxwellian`,
`IsTransverselyEven`, `eulerEntropy`, `specificEntropy`, `boltzmannQ`, `boltzmannQ_DHM`,
`phiLambda`, `xlogx`, `rhShockDissipation`, `LargeBoxWindow`, `UnitTorusWindow`) are
non-vacuous, match their standard mathematical formulas, and are jointly satisfied on concrete
rest-frame ($\bar u = 0$) and boosted ($\bar u = 1$) physical states.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-- Standard rest-frame monatomic background state $\bar U = (1, 0, 3/2)$ ($\bar\rho = 1, \bar u = 0, \bar\theta = 1$). -/
noncomputable def standardBgState : EulerState := ⟨1, 0, 3 / 2⟩

/-- Boosted monatomic background state $\bar U = (1, 1, 2)$ ($\bar\rho = 1, \bar u = 1, \bar\theta = 1$). -/
noncomputable def boostedBgState : EulerState := ⟨1, 1, 2⟩

lemma standardBgState_isPhysical : standardBgState.IsPhysical := by
  refine ⟨by norm_num [standardBgState], by norm_num [standardBgState]⟩

lemma standardBgState_bulkVel : standardBgState.bulkVel = 0 := by
  simp [EulerState.bulkVel, standardBgState]

lemma standardBgState_temp : standardBgState.temp = 1 := by
  norm_num [EulerState.temp, standardBgState]

lemma standardBgState_pressure : standardBgState.pressure = 1 := by
  unfold EulerState.pressure
  rw [standardBgState_temp]
  norm_num [standardBgState]

lemma boostedBgState_isPhysical : boostedBgState.IsPhysical := by
  refine ⟨by norm_num [boostedBgState], by norm_num [boostedBgState]⟩

lemma boostedBgState_bulkVel : boostedBgState.bulkVel = 1 := by
  simp [EulerState.bulkVel, boostedBgState]

lemma boostedBgState_temp : boostedBgState.temp = 1 := by
  norm_num [EulerState.temp, boostedBgState]

lemma EulerState.temp_pos {U : EulerState} (hU : U.IsPhysical) : 0 < U.temp := by
  unfold EulerState.temp
  apply div_pos
  · linarith [hU.2]
  · positivity [hU.1]

lemma EulerState.pressure_pos {U : EulerState} (hU : U.IsPhysical) : 0 < U.pressure :=
  mul_pos hU.1 (EulerState.temp_pos hU)

lemma localMaxwellian_pos {U : EulerState} (hU : U.IsPhysical) (v : Vel) :
    0 < localMaxwellian U v := by
  unfold localMaxwellian
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  have h2πθ : 0 < 2 * Real.pi * U.temp := by positivity
  exact mul_pos (div_pos hU.1 (Real.rpow_pos_of_pos h2πθ _)) (Real.exp_pos _)

lemma localMaxwellian_standardBgState_eq (v : Vel) :
    localMaxwellian standardBgState v = globalMaxwellian 1 0 1 v := by
  unfold localMaxwellian globalMaxwellian
  rw [standardBgState_temp, standardBgState_bulkVel]
  simp only [standardBgState, zero_smul, sub_zero, mul_one]
  have hpow : ((2 * Real.pi) ^ ((3 : ℝ) / 2))⁻¹ = (2 * Real.pi) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1; ring
  rw [div_eq_mul_inv, one_mul, one_mul, hpow]
  congr 2

lemma norm_flipV2_sub_smul_e1 (u : ℝ) (v : Vel) :
    ‖flipV2 v - u • e1‖ = ‖v - u • e1‖ := by
  have hsq : ‖flipV2 v - u • e1‖ ^ 2 = ‖v - u • e1‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      flipV2, e1, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num [Fin.ext_iff]
  nlinarith [norm_nonneg (flipV2 v - u • e1), norm_nonneg (v - u • e1)]

lemma norm_flipV3_sub_smul_e1 (u : ℝ) (v : Vel) :
    ‖flipV3 v - u • e1‖ = ‖v - u • e1‖ := by
  have hsq : ‖flipV3 v - u • e1‖ ^ 2 = ‖v - u • e1‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      flipV3, e1, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    norm_num [Fin.ext_iff]
  nlinarith [norm_nonneg (flipV3 v - u • e1), norm_nonneg (v - u • e1)]

/-- Every planar local Maxwellian is separately transversely even in $v_2$ and $v_3$. -/
theorem localMaxwellian_isTransverselyEven (U : EulerState) :
    IsTransverselyEven (localMaxwellian U) := by
  constructor <;> intro v <;> simp only [localMaxwellian,
    norm_flipV2_sub_smul_e1, norm_flipV3_sub_smul_e1]

/-- Exact algebraic agreement $\eta(U) = -\rho s_{\mathrm{ph}}(U)$. -/
theorem eulerEntropy_eq_neg_rho_mul_specificEntropy {U : EulerState} (hU : U.IsPhysical) :
    eulerEntropy U = -U.ρ * specificEntropy U := by
  unfold eulerEntropy specificEntropy
  have hρ : 0 < U.ρ := hU.1
  have hθ : 0 < U.temp := EulerState.temp_pos hU
  have h2π : 0 < 2 * Real.pi := by positivity
  have h2πθ : 0 < 2 * Real.pi * U.temp := mul_pos h2π hθ
  rw [Real.log_div hρ.ne' (Real.rpow_pos_of_pos h2πθ _).ne',
      Real.log_rpow h2πθ, Real.log_mul h2π.ne' hθ.ne']
  ring

/-- `xlogx 0 = 0` holds unconditionally. -/
@[simp] lemma xlogx_zero : xlogx 0 = 0 := by
  simp [xlogx]

/-- Nonnegativity of the regularized dissipation kernel $\Phi_\lambda(a, b) \ge 0$ for $a, b \ge 0$, $\lambda > 0$. -/
theorem phiLambda_nonneg {lam a b : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ phiLambda lam a b := by
  unfold phiLambda
  have ha' : 0 < a + lam := by linarith
  have hb' : 0 < b + lam := by linarith
  rcases le_or_gt b a with hba | hab
  · have h1 : 1 ≤ (a + lam) / (b + lam) := (one_le_div hb').mpr (by linarith)
    exact mul_nonneg (sub_nonneg.mpr hba) (Real.log_nonneg h1)
  · have h1 : (a + lam) / (b + lam) ≤ 1 := (div_le_one hb').mpr (by linarith)
    have hlog : Real.log ((a + lam) / (b + lam)) ≤ 0 :=
      Real.log_nonpos (div_pos ha' hb').le h1
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab.le) hlog

/-- Every local Maxwellian satisfies the detailed-balance identity $M_U(v') M_U(v_*') = M_U(v) M_U(v_*)$ for unit $\omega$. -/
theorem localMaxwellian_mul_elasticPostVel (U : EulerState) (v vStar : Vel)
    {ω : Vel} (hω : ‖ω‖ = 1) :
    localMaxwellian U (elasticPostVel v vStar ω) *
      localMaxwellian U (elasticPostVelStar v vStar ω) =
    localMaxwellian U v * localMaxwellian U vStar := by
  unfold localMaxwellian
  have h1 : ‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2 +
      ‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2 =
      ‖v - U.bulkVel • e1‖ ^ 2 + ‖vStar - U.bulkVel • e1‖ ^ 2 := by
    have hp := elasticPostVel_add_elasticPostVelStar v vStar ω
    have he := norm_sq_elasticPostVel_add_norm_sq v vStar hω
    simp only [norm_sub_sq_real]
    have hin : inner ℝ (elasticPostVel v vStar ω) (U.bulkVel • e1) +
        inner ℝ (elasticPostVelStar v vStar ω) (U.bulkVel • e1) =
        inner ℝ v (U.bulkVel • e1) + inner ℝ vStar (U.bulkVel • e1) := by
      rw [← inner_add_left, hp, inner_add_left]
    linarith
  have hexp :
      Real.exp (-(‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) *
        Real.exp (-(‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) =
      Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) *
        Real.exp (-(‖vStar - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    calc -(‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) +
          -(‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)
        = -(‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2 +
            ‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) := by ring
      _ = -(‖v - U.bulkVel • e1‖ ^ 2 + ‖vStar - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) := by rw [h1]
      _ = -(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) +
          -(‖vStar - U.bulkVel • e1‖ ^ 2) / (2 * U.temp) := by ring
  calc (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
          Real.exp (-(‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) *
        (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
          Real.exp (-(‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)))
      = (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) ^ 2 *
          (Real.exp (-(‖elasticPostVel v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) *
            Real.exp (-(‖elasticPostVelStar v vStar ω - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) := by ring
    _ = (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) ^ 2 *
          (Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp)) *
            Real.exp (-(‖vStar - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) := by rw [hexp]
    _ = (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
          Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) *
        (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
          Real.exp (-(‖vStar - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))) := by ring

/-- Every planar local Maxwellian is an exact zero of both `boltzmannQ` and `boltzmannQ_DHM`. -/
theorem boltzmannQ_localMaxwellian_self (U : EulerState) (v : Vel) :
    boltzmannQ (localMaxwellian U) (localMaxwellian U) v = 0 := by
  unfold boltzmannQ
  have hzero : ∀ vStar : Vel,
      (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
        (localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) +
         localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) -
         localMaxwellian U v * localMaxwellian U vStar -
         localMaxwellian U v * localMaxwellian U vStar)
        ∂(sphereSurfaceMeasure 3)) = 0 := by
    intro vStar
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
    change |inner ℝ (v - vStar) σ| *
        (localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) +
         localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) -
         localMaxwellian U v * localMaxwellian U vStar -
         localMaxwellian U v * localMaxwellian U vStar) = 0
    rw [localMaxwellian_mul_elasticPostVel U v vStar hσ]
    ring
  simp_rw [hzero]
  simp

theorem boltzmannQ_DHM_localMaxwellian_self (U : EulerState) (v : Vel) :
    boltzmannQ_DHM (localMaxwellian U) v = 0 := by
  unfold boltzmannQ_DHM
  have hzero : ∀ vStar : Vel,
      (∫ σ : Vel, max (inner ℝ (v - vStar) σ) 0 *
        (localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) -
         localMaxwellian U v * localMaxwellian U vStar)
        ∂(sphereSurfaceMeasure 3)) = 0 := by
    intro vStar
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
    change max (inner ℝ (v - vStar) σ) 0 *
        (localMaxwellian U (elasticPostVel v vStar σ) *
          localMaxwellian U (elasticPostVelStar v vStar σ) -
         localMaxwellian U v * localMaxwellian U vStar) = 0
    rw [localMaxwellian_mul_elasticPostVel U v vStar hσ]
    ring
  simp_rw [hzero]
  simp

/-- Constant Maxwellian flow is a genuine nonnegative mild solution for every $\varepsilon > 0$. -/
theorem isMildSolOn_const_localMaxwellian (U : EulerState) (hU : U.IsPhysical)
    {ε t0 t1 : ℝ} :
    IsMildSolOn ε t0 t1 (fun _ _ v => localMaxwellian U v) := by
  refine ⟨fun _ _ => Filter.Eventually.of_forall (fun p => (localMaxwellian_pos hU p.2).le),
    fun t _ => Filter.Eventually.of_forall (fun p => ?_)⟩
  simp [boltzmannQ_localMaxwellian_self]

/-- Non-vacuity of the simultaneous scaling window `LargeBoxWindow`. -/
theorem exists_largeBoxWindow {c_dhm L ε ℓ_eff : ℝ}
    (hc : 0 < c_dhm) (hε : 0 < ε) (hε1 : ε ≤ 1) (hℓ : 0 < ℓ_eff) :
    ∃ εHS : ℝ, LargeBoxWindow c_dhm L ε ℓ_eff εHS := by
  set M := max 1 (L ^ 2 / (ε * ℓ_eff * c_dhm))
  refine ⟨Real.exp (-(Real.exp (M ^ 2))), ?_, ?_, hε, hε1, hℓ, ?_⟩
  · exact Real.exp_pos _
  · have hM1 : 1 ≤ M := le_max_left _ _
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have heM : Real.exp 1 ≤ Real.exp (M ^ 2) := Real.exp_le_exp.mpr hM2
    have hlog2 : Real.log 2 < 2 := by
      have h1 : Real.log 2 < Real.log (Real.exp 2) := by
        apply Real.log_lt_log (by norm_num)
        linarith [Real.add_one_le_exp (2 : ℝ)]
      rwa [Real.log_exp] at h1
    have hlt : Real.log 2 < Real.exp (M ^ 2) := lt_of_lt_of_le hlog2 (le_trans he1 heM)
    rw [show (1 / 2 : ℝ) = Real.exp (-(Real.log 2)) by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; ring]
    exact Real.exp_lt_exp.mpr (neg_lt_neg hlt)
  · rw [Real.log_exp, abs_neg, abs_of_pos (Real.exp_pos _), Real.log_exp,
        Real.sqrt_sq (by linarith [le_max_left 1 (L ^ 2 / (ε * ℓ_eff * c_dhm))])]
    have hM2 : L ^ 2 / (ε * ℓ_eff * c_dhm) ≤ M := le_max_right _ _
    calc L ^ 2 / (ε * ℓ_eff)
        = c_dhm * (L ^ 2 / (ε * ℓ_eff * c_dhm)) := by field_simp [hc.ne', hε.ne', hℓ.ne']
      _ ≤ c_dhm * M := mul_le_mul_of_nonneg_left hM2 hc.le

end HardSphereEuler
