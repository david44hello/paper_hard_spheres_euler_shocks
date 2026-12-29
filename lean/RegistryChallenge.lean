-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs

/-!
# Planar Hard-Sphere Boltzmann Exterior Decay and Gaussian Bounds (Registry Challenge)

Specification of the eleven compared theorems (Lemma 3.1, Corollary 3.2,
Proposition 3.3, Theorem 1.5(i), Proposition 4.2, Theorem 4.1, Lemma 4.3, Theorem 4.4,
Theorem 1.5(i)–(iii), Main Theorem 1.1, and Main Theorem 1.3) from *Hilbert's (1900) Sixth Problem:
Reversible 3D Hard Spheres Yield Small-Variation Planar Euler Shocks*
(Version 2, December 29, 2026, https://doi.org/10.5281/zenodo.25747536; concept DOI
https://doi.org/10.5281/zenodo.25736537). Theorem numbers as in version 2 of the paper.

Five of the eleven theorems (`lem_ext_decay`, `cor_int_cone`, `prop_nonneg`, `thm_slab_contraction`,
`lem_gauss_lower`) use no external preprint structure; four (`prop_noneq_gauss`,
`thm_kinetic_bridge_part1`, `thm_unit_gluing`, `thm_kinetic_bridge`) take the explicit structure
`HardSphereEuler.CK2026WholeLine` bundling the whole-line constants, solution maps, and cited
estimates of Chen–Kim (`arXiv:2612.37304v1`); and two (`thm_large_box`, `thm_unit_torus`) take
both `CK2026WholeLine` and `HardSphereEuler.DHM2025Input` (Deng–Hani–Ma, `arXiv:2503.01800v1`).
See `CLAIM_MAP.tsv`, `README.md`, and `WHAT_TO_READ.md` for exact scope qualifications.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff Classical

namespace HardSphereEuler

/-- **Lemma 3.1 (Pointwise Gaussian exponential exterior decay outside $|x_1| > R_0 + \Lambda t$, eq. 3.4).**
Unconditional (uses no external preprint structure). For small perturbations (`0 ≤ B0 ≤ Bmax`)
vanishing initially for `|x_1| > R0`, holds for arbitrary background velocity $\bar u \in \mathbb{R}$,
uniformly in $t \ge 0$ and $\varepsilon \in (0, 1]$, with existential `Λ0, Bmax > 0`. -/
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
  sorry

/-- **Corollary 3.2 (Interior-cone exponential localization for differences of mild solutions, eq. 3.13).**
Unconditional (uses no external preprint structure). For two small Gaussian mild solutions
(`0 ≤ B0 ≤ Bmax`) agreeing initially on `|x_1| ≤ M0`, holds for arbitrary background velocity
$\bar u \in \mathbb{R}$, uniformly in $t \in [0, T]$ and $\varepsilon \in (0, 1]$, with existential
`Λ0, Bmax > 0`. -/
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
  sorry

/-- **Proposition 3.3 (Global pointwise Gaussian bound and mollified initial gradient bound, eqs. 3.15–3.16).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δstar, Cstar` may depend on `ck`).
For transversely even small data (`δ, δq ≤ δstar`), Part (i) states the outer uniform Gaussian
bound of eq. (3.15) (omitting the intermediate $L^\infty_{t,x} H$ middle term and separate
mollified-datum restatement). Part (ii) states the spatial gradient bound eq. (3.16) for
`0 < ℓ ≤ 1` assuming a pointwise Gaussian bound on `F0` (stronger than an essential bound). -/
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
  sorry

/-- **Theorem 1.5(i) (Exterior decay and non-equilibrium Gaussian upgrade, v2 eq. 1.35).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δ0, Λ, C` may depend on `ck`).
Covers all three v2 cases: (1) Case (a) prepared Maxwellian data (`ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (b) general non-equilibrium data (`ℓ ∈ [0, 1]`), and (3) Case (a) exact unmollified
Maxwellian data (`ℓ = 0`) directly from raw `HasSmallBV`. -/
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
  sorry

/-- **Lemma 4.3 (Unshifted two-sided spreading Gaussian bound with $q' = \frac{3}{4}q$, v2 eq. 4.16).**
Unconditional (uses no external preprint structure). Only the unshifted two-sided bound (v2 eq. 4.16)
is stated here (not the shifted form v2 eq. 4.15). -/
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
  sorry

/-- **Proposition 4.2 (Nonnegativity of small Gaussian signed integral solutions, v2 eq. 4.14).** -/
theorem prop_nonneg {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let μ := localMaxwellian Ubar
    ∃ ρstar > 0, ∀ {L T ε : ℝ}, 0 < L → 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F : ℝ → ℝ → Vel → ℝ},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSpatiallyPeriodic L F →
        IsSignedIntegralSolOn ε 0 T F →
        (∀ᵐ p : ℝ × Vel, 0 ≤ F 0 p.1 p.2) →
        (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ ρstar) →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, 0 ≤ F t p.1 p.2 := by
  sorry

/-- **Theorem 4.1 (Nonlinear periodic-slab defect contraction on $\mathbb{T}^1_L$, eqs. 4.5–4.7).** -/
theorem thm_slab_contraction {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let μ := localMaxwellian Ubar
    let κ := nuLowerConst Ubar / 2
    let cbox := κ / 4
    ∃ γ > 0, ∃ δstar > 0, ∃ Mmax > 0, ∃ C1 > 0, ∃ C2 > 0,
      4 * Mmax ≤ δstar ∧
      ∀ {Λ R0 T L ε M1 : ℝ},
        0 < Λ → 0 < R0 → 0 < T → 0 < ε → ε ≤ 1 → 0 ≤ M1 → M1 ≤ Mmax →
        4 * R0 + (4 * Λ + 4 * γ / κ) * T + 2 / κ ≤ L →
        ∀ {g : ℝ → ℝ → Vel → ℝ},
          Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) →
          IsMildSolOn ε 0 T (fun t x v => μ v + g t x v) →
          (∀ t x, IsTransverselyEven (g t x)) →
          (∀ᵐ p : ℝ × Vel, R0 < |p.1| → g 0 p.1 p.2 = 0) →
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * |g t p.1 p.2| ≤
              M1 * Real.exp (-(extConeWeight κ R0 Λ t p.1 / ε))) →
          let gTilde := periodizedSum L g
          let Ftilde := fun t x v => μ v + gTilde t x v
          -- Part (i): absolute convergence of the periodized series, 3 M1 bound, periodicity & trace
          IsSpatiallyPeriodic L Ftilde ∧
          (∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 → Ftilde 0 p.1 p.2 = μ p.2 + g 0 p.1 p.2) ∧
          (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
            Summable (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ∧
            (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ≤ 3 * M1 ∧
            weightQ q Ubar.bulkVel p.2 * |gTilde t p.1 p.2| ≤ 3 * M1) ∧
          -- Part (ii): defect contraction, nonnegativity, uniqueness, conservation & comparison
          ∃ Fper : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic L Fper ∧
            IsMildSolOn ε 0 T Fper ∧
            (∀ t x, IsTransverselyEven (Fper t x)) ∧
            (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = Ftilde 0 p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ 4 * M1 ∧
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - Ftilde t p.1 p.2| ≤
                4 * C1 * M1 ^ 2 * Real.exp (-((γ * T + 2 * cbox * L + 1) / ε))) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - (μ p.2 + g t p.1 p.2)| ≤
                C2 * M1 * Real.exp (-((γ * T + cbox * L + 1 / 2) / ε))) ∧
            (∀ F' : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => F' p.1 p.2.1 p.2.2) →
              IsSpatiallyPeriodic L F' →
              IsSignedIntegralSolOn ε 0 T F' →
              (∀ᵐ p : ℝ × Vel, F' 0 p.1 p.2 = Ftilde 0 p.1 p.2) →
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - μ p.2| ≤ δstar) →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, F' t p.1 p.2 = Fper t p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, Fper 0 x v) ∧
              (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * Fper 0 x v) ∧
              (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * Fper t x v) =
                (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * Fper 0 x v)) := by
  sorry

/-- **Theorem 4.4 (Fixed-unit-torus $1$-periodic gluing, conservation, and periodic local Euler semigroup, v2 eqs. 4.17–4.18).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` (constants `δ0, δstar, Λ, γ, C, Cstar` may depend
on `ck`). Covers all three v2 cases: (1) Case (a) prepared Maxwellian (`ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (b) non-equilibrium (`ℓ ∈ [0, 1]`), and (3) Case (a) exact unmollified Maxwellian (`ℓ = 0`)
directly from raw `HasSmallPeriodicBV`. Proves 1-periodic mild existence, uniqueness, conservation,
exponential agreement with `FM` on `[-1, 2]`, and Theorem 4.4(ii) existence, agreement with
`UM` on `[-1, 2]`, and uniqueness of `Uper` in `IsPeriodicLocalEulerSol` (production-measure
identity is proved separately as a local test-function distributional identity). -/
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
  sorry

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
  sorry

/-- **Main Theorem 1.1 (Compressible Euler flows with shocks on large periodic boxes $\mathbb{T}^3_L$, v2 eqs. 1.15–1.20).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` and `dhm : DHM2025Input D n0 (T / L)`.
Covers all three v2 cases: (1) Case (b) general non-equilibrium data (`F0`, `ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (a) prepared Maxwellian data (`U0`, `ℓ ∈ [ℓ0 * ε, 1]`), and (3) Case (a) exact smooth
unmollified Maxwellian data (`U0`, `ℓ = 0`, `r ∈ (0, 1]`, assuming everywhere `DifferentiableAt`
with `|deriv ρ| + |deriv m| + |deriv E| ≤ r⁻¹ * δ0` rather than a weak `W^{1,∞}` `r⁻¹ TV` bound).
In every branch proves masked propagation of chaos (v2 eq. 1.16), fixed-order `s`-particle Euler +
initial-layer product bound (v2 eq. 1.17; plus positive-time pure-Maxwellian decay in Branch 1),
weighted 1-particle moment error (v2 eq. 1.18), 3D and transversely averaged physical 1-particle
moment bounds vs `K_t U_0` (v2 eq. 1.19), genuine `Measurable` + `Integrable` empirical $L^2$
variance (v2 Prop. 5.3(i)), macroscopic Boltzmann $L^1$ moments, and the explicit Euler-target
Chebyshev probability bound (v2 eq. 1.20). -/
theorem thm_large_box {Ω : Type*} [MeasurableSpace Ω]
    {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp)))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    let κ := nuLowerConst Ubar / 2
    let cbox := κ / 4
    let βDHM := 1 / (8 * Ubar.temp)
    ∃ δ0 > 0, ∃ Cstar > 0, ∃ C > 0, ∃ Cmom > 0, ∃ Cemp > 0, ∃ Chyd > 0, ∃ Cprod > 0, ∃ Ctrans > 0,
      ∀ {θ : ℝ} {cDHM : ℝ → ℝ}, 0 < θ → θ ≤ 1 → (∀ b > 0, 0 < cDHM b) →
      -- Branch 1: Case (b) General non-equilibrium data, ℓ ∈ [ℓ0 * ε, 1]
      (∀ {R T L ε ℓ : ℝ} {F0 : ℝ → Vel → ℝ} {D : HardSphereData Ω},
        0 < R → 0 < T → Cstar * (T + R + 1) ≤ L →
        0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        Measurable (Function.uncurry F0) →
        (∀ x, IsTransverselyEven (F0 x)) →
        (∀ x v, 0 ≤ F0 x v) →
        (∀ x, R < |x| → ∀ v, F0 x v = μ v) →
        HasSmallKineticData μ (3 * ϱ / 2) F0 δ0 →
        (∀ x v, weightQ q Ubar.bulkVel v * |F0 x v - μ v| ≤ δ0) →
        let F0per : ℝ → Vel → ℝ := fun x v =>
          localMaxwellian Ubar v +
            periodizedSum L (fun _ y w => kineticConv1D φ ℓ F0 y w - localMaxwellian Ubar w) 0 x v
        let U := ck.eulerSemigroup (fun x => moments (F0 x))
        let wrapL := fun (x : Vel) => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
        let unwrapL := fun x1 : ℝ => if 0 ≤ x1 then x1 / L else x1 / L + 1
        D.L = L →
        D.Mbar = L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v →
        D.α = D.Mbar * L / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0per (L * x 0) v
        ∀ (dhm : DHM2025Input D n0 (T / L)),
          dhm.θ = θ → dhm.cDHM = cDHM →
          LargeBoxWindow (cDHM βDHM / Cstar) L ε ℓ D.εHS →
          ∃ Fper : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic L Fper ∧
            IsMildSolOn ε 0 T Fper ∧
            (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = F0per p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.corrFn s (t / L) z -
                    (if z ∈ hardSphereDomain s D.εHS
                     then ∏ i : Fin s, rescaledBoltzmann L D.Mbar Fper (t / L) (z i).1 (z i).2 else 0)|
                 else 0)) ≤ D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.Mbar ^ s * D.corrFn s (t / L) z -
                    ∏ i : Fin s, (localMaxwellian (U t (wrapL (z i).1)) (z i).2 +
                      ck.initLayer F0 (t / ε) (wrapL (z i).1) (z i).2)|
                 else 0)) ≤
                Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                  (s : ℝ) * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0))) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.Mbar ^ s * D.corrFn s (t / L) z -
                    ∏ i : Fin s, localMaxwellian (U t (wrapL (z i).1)) (z i).2|
                 else 0)) ≤
                Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                  (s : ℝ) * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0 +
                    Real.exp (-(ck.clay * (t / ε))) * δ0))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in unitCube3, ∫ v : Vel,
                (1 + ‖v‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => (x, v)) -
                  rescaledBoltzmann L D.Mbar Fper (t / L) x v|) ≤
                Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))
              let mTrans : ℝ → EulerState := fun x1 =>
                ⟨∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).ρ,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).m,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).E⟩
              L * (∫ x in unitCube3, (mPhys x - U t (wrapL x)).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0) ∧
              (∫ x1 in Set.Icc (-(L / 2)) (L / 2), (mTrans x1 - U t x1).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * v 0 * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
              Measurable (fun samp => (D.empFields t ψ samp).m) ∧
              Measurable (fun samp => (D.empFields t ψ samp).E) ∧
              Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
              (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (Fper t x) - U t x).norm) ≤
                Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μEuler : EulerState :=
                ⟨∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).ρ,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).m,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).E⟩
              D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                ENNReal.ofReal (ζ⁻¹ ^ 2 *
                  (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                   2 * (Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ^ 2)))) ∧
      -- Branch 2: Case (a) Prepared Maxwellian data, ℓ ∈ [ℓ0 * ε, 1]
      (∀ {R T L ε ℓ : ℝ} {U0 : ℝ → EulerState} {D : HardSphereData Ω},
        0 < R → 0 < T → Cstar * (T + R + 1) ≤ L →
        0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        (∀ x, R < |x| → U0 x = Ubar) →
        HasSmallBV Ubar U0 δ0 →
        let F0per : ℝ → Vel → ℝ := fun x v =>
          localMaxwellian Ubar v +
            periodizedSum L (fun _ y w =>
              localMaxwellian (eulerConv1D φ ℓ U0 y) w - localMaxwellian Ubar w) 0 x v
        let U := ck.eulerSemigroup U0
        let wrapL := fun (x : Vel) => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
        let unwrapL := fun x1 : ℝ => if 0 ≤ x1 then x1 / L else x1 / L + 1
        D.L = L →
        D.Mbar = L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v →
        D.α = D.Mbar * L / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0per (L * x 0) v
        ∀ (dhm : DHM2025Input D n0 (T / L)),
          dhm.θ = θ → dhm.cDHM = cDHM →
          LargeBoxWindow (cDHM βDHM / Cstar) L ε ℓ D.εHS →
          ∃ Fper : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic L Fper ∧
            IsMildSolOn ε 0 T Fper ∧
            (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = F0per p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.corrFn s (t / L) z -
                    (if z ∈ hardSphereDomain s D.εHS
                     then ∏ i : Fin s, rescaledBoltzmann L D.Mbar Fper (t / L) (z i).1 (z i).2 else 0)|
                 else 0)) ≤ D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.Mbar ^ s * D.corrFn s (t / L) z -
                    ∏ i : Fin s, localMaxwellian (U t (wrapL (z i).1)) (z i).2|
                 else 0)) ≤
                Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                  (s : ℝ) * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in unitCube3, ∫ v : Vel,
                (1 + ‖v‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => (x, v)) -
                  rescaledBoltzmann L D.Mbar Fper (t / L) x v|) ≤
                Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))
              let mTrans : ℝ → EulerState := fun x1 =>
                ⟨∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).ρ,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).m,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).E⟩
              L * (∫ x in unitCube3, (mPhys x - U t (wrapL x)).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0) ∧
              (∫ x1 in Set.Icc (-(L / 2)) (L / 2), (mTrans x1 - U t x1).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * v 0 * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
              Measurable (fun samp => (D.empFields t ψ samp).m) ∧
              Measurable (fun samp => (D.empFields t ψ samp).E) ∧
              Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
              (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (Fper t x) - U t x).norm) ≤
                Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μEuler : EulerState :=
                ⟨∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).ρ,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).m,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).E⟩
              D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                ENNReal.ofReal (ζ⁻¹ ^ 2 *
                  (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                   2 * (Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * δ0)) ^ 2)))) ∧
      -- Branch 3: Case (a) Exact smooth unmollified Maxwellian data, ℓ = 0, fixed r ∈ (0, 1]
      (∀ {R T L ε r : ℝ} {U0 : ℝ → EulerState} {D : HardSphereData Ω},
        0 < R → 0 < T → Cstar * (T + R + 1) ≤ L →
        0 < ε → ε ≤ 1 → 0 < r → r ≤ 1 →
        (∀ x, R < |x| → U0 x = Ubar) →
        HasSmallBV Ubar U0 δ0 →
        (∀ x, DifferentiableAt ℝ (fun y => (U0 y).ρ) x ∧
              DifferentiableAt ℝ (fun y => (U0 y).m) x ∧
              DifferentiableAt ℝ (fun y => (U0 y).E) x ∧
              |deriv (fun y => (U0 y).ρ) x| + |deriv (fun y => (U0 y).m) x| +
                |deriv (fun y => (U0 y).E) x| ≤ r⁻¹ * δ0) →
        let F0per : ℝ → Vel → ℝ := fun x v =>
          localMaxwellian Ubar v +
            periodizedSum L (fun _ y w =>
              localMaxwellian (U0 y) w - localMaxwellian Ubar w) 0 x v
        let U := ck.eulerSemigroup U0
        let wrapL := fun (x : Vel) => if x 0 < 1 / 2 then L * x 0 else L * x 0 - L
        let unwrapL := fun x1 : ℝ => if 0 ≤ x1 then x1 / L else x1 / L + 1
        D.L = L →
        D.Mbar = L⁻¹ * ∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v →
        D.α = D.Mbar * L / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0per (L * x 0) v
        ∀ (dhm : DHM2025Input D n0 (T / L)),
          dhm.θ = θ → dhm.cDHM = cDHM →
          LargeBoxWindow (cDHM βDHM / Cstar) L ε r D.εHS →
          ∃ Fper : ℝ → ℝ → Vel → ℝ,
            Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) ∧
            IsSpatiallyPeriodic L Fper ∧
            IsMildSolOn ε 0 T Fper ∧
            (∀ᵐ p : ℝ × Vel, Fper 0 p.1 p.2 = F0per p.1 p.2) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
              weightQ q Ubar.bulkVel p.2 * |Fper t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.corrFn s (t / L) z -
                    (if z ∈ hardSphereDomain s D.εHS
                     then ∏ i : Fin s, rescaledBoltzmann L D.Mbar Fper (t / L) (z i).1 (z i).2 else 0)|
                 else 0)) ≤ D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
              (∫ z : Fin s → Vel × Vel,
                (if ∀ i, (z i).1 ∈ unitCube3 then
                  |D.Mbar ^ s * D.corrFn s (t / L) z -
                    ∏ i : Fin s, localMaxwellian (U t (wrapL (z i).1)) (z i).2|
                 else 0)) ≤
                Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                  (s : ℝ) * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * δ0))) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in unitCube3, ∫ v : Vel,
                (1 + ‖v‖ ^ 2) * |D.corrFn 1 (t / L) (fun _ => (x, v)) -
                  rescaledBoltzmann L D.Mbar Fper (t / L) x v|) ≤
                Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 (t / L) (fun _ => (x, v)))
              let mTrans : ℝ → EulerState := fun x1 =>
                ⟨∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).ρ,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).m,
                 ∫ y2 in Set.Ico (0 : ℝ) 1, ∫ y3 in Set.Ico (0 : ℝ) 1,
                    (mPhys (WithLp.toLp 2 ![unwrapL x1, y2, y3])).E⟩
              L * (∫ x in unitCube3, (mPhys x - U t (wrapL x)).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * δ0) ∧
              (∫ x1 in Set.Icc (-(L / 2)) (L / 2), (mTrans x1 - U t x1).norm) ≤
                Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
                  L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * v 0 * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                ψ (L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann L D.Mbar Fper (t / L) x v
              Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
              Measurable (fun samp => (D.empFields t ψ samp).m) ∧
              Measurable (fun samp => (D.empFields t ψ samp).E) ∧
              Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
              Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
              (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
              (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
            (∀ t ∈ Set.Icc 0 T,
              (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (Fper t x) - U t x).norm) ≤
                Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * δ0)) ∧
            (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
              t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
              let μEuler : EulerState :=
                ⟨∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).ρ,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).m,
                 ∫ x in unitCube3, ψ (L • x) * (U t (wrapL x)).E⟩
              D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                ENNReal.ofReal (ζ⁻¹ ^ 2 *
                  (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                   2 * (Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * δ0)) ^ 2)))) := by
  sorry

/-- **Main Theorem 1.3 (Fixed unit torus $\mathbb{T}^3$ and periodic wrap-around shocks, v2 eqs. 1.21–1.24).**
Conditional on `ck : CK2026WholeLine Ubar φ ℓ0 ϱ` and `dhm : DHM2025Input D n0 T`.
Covers all three v2 cases: (1) Case (b) general non-equilibrium 1-periodic data (`F0per`, `ℓ ∈ [ℓ0 * ε, 1]`),
(2) Case (a) prepared 1-periodic Maxwellian data (`U0`, `ℓ ∈ [ℓ0 * ε, 1]`), and (3) Case (a) exact smooth
unmollified 1-periodic Maxwellian data (`U0`, `ℓ = 0`, `r ∈ (0, 1]`, assuming everywhere `DifferentiableAt`
with `|deriv ρ| + |deriv m| + |deriv E| ≤ r⁻¹ * (δ0 / (Cstar * (1 + T)))`).
In every branch proves unique periodic local small-BV Euler solution `Uper` in `IsPeriodicLocalEulerSol`,
masked propagation of chaos, fixed-order `s`-particle Euler + periodic initial-layer product bound
(v2 eq. 1.23, using two-position `thm2_1_layer_local` so `K_0` is evaluated at `((z i).1 0)` on `F0per`,
plus positive-time pure-Maxwellian decay in Branch 1), weighted 1-particle moment error, 3D physical
1-particle moment error vs `Uper` (Thm 1.3(ii)), genuine `Measurable` + `Integrable` empirical $L^2$
variance (v2 Prop. 5.3(i)), macroscopic Boltzmann $L^1$ moments, and the explicit Euler-target Chebyshev
probability bound against `Uper` (v2 eq. 1.24). -/
theorem thm_unit_torus {Ω : Type*} [MeasurableSpace Ω]
    {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} (hφ : ValidMollifier φ) {ℓ0 ϱ β : ℝ}
    (hℓ0 : 0 < ℓ0) (hℓ01 : ℓ0 ≤ 1) (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp)))
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    let βDHM := 1 / (8 * Ubar.temp)
    ∃ δ0 > 0, ∃ Cstar > 0, ∃ γ > 0, ∃ C > 0, ∃ Cmom > 0, ∃ Cemp > 0, ∃ Chyd > 0,
      ∃ Cprod > 0, ∃ Ctrans > 0,
      ∀ {θ : ℝ} {cDHM : ℝ → ℝ}, 0 < θ → θ ≤ 1 → (∀ b > 0, 0 < cDHM b) →
      -- Branch 1: Case (b) General non-equilibrium periodic data, ℓ ∈ [ℓ0 * ε, 1]
      (∀ {T ε ℓ : ℝ} {F0per : ℝ → Vel → ℝ} {D : HardSphereData Ω},
        0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        Measurable (Function.uncurry F0per) →
        IsPeriodic1D 1 F0per →
        (∀ x, IsTransverselyEven (F0per x)) →
        (∀ x v, 0 ≤ F0per x v) →
        HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0per 1 (δ0 / (Cstar * (1 + T))) →
        (∀ x v, weightQ q Ubar.bulkVel v * |F0per x v - μ v| ≤ δ0 / (Cstar * (1 + T))) →
        let F0tr := kineticConv1D φ ℓ F0per
        let U0 := fun x => moments (F0per x)
        D.L = 1 →
        D.Mbar = ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v →
        D.α = D.Mbar / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0tr (x 0) v
        ∀ (dhm : DHM2025Input D n0 T),
          dhm.θ = θ → dhm.cDHM = cDHM →
          UnitTorusWindow (cDHM βDHM / Cstar) T ε ℓ D.εHS →
          ∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ Utilde : ℝ → ℝ → EulerState,
              IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x) ∧
            ∃ FT1 : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic 1 FT1 ∧
              IsMildSolOn ε 0 T FT1 ∧
              (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.corrFn s t z -
                      (if z ∈ hardSphereDomain s D.εHS
                       then ∏ i : Fin s, rescaledBoltzmann 1 D.Mbar FT1 t (z i).1 (z i).2 else 0)|
                   else 0)) ≤ D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.Mbar ^ s * D.corrFn s t z -
                      ∏ i : Fin s, (localMaxwellian (Uper t ((z i).1 0)) (z i).2 +
                        ck.initLayer F0per (t / ε) ((z i).1 0) (z i).2)|
                   else 0)) ≤
                  Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                    (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0))) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.Mbar ^ s * D.corrFn s t z -
                      ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
                   else 0)) ≤
                  Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                    (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0 +
                      Real.exp (-(ck.clay * (t / ε))) * δ0))) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in unitCube3, ∫ v : Vel,
                  (1 + ‖v‖ ^ 2) * |D.corrFn 1 t (fun _ => (x, v)) -
                    rescaledBoltzmann 1 D.Mbar FT1 t x v|) ≤
                  Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v)))
                (∫ x in unitCube3, (mPhys x - Uper t (x 0)).norm) ≤
                  Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
                    Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * v 0 * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann 1 D.Mbar FT1 t x v
                Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
                Measurable (fun samp => (D.empFields t ψ samp).m) ∧
                Measurable (fun samp => (D.empFields t ψ samp).E) ∧
                Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
                (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                  Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (FT1 t x) - Uper t x).norm) ≤
                  Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μEuler : EulerState :=
                  ⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩
                D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                  ENNReal.ofReal (ζ⁻¹ ^ 2 *
                    (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                     2 * (Mψ * Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ^ 2)))) ∧
      -- Branch 2: Case (a) Prepared periodic Maxwellian data, ℓ ∈ [ℓ0 * ε, 1]
      (∀ {T ε ℓ : ℝ} {U0 : ℝ → EulerState} {D : HardSphereData Ω},
        0 < T → 0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
        IsPeriodic1D 1 U0 →
        HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
        let F0tr := fun x v => localMaxwellian (eulerConv1D φ ℓ U0 x) v
        D.L = 1 →
        D.Mbar = ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v →
        D.α = D.Mbar / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0tr (x 0) v
        ∀ (dhm : DHM2025Input D n0 T),
          dhm.θ = θ → dhm.cDHM = cDHM →
          UnitTorusWindow (cDHM βDHM / Cstar) T ε ℓ D.εHS →
          ∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ Utilde : ℝ → ℝ → EulerState,
              IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x) ∧
            ∃ FT1 : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic 1 FT1 ∧
              IsMildSolOn ε 0 T FT1 ∧
              (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.corrFn s t z -
                      (if z ∈ hardSphereDomain s D.εHS
                       then ∏ i : Fin s, rescaledBoltzmann 1 D.Mbar FT1 t (z i).1 (z i).2 else 0)|
                   else 0)) ≤ D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.Mbar ^ s * D.corrFn s t z -
                      ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
                   else 0)) ≤
                  Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                    (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0))) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in unitCube3, ∫ v : Vel,
                  (1 + ‖v‖ ^ 2) * |D.corrFn 1 t (fun _ => (x, v)) -
                    rescaledBoltzmann 1 D.Mbar FT1 t x v|) ≤
                  Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v)))
                (∫ x in unitCube3, (mPhys x - Uper t (x 0)).norm) ≤
                  Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
                    Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * v 0 * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann 1 D.Mbar FT1 t x v
                Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
                Measurable (fun samp => (D.empFields t ψ samp).m) ∧
                Measurable (fun samp => (D.empFields t ψ samp).E) ∧
                Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
                (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                  Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (FT1 t x) - Uper t x).norm) ≤
                  Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μEuler : EulerState :=
                  ⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩
                D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                  ENNReal.ofReal (ζ⁻¹ ^ 2 *
                    (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                     2 * (Mψ * Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * δ0)) ^ 2)))) ∧
      -- Branch 3: Case (a) Exact smooth unmollified periodic Maxwellian data, ℓ = 0, fixed r ∈ (0, 1]
      (∀ {T ε r : ℝ} {U0 : ℝ → EulerState} {D : HardSphereData Ω},
        0 < T → 0 < ε → ε ≤ 1 → 0 < r → r ≤ 1 →
        IsPeriodic1D 1 U0 →
        HasSmallPeriodicBV Ubar U0 1 (δ0 / (Cstar * (1 + T))) →
        (∀ x, DifferentiableAt ℝ (fun y => (U0 y).ρ) x ∧
              DifferentiableAt ℝ (fun y => (U0 y).m) x ∧
              DifferentiableAt ℝ (fun y => (U0 y).E) x ∧
              |deriv (fun y => (U0 y).ρ) x| + |deriv (fun y => (U0 y).m) x| +
                |deriv (fun y => (U0 y).E) x| ≤ r⁻¹ * (δ0 / (Cstar * (1 + T)))) →
        let F0tr := fun x v => localMaxwellian (U0 x) v
        D.L = 1 →
        D.Mbar = ∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v →
        D.α = D.Mbar / ε →
        let n0 : Vel → Vel → ℝ := fun x v => D.Mbar⁻¹ * F0tr (x 0) v
        ∀ (dhm : DHM2025Input D n0 T),
          dhm.θ = θ → dhm.cDHM = cDHM →
          UnitTorusWindow (cDHM βDHM / Cstar) T ε r D.εHS →
          ∃ Uper : ℝ → ℝ → EulerState,
            IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
            (∀ Utilde : ℝ → ℝ → EulerState,
              IsPeriodicLocalEulerSol ck T δ0 U0 Utilde →
              ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x) ∧
            ∃ FT1 : ℝ → ℝ → Vel → ℝ,
              Measurable (fun p : ℝ × ℝ × Vel => FT1 p.1 p.2.1 p.2.2) ∧
              IsSpatiallyPeriodic 1 FT1 ∧
              IsMildSolOn ε 0 T FT1 ∧
              (∀ᵐ p : ℝ × Vel, FT1 0 p.1 p.2 = F0tr p.1 p.2) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel,
                weightQ q Ubar.bulkVel p.2 * |FT1 t p.1 p.2 - μ p.2| ≤ C * δ0) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.corrFn s t z -
                      (if z ∈ hardSphereDomain s D.εHS
                       then ∏ i : Fin s, rescaledBoltzmann 1 D.Mbar FT1 t (z i).1 (z i).2 else 0)|
                   else 0)) ≤ D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
                (∫ z : Fin s → Vel × Vel,
                  (if ∀ i, (z i).1 ∈ unitCube3 then
                    |D.Mbar ^ s * D.corrFn s t z -
                      ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
                   else 0)) ≤
                  Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
                    (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * δ0))) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in unitCube3, ∫ v : Vel,
                  (1 + ‖v‖ ^ 2) * |D.corrFn 1 t (fun _ => (x, v)) -
                    rescaledBoltzmann 1 D.Mbar FT1 t x v|) ≤
                  Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                let mPhys := fun x : Vel => moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v)))
                (∫ x in unitCube3, (mPhys x - Uper t (x 0)).norm) ≤
                  Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
                    Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * v 0 * rescaledBoltzmann 1 D.Mbar FT1 t x v
                let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel,
                  ψ x * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * rescaledBoltzmann 1 D.Mbar FT1 t x v
                Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
                Measurable (fun samp => (D.empFields t ψ samp).m) ∧
                Measurable (fun samp => (D.empFields t ψ samp).E) ∧
                Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
                Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
                (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
                (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
                  Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) ∧
              (∀ t ∈ Set.Icc 0 T,
                (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (FT1 t x) - Uper t x).norm) ≤
                  Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * δ0)) ∧
              (∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ ζ : ℝ},
                t ∈ Set.Icc 0 T → 0 ≤ Mψ → 0 < ζ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
                let μEuler : EulerState :=
                  ⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
                   ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩
                D.P {samp | ζ < (D.empFields t ψ samp - μEuler).norm} ≤
                  ENNReal.ofReal (ζ⁻¹ ^ 2 *
                    (6 * (Cemp * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) +
                     2 * (Mψ * Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * δ0)) ^ 2)))) := by
  sorry

end HardSphereEuler
