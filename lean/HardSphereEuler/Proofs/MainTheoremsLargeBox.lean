-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.MainTheoremsHelpers
import Mathlib

/-!
# Main Theorem 1.1 (Large-Box Simultaneous Scaling Limit)

Proves `thm_large_box` covering all three v2 cases of Theorem 1.1:
1. Case (b): general non-equilibrium data (`F0`, `ℓ ∈ [ℓ0 * ε, 1]`),
2. Case (a) prepared: mollified Maxwellian data (`U0`, `ℓ ∈ [ℓ0 * ε, 1]`),
3. Case (a) exact smooth: unmollified Maxwellian data (`U0`, `ℓ = 0`, `r ∈ (0, 1]`),

including in every branch:
- periodic Boltzmann solution `Fper` (measurability, periodicity, mild equation, initial trace,
  Gaussian bound),
- masked propagation of chaos up to `1 ≤ s ≤ |log εHS|` (v2 eq. 1.16),
- fixed-order `s`-particle product convergence against `M_{K_t U_0} + K_0(t/ε)` (v2 eq. 1.17),
  plus the positive-time pure-Maxwellian bound where `K_0` decays as `exp(-c_lay * t / ε)`,
- weighted one-particle moment error (v2 eq. 1.18),
- 3D physical one-particle moments AND literal v2 eq. (1.19) transversely averaged physical
  one-particle moments vs `K_t U_0`,
- genuine `Measurable` + `Integrable` empirical fluid $L^2$ variance (Prop. 5.3(i)),
- macroscopic Boltzmann `L^1([-L/2, L/2])` moments vs `K_t U_0`,
- explicit quantitative Chebyshev probability bound against `K_t U_0` (v2 eq. 1.20).
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- **Main Theorem 1.1 (Large-box simultaneous scaling limit, v2).** -/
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
  intro μ q κ cbox βDHM
  obtain ⟨hb, hbq, hq⟩ := micro_exponents hU hβ1 hβ2
  have hq1 : 1 / (4 * Ubar.temp) < q := by dsimp [q]; linarith
  have hqp : 0 < q := by linarith
  have hκp : 0 < κ := half_pos (nuLowerConst_pos hU)
  have hcbox_eq : cbox = κ / 4 := rfl
  obtain ⟨dk, hdk, ds, hds, Λ, hΛ, γ, hγ, Ck, hCk, Kk, hKk,
    hball, hprep, hslab, hunitprep, hunit, hexact_slab, hexact_unit⟩ :=
    thm_kinetic_bridge hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck
  obtain ⟨dg, hdg, Cg, hCg, hgauss⟩ :=
    prop_noneq_gauss hU hφ hℓ0 hℓ01 hϱ hϱ4 hq1 hq ck
  obtain ⟨δM, hδM, CM, hCM, hmaxw_lip, hmaxw_deriv⟩ :=
    maxwellian_small_bounds hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨δM1, hδM1, CM1, hCM1, hmaxw1⟩ :=
    maxwellian_smallBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨Cw, hCw, hCw_pf⟩ := micro_weightQ_moments_const hU hqp
  obtain ⟨CH, hCH, hCH_pf⟩ := micro_H_moments_const hU
  obtain ⟨CBV, hCBV, hBV_pf⟩ := micro_H_smallBV hU (show 0 < 3 * ϱ / 2 by positivity)
  obtain ⟨hμ1, _, _⟩ := micro_maxwellian_moments_int hU
  have hΛp : 0 < Λ := by
    have : 0 ≤ |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK := by
      unfold EulerState.soundSpeed; have := ck.hCCK; have := ck.hδCK; positivity
    linarith
  have hβDHM_lt : βDHM < 1 / (4 * Ubar.temp) := by
    have ht := micro_temperature hU; dsimp [βDHM]; field_simp [ht.ne']; norm_num
  have hδprep := ck.hδCK_prepared hb hβDHM_lt
  let B := Ck * dk
  have hB : 0 < B := mul_pos hCk hdk
  let Iφ := ∫ y : ℝ, |deriv φ y|
  have hIφ : 0 ≤ Iφ := integral_nonneg fun _ => abs_nonneg _
  let J := max (Iφ + 1) (CM * (3 * Iφ + 1))
  have hJ : 0 < J := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨dm, hdm, Km, hKm, a, ha, P, hP, Cm, hCm, Ce, hCe, hbridge⟩ :=
    micro_bridge_uniform_full Ω hU hb hbq hq hB hJ
  have hCCKp : 0 < ck.CCK := lt_of_lt_of_le zero_lt_one ck.hCCK
  let CM_max := max 1 CM
  let CM1_max := max 1 CM1
  let CBV_max := max 1 CBV
  have hCM_max : 0 < CM_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM1_max : 0 < CM1_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCBV_max : 0 < CBV_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let d1 := min 1 (min dk (min dg (min ck.δCK dm)))
  let d2 := min (ck.δCK_prepared βDHM) (min (δM / (3 * ck.CCK * CBV_max)) (min (dm / (3 * CM_max)) (min δM1 (min (ck.δCK / CM1_max) (ck.δCK / CBV_max)))))
  let d0 := min d1 d2
  have hd1p : 0 < d1 := lt_min zero_lt_one (lt_min hdk (lt_min hdg (lt_min ck.hδCK hdm)))
  have hd2p : 0 < d2 := by
    have := ck.hδCK
    exact lt_min hδprep.1 (lt_min (by positivity) (lt_min (by positivity) (lt_min hδM1 (lt_min (by positivity) (by positivity)))))
  have hd : 0 < d0 := lt_min hd1p hd2p
  have hd1_le : d0 ≤ d1 := min_le_left _ _
  have hd2_le : d0 ≤ d2 := min_le_right _ _
  have hd_one : d0 ≤ 1 := hd1_le.trans (min_le_left _ _)
  have hdk' : d0 ≤ dk := hd1_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdg' : d0 ≤ dg := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdck : d0 ≤ ck.δCK := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hdm' : d0 ≤ dm := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hd_prep : d0 ≤ ck.δCK_prepared βDHM := hd2_le.trans (min_le_left _ _)
  have hd_δM_raw : d0 ≤ δM / (3 * ck.CCK * CBV_max) := hd2_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hd_dm3 : d0 ≤ dm / (3 * CM_max) := hd2_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd_δM1 : d0 ≤ δM1 := hd2_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hd_CM1ck : d0 ≤ ck.δCK / CM1_max := hd2_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hd_CBVck : d0 ≤ ck.δCK / CBV_max := hd2_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  have h3d_δM : 3 * d0 ≤ δM := by
    have h1 := (le_div_iff₀ (show 0 < 3 * ck.CCK * CBV_max by positivity)).mp hd_δM_raw
    have h2 : 1 ≤ ck.CCK * CBV_max := one_le_mul_of_one_le_of_one_le ck.hCCK (le_max_left _ _)
    nlinarith only [h1, h2, hd]
  have hCCK_d_δM : ck.CCK * d0 ≤ δM := by
    have h1 := (le_div_iff₀ (show 0 < 3 * ck.CCK * CBV_max by positivity)).mp hd_δM_raw
    rw [mul_comm] at h1
    have h2 : 1 ≤ CBV_max := le_max_left _ _
    have h3 : ck.CCK * d0 ≤ 3 * ck.CCK * CBV_max * d0 := by
      have h3a : ck.CCK ≤ 3 * ck.CCK * CBV_max := by nlinarith only [hCCKp, h2]
      exact mul_le_mul_of_nonneg_right h3a hd.le
    exact h3.trans h1
  have hCCK_CBV_d_δM : ck.CCK * (CBV * d0) ≤ δM := by
    have h1 := (le_div_iff₀ (show 0 < 3 * ck.CCK * CBV_max by positivity)).mp hd_δM_raw
    rw [mul_comm] at h1
    have h2 : CBV ≤ CBV_max := le_max_right _ _
    have h3 : ck.CCK * (CBV * d0) ≤ 3 * ck.CCK * CBV_max * d0 := by
      have h3a : ck.CCK * CBV ≤ 3 * ck.CCK * CBV_max := by nlinarith only [hCCKp, hCBV, h2]
      calc ck.CCK * (CBV * d0) = (ck.CCK * CBV) * d0 := by ring
        _ ≤ (3 * ck.CCK * CBV_max) * d0 := mul_le_mul_of_nonneg_right h3a hd.le
    exact h3.trans h1
  have hCBV_d_δM : CBV * d0 ≤ δM :=
    (le_mul_of_one_le_left (by positivity) ck.hCCK).trans hCCK_CBV_d_δM
  have h3CM_dm : CM * (3 * d0) ≤ dm := by
    have h1 := (le_div_iff₀ (show 0 < 3 * CM_max by positivity)).mp hd_dm3
    have h2 : CM ≤ CM_max := le_max_right _ _
    nlinarith only [h1, h2, hd]
  have hCM1_ck : CM1 * d0 ≤ ck.δCK := by
    have h1 := (le_div_iff₀ hCM1_max).mp hd_CM1ck
    have h2 : CM1 ≤ CM1_max := le_max_right _ _
    nlinarith only [h1, h2, hd]
  have hCBV_ck : CBV * d0 ≤ ck.δCK := by
    have h1 := (le_div_iff₀ hCBV_max).mp hd_CBVck
    have h2 : CBV ≤ CBV_max := le_max_right _ _
    nlinarith only [h1, h2, hd]
  let K := max (max 4 (max Kk Km)) (max (4 * (1 + Λ)) (4 / κ))
  have hK4 : 4 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK : 0 < K := by linarith
  have hKk' : Kk ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm' : Km ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKΛ : 4 * (1 + Λ) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKκ : 4 / κ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  let E_coef := Ck * dk ^ 2 + 4 * (Ck * dk)
  have hE_coef : 0 < E_coef := by dsimp [E_coef]; positivity
  have hE_coef_eq : E_coef = Ck * dk ^ 2 + 4 * (Ck * dk) := rfl
  let Chyd := max (Cw * E_coef) (CH * ck.C0 * CM1_max) + 1
  have hChyd : 0 < Chyd := by
    have : 0 ≤ max (Cw * E_coef) (CH * ck.C0 * CM1_max) := le_trans (by positivity) (le_max_left _ _)
    dsimp [Chyd]; linarith
  have hCw_Chyd : Cw * E_coef ≤ Chyd := (le_max_left _ _).trans (by dsimp [Chyd]; linarith)
  have hCH1_Chyd : CH * ck.C0 ≤ Chyd := by
    have hcm : 1 ≤ CM1_max := le_max_left _ _
    have : CH * ck.C0 ≤ CH * ck.C0 * CM1_max :=
      le_mul_of_one_le_right (by have := ck.hC0; positivity) hcm
    exact this.trans ((le_max_right _ _).trans (by dsimp [Chyd]; linarith))
  have hCHCM1_Chyd : CH * ck.C0 * CM1 ≤ Chyd := by
    have hcm : CM1 ≤ CM1_max := le_max_right _ _
    have : CH * ck.C0 * CM1 ≤ CH * ck.C0 * CM1_max :=
      mul_le_mul_of_nonneg_left hcm (by have := ck.hC0; positivity)
    exact this.trans ((le_max_right _ _).trans (by dsimp [Chyd]; linarith))
  -- Uniform density ceiling, phase-space L^1 ceiling, product constant, and transverse constant
  let R_rho := max 1 ((Ubar.ρ + Cw * B) / a)
  have hR_rho : 1 ≤ R_rho := le_max_left _ _
  have hR_rho_ge : (Ubar.ρ + Cw * B) / a ≤ R_rho := le_max_right _ _
  let B0_lay := 2 * (d0 + CM * (CBV * d0))
  have hB0_lay : 0 ≤ B0_lay := by dsimp [B0_lay]; positivity
  have hB0_eq : B0_lay = 2 * (d0 + CM * (CBV * d0)) := rfl
  let Clay := 2 * CH * ck.C0 * (1 + CM * CBV)
  have hClay : 0 ≤ Clay := by have := ck.hC0; dsimp [Clay]; positivity
  have hK_lay_eq : CH * ck.C0 * B0_lay = Clay * d0 := by dsimp only [B0_lay, Clay]; ring
  let C1 := max Chyd Clay
  have hC1 : 0 ≤ C1 := le_trans hChyd.le (le_max_left _ _)
  have hChyd_C1 : Chyd ≤ C1 := le_max_left _ _
  have hClay_C1 : Clay ≤ C1 := le_max_right _ _
  let M1 := max 1 (max P (Ubar.ρ + δM + CH * ck.C0 * B0_lay))
  have hM1 : 1 ≤ M1 := le_max_left _ _
  have hP_M1 : P ≤ M1 := (le_max_left _ _).trans (le_max_right _ _)
  have hUM_M1 : Ubar.ρ + δM + CH * ck.C0 * B0_lay ≤ M1 := (le_max_right _ _).trans (le_max_right _ _)
  let Cprod := max (5 * P * R_rho) (max 1 C1 * M1)
  have hCprod : 0 < Cprod := by
    have : (0 : ℝ) < 5 * P * R_rho := by positivity
    exact lt_of_lt_of_le this (le_max_left _ _)
  have hCprod_eq : Cprod = max (5 * P * R_rho) (max 1 C1 * M1) := rfl
  let Ctrans := max (2 * P * Cm) Chyd
  have hCtrans : 0 < Ctrans := lt_of_lt_of_le hChyd (le_max_right _ _)
  have h2PCm_Ctrans : 2 * P * Cm ≤ Ctrans := le_max_left _ _
  have hChyd_Ctrans : Chyd ≤ Ctrans := le_max_right _ _
  clear_value d1 d2 d0 K E_coef Chyd R_rho B0_lay Clay C1 M1 Cprod Ctrans
  have hU_phys : ∀ U : EulerState, (U - Ubar).norm ≤ δM →
      U.IsPhysical ∧
      Integrable (fun v : Vel => (localMaxwellian U v - μ v) ^ 2 / μ v) := by
    intro U hUb
    have hU0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hml := hmaxw_lip U Ubar hUb hU0
    refine ⟨hml.1, ?_⟩
    have hμp : ∀ v, 0 < μ v := fun v => by
      have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
    apply hml.2.2.2.2.1.mono'
      (((micro_maxwellian_meas U).sub (micro_maxwellian_meas Ubar)).pow_const 2 |>.div
        (micro_maxwellian_meas Ubar)).aestronglyMeasurable
    filter_upwards with v
    change ‖(localMaxwellian U v - μ v) ^ 2 / μ v‖ ≤ _
    rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
    apply div_le_div_of_nonneg_right _ (hμp v).le
    have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
    exact le_mul_of_one_le_left (sq_nonneg _) hex
  have hF'rho_gen : ∀ {Mbar : ℝ} {f : Vel → ℝ},
      a ≤ Mbar → Measurable f →
      (∀ v : Vel, weightQ q Ubar.bulkVel v * |f v - μ v| ≤ B) →
      (∫ v : Vel, f v) ≤ Mbar * R_rho := fun hMa hfm hfb =>
    micro_F_rho_bound hU hB.le ha hMa hR_rho_ge (by linarith) hCw_pf hfm hfb
  refine ⟨d0, hd, K, hK, B / d0, div_pos hB hd, Cm, hCm, Ce, hCe, Chyd, hChyd,
    Cprod, hCprod, Ctrans, hCtrans, ?_⟩
  intro θ cDHM hθ hθ1 hc
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: Case (b) General non-equilibrium data, ℓ ∈ [ℓ0 * ε, 1]
    intro R T L ε ℓ F0 D hR hT hsize he he1 hl0 hl1
      hm hev hn hsupp hsmall hg F0per U wrapL unwrapL hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    have hl : 0 < ℓ := (mul_pos hℓ0 he).trans_le hl0
    have hTR : 0 < T + R + 1 := by positivity
    have hsize4 : 4 * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hK4 hTR.le).trans hsize
    have hL : 1 ≤ L := by linarith
    have hLp : 0 < L := zero_lt_one.trans_le hL
    have hTL : T ≤ L := by linarith
    have hsize' : Kk * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKk' hTR.le).trans hsize
    have hsmall' := micro_small_data_mono hsmall hdk'
    have hg' : ∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0 p.1 p.2 - μ p.2| ≤ dk :=
      Eventually.of_forall fun p => (hg p.1 p.2).trans hdk'
    have hkb := hslab hR he he1 hl.le hl1 hT hm hev hn hsupp hsmall' hg'
    obtain ⟨F, hFm, hFp, hFsol, hFi, hFb, hFc, hFu⟩ := hkb.2 hsize'
    obtain ⟨hGm, hGn, hGb, hGp, hGs⟩ := micro_mollification hU hφ hl hd.le hm hn hg
    have hGsmall := micro_mollified_small hU hφ hl hd.le hm hev hn hg hsmall
    have hGe := micro_conv_even (φ := φ) (ℓ := ℓ) hev
    have hck := ck.thm2_1_mild he he1 hd.le hdck hGm hGe hGn hGsmall
    have hck0 := hck.2.2.1
    have hinit : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = F0per p.1 p.2 := by
      simpa only [F0per, μ, periodizedSum, if_neg hl.ne', hck0] using hFi
    have hmass : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v) := fun t ht => by
      simpa only [F0per, μ, periodizedSum, if_neg hl.ne', hck0] using (hFc t ht).1
    have henergy : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0per x v) := fun t ht => by
      simpa only [F0per, μ, periodizedSum, if_neg hl.ne', hck0] using (hFc t ht).2.2
    have hflow : MicroFlow Ubar q B L ε T F0per F :=
      ⟨hFm, hFp, hFsol, hinit, fun t ht => (hFb t ht).mono fun _ h => h.2, hmass, henergy⟩
    have hder := (hgauss he he1 hd.le hdg' hd.le hdg' hm hev hn hsmall
      (Eventually.of_forall fun p => hg p.1 p.2)).2 hl hl1 hg
    have htrace : MicroTrace Ubar q L ℓ J d0 F0per := by
      apply micro_periodized_trace (R := R + ℓ) hLp (by linarith) hGm hGn hGb (hGs R hR hsupp)
      intro x v
      exact ⟨(hder x v).1, (micro_gradient_weaken hl hd_one (hder x v).2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hmax : max 1 (T / L) = 1 := max_eq_left ((div_le_one hLp).mpr hTL)
    have hwin' : L ^ 2 * max 1 (T / L) / (ε * ℓ) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      rw [hmax, mul_one, hceq]; exact hwin
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0per) (F := F) (d := d0) (K := K) dhm
        hL he he1 hl hl1 hT hdm' hKm' hDL hM hα rfl rfl hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let F0ℓ := kineticConv1D φ ℓ F0
    let FR := ck.boltzNonEq ε F0ℓ
    have hU0_bv : HasSmallBV Ubar (fun x => moments (F0 x)) (CBV * d0) :=
      hBV_pf hd.le hm hsmall
    have hU0_ck : HasSmallBV Ubar (fun x => moments (F0 x)) ck.δCK :=
      ⟨hU0_bv.1, hU0_bv.2.1, hU0_bv.2.2.trans hCBV_ck⟩
    have hUt_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (U t) δM := fun t ht => by
      have htv := ck.thm2_2_tv hU0_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hU0_bv.2.2 hCCKp.le).trans hCCK_CBV_d_δM
    have htail := micro_periodized_tail_ae (q := q) (ubar := Ubar.bulkVel) (κ := κ)
      (R0 := R + ℓ) (Λ := Λ) (T := T) (L := L) (ε := ε) (A := Ck * dk)
      hκp hΛp he he1 hLp (by positivity)
      (by have h1 : 4 * (1 + Λ) * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKΛ hTR.le).trans hsize
          linarith only [h1, mul_nonneg hΛp.le hR.le, hΛp, hR, hT, hl1])
      (by have h1 : 4 / κ * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKκ hTR.le).trans hsize
          have h4κ : 0 < 4 / κ := by positivity
          nlinarith only [h1, h4κ, hT, hR])
      (g := fun t x v => FR t x v - μ v)
      (by intro t ht; simpa only [FR, F0ℓ, if_neg hl.ne'] using hkb.1 t ht)
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hK0_bd : ∀ᵐ x : ℝ, normHbeta μ (3 * ϱ / 2)
        (fun v => F0 x v - localMaxwellian (moments (F0 x)) v) ≤ B0_lay := by
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      filter_upwards [micro_smallKineticData_ae_normHbeta hm (micro_maxwellian_meas Ubar) hsmall] with x hx
      have hU0x : (moments (F0 x) - Ubar).norm ≤ δM :=
        (smallBV_pointwise_bound hU0_bv x).trans hCBV_d_δM
      have hml := hmaxw_lip (moments (F0 x)) Ubar hU0x hUbar0
      have h2 : (2 : ℝ) * (3 * ϱ / 2) = 3 * ϱ := by ring
      have hf1 : Integrable (fun v : Vel => Real.exp (2 * (3 * ϱ / 2) * ‖v‖ ^ 2) * (F0 x v - μ v) ^ 2 / μ v) :=
        hsmall.1 x
      have hg1 : Integrable (fun v : Vel => Real.exp (2 * (3 * ϱ / 2) * ‖v‖ ^ 2) *
          (localMaxwellian (moments (F0 x)) v - μ v) ^ 2 / μ v) := by
        rw [h2]; exact hml.2.2.2.2.1
      have hsub_eq : (fun v => F0 x v - localMaxwellian (moments (F0 x)) v) =
          fun v => (F0 x v - μ v) - (localMaxwellian (moments (F0 x)) v - μ v) := by funext v; ring
      rw [hsub_eq]
      have hfxm : Measurable (F0 x) := hm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
      have hsub_le := micro_normHbeta_sub_le hμp (micro_maxwellian_meas Ubar) hf1 hg1
        ((hfxm.sub (micro_maxwellian_meas Ubar)).sub ((micro_maxwellian_meas _).sub (micro_maxwellian_meas Ubar)))
      have hml_le : normHbeta μ (3 * ϱ / 2) (fun v => localMaxwellian (moments (F0 x)) v - μ v) ≤
          CM * (CBV * d0) :=
        hml.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left (smallBV_pointwise_bound hU0_bv x) hCM.le)
      rw [hB0_eq]; linarith
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FR t p.1 p.2| ≤
          E_coef * Real.exp (-(cbox * L / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFb t ht, htail t ht] with p hp_eq hp_b hp_tail hx
      rw [hp_eq]
      have h1 : weightQ q Ubar.bulkVel p.2 *
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| ≤
          Ck * dk ^ 2 * Real.exp (-(cbox * L / ε)) := by
        have hb1 := hp_b.1
        simp only [if_neg hl.ne'] at hb1
        refine hb1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        apply neg_le_neg
        apply div_le_div_of_nonneg_right _ he.le
        have hγT : 0 ≤ γ * T := mul_nonneg hγ.le hT.le
        dsimp only [cbox, κ]; linarith only [hγT]
      have h2 := hp_tail hx
      rw [← hcbox_eq] at h2
      have htri : |F t p.1 p.2 - FR t p.1 p.2| ≤
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| +
          |periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2)| := by
        have := abs_add_le
          (F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2))
          (periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2))
        convert this using 2; ring
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ weightQ q Ubar.bulkVel p.2 by unfold weightQ; positivity)
      rw [mul_add] at hmul
      rw [hE_coef_eq]; linarith
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - U t x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume ∧
        (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' t x) - U t x).norm) ≤
          Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
      intro t ht
      have hlay := ck.thm2_1_layer hd.le hdck hm hev hn hsmall (t / ε) (div_nonneg ht.1 he.le)
      have hhyd := ck.thm2_2_hydro_noneq he he1 hl.le hl1 hd.le hdck hT hm hev hn hsmall t ht
      simp only [if_neg hl.ne'] at hhyd
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      have hK0_H : ∀ x, Integrable (fun v => (ck.initLayer F0 (t / ε) x v) ^ 2 / μ v) := fun x => by
        apply (hlay.2 x).2.2.1.mono'
          ((((hlay.2 x).1.pow_const 2).div (micro_maxwellian_meas Ubar))).aestronglyMeasurable
        filter_upwards with v
        change ‖(ck.initLayer F0 (t / ε) x v) ^ 2 / μ v‖ ≤ _
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
        apply div_le_div_of_nonneg_right _ (hμp v).le
        have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
        exact le_mul_of_one_le_left (sq_nonneg _) hex
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 hU hLp hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFRtm
        (hF'pt t) (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (hF'def_all t ht) (fun x => (hlay.2 x).1) (fun x => (hlay.2 x).2.1) hK0_H
        hhyd.1 hhyd.2.1 hhyd.2.2
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 ≤ Chyd := hCH1_Chyd
      have hnn1 : 0 ≤ L * Real.exp (-(cbox * L / ε)) := by positivity
      have hnn2 : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    have hprod_both : ∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
        (∫ z : Fin s → Vel × Vel,
          (if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s (t / L) z -
              ∏ i : Fin s, (localMaxwellian (U t (wrapL (z i).1)) (z i).2 +
                ck.initLayer F0 (t / ε) (wrapL (z i).1) (z i).2)|
           else 0)) ≤
          Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
            (s : ℝ) * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0)) ∧
        (∫ z : Fin s → Vel × Vel,
          (if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s (t / L) z -
              ∏ i : Fin s, localMaxwellian (U t (wrapL (z i).1)) (z i).2|
           else 0)) ≤
          Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
            (s : ℝ) * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 +
              Real.exp (-(ck.clay * (t / ε))) * d0)) := by
      intro t ht s hs1 hslog
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F' t x v) = L * D.Mbar := by
        rw [hflow'.mass t ht, hM]; field_simp [hLp.ne']
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm, hM_int, hM_L1⟩ := micro_maxwellian_phase_L1 hU hLp hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUt_bv t ht))
        (smallBV_pointwise_bound (hUt_bv t ht))
      obtain ⟨hKm, hK_int, hK_L1⟩ := micro_initLayer_phase_L1 hU hϱ ck hLp
        (div_nonneg ht.1 he.le) hd.le hdck hB0_lay hCH hCH_pf hm hev hn hsmall hK0_bd
      have hhyd := ck.thm2_2_hydro_noneq he he1 hl.le hl1 hd.le hdck hT hm hev hn hsmall t ht
      simp only [if_neg hl.ne'] at hhyd
      let G_sum : ℝ → Vel → ℝ := fun x v => localMaxwellian (U t x) v + ck.initLayer F0 (t / ε) x v
      have hG_sum_m : Measurable (Function.uncurry G_sum) := hMm.add hKm
      have hsub_eq : ∀ x v, FR t x v - G_sum x v =
          FR t x v - ck.initLayer F0 (t / ε) x v - localMaxwellian (U t x) v := fun x v => by
        dsimp only [G_sum]; ring
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      obtain ⟨hFG_int, hFG_L1⟩ := micro_L1_phase_from_hyd (E_ck := ck.C0 * (omegaRate T ε + ℓ) * d0) hU hLp (by positivity)
        (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFRtm hG_sum_m (hF'def_all t ht)
        (by simpa only [hsub_eq] using hhyd.1)
        (by simpa only [hsub_eq] using hhyd.2.1)
        (by simpa only [hsub_eq] using hhyd.2.2)
      have hG_sum_int : Integrable (fun p : Vel × Vel => G_sum (wrapL p.1) p.2) microPhaseMeasure :=
        hM_int.add hK_int
      have hG_sum_M1 : (∫ p : Vel × Vel, |G_sum (wrapL p.1) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have htri : (∫ p : Vel × Vel, |G_sum (wrapL p.1) p.2| ∂microPhaseMeasure) ≤
            (∫ p : Vel × Vel, |localMaxwellian (U t (wrapL p.1)) p.2| ∂microPhaseMeasure) +
            (∫ p : Vel × Vel, |ck.initLayer F0 (t / ε) (wrapL p.1) p.2| ∂microPhaseMeasure) := by
          rw [← integral_add hM_int.abs hK_int.abs]
          exact integral_mono hG_sum_int.abs (hM_int.abs.add hK_int.abs) fun p => abs_add_le _ _
        have hexp1 : Real.exp (-(ck.clay * (t / ε))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ck.hclay.le (div_nonneg ht.1 he.le)))
        have hK_le : CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay ≤ CH * ck.C0 * B0_lay := by
          have := ck.hC0
          calc CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay
              ≤ CH * ck.C0 * 1 * B0_lay :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp1 (by positivity)) hB0_lay
            _ = CH * ck.C0 * B0_lay := by ring
        have hle_M1 : Ubar.ρ + δM + CH * ck.C0 * B0_lay ≤ M1 := hUM_M1
        linarith
      have hFM1 : D.Mbar ≤ M1 := hMP.trans hP_M1
      have hE1_le : Cw * (E_coef * Real.exp (-(cbox * L / ε))) +
          CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤
          C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 ≤ Chyd := hCH1_Chyd
        have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hterm2 : CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤
            CH * ck.C0 * ((omegaRate T ε + ℓ) * d0) := by
          have hnn : 0 ≤ ck.C0 * (omegaRate T ε + ℓ) * d0 := by have := ck.hC0; positivity
          have : CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤ CH * 1 * (ck.C0 * (omegaRate T ε + ℓ) * d0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinv hCH.le) hnn
          linarith
        nlinarith only [h1, h2, hChyd_C1, hterm2, Real.exp_pos (-(cbox * L / ε)), mul_nonneg (add_nonneg hω_nn hl.le) hd.le]
      have hch := hchaos (t / L) htt s hs1 hslog
      refine ⟨?_, ?_⟩
      · have hbd := micro_dhm_euler_product_bound
          (E1 := C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0))
          hU hLp hMp hB.le hqp hehs hehs1 hR_rho
          (by linarith) (by positivity) (dhm.corrFn_measurable s (t / L) htt) hF'tm
          (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
          hG_sum_m hG_sum_int hG_sum_M1 hFM1 (hFG_L1.trans hE1_le) hch.2 hch.1
        exact hbd.trans (by
          rw [hCprod_eq]
          exact micro_dhm_product_collapse hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
            (by positivity) le_rfl hehs)
      · have hFM_L1 : (∫ p : Vel × Vel, |F' t (wrapL p.1) p.2 - localMaxwellian (U t (wrapL p.1)) p.2|
            ∂microPhaseMeasure) ≤
            C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 +
              Real.exp (-(ck.clay * (t / ε))) * d0) := by
          have htri_int : Integrable (fun p : Vel × Vel =>
              |F' t (wrapL p.1) p.2 - localMaxwellian (U t (wrapL p.1)) p.2|) microPhaseMeasure := by
            have heq : (fun p : Vel × Vel => |F' t (wrapL p.1) p.2 - localMaxwellian (U t (wrapL p.1)) p.2|) =
                fun p => |(F' t (wrapL p.1) p.2 - G_sum (wrapL p.1) p.2) + ck.initLayer F0 (t / ε) (wrapL p.1) p.2| :=
              funext fun p => by dsimp only [G_sum]; congr 1; ring
            rw [heq]; exact (hFG_int.add hK_int).abs
          have htri : (∫ p : Vel × Vel, |F' t (wrapL p.1) p.2 - localMaxwellian (U t (wrapL p.1)) p.2|
              ∂microPhaseMeasure) ≤
              (∫ p : Vel × Vel, |F' t (wrapL p.1) p.2 - G_sum (wrapL p.1) p.2| ∂microPhaseMeasure) +
              (∫ p : Vel × Vel, |ck.initLayer F0 (t / ε) (wrapL p.1) p.2| ∂microPhaseMeasure) := by
            rw [← integral_add hFG_int.abs hK_int.abs]
            refine integral_mono htri_int (hFG_int.abs.add hK_int.abs) fun p => ?_
            have := abs_add_le (F' t (wrapL p.1) p.2 - G_sum (wrapL p.1) p.2) (ck.initLayer F0 (t / ε) (wrapL p.1) p.2)
            convert this using 2; dsimp only [G_sum]; ring
          have hK_eq : CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay =
              Clay * (Real.exp (-(ck.clay * (t / ε))) * d0) := by
            calc CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay
                = Real.exp (-(ck.clay * (t / ε))) * (CH * ck.C0 * B0_lay) := by ring
              _ = Clay * (Real.exp (-(ck.clay * (t / ε))) * d0) := by rw [hK_lay_eq]; ring
          have hK_le : CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay ≤
              C1 * (Real.exp (-(ck.clay * (t / ε))) * d0) := by
            rw [hK_eq]; exact mul_le_mul_of_nonneg_right hClay_C1 (by positivity)
          linarith [hFG_L1.trans hE1_le]
        have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (U t (wrapL p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
          have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
          exact hM_L1.trans (h1.trans hUM_M1)
        have hbd := micro_dhm_euler_product_bound
          (E1 := C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0))
          hU hLp hMp hB.le hqp hehs hehs1 hR_rho
          (by linarith) (by positivity) (dhm.corrFn_measurable s (t / L) htt) hF'tm
          (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
          hMm hM_int hM_M1 hFM1 hFM_L1 hch.2 hch.1
        exact hbd.trans (by
          rw [hCprod_eq]
          exact micro_dhm_product_collapse
            (E1 := C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0))
            (E_err := Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0)
            hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
            (by positivity) le_rfl hehs)
    refine ⟨F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init, ?_,
      fun t ht s hs1 hslog => (hchaos (t / L) (micro_time hLp ht) s hs1 hslog).2,
      fun t ht s hs1 hslog => (hprod_both t ht s hs1 hslog).1,
      fun t ht s hs1 hslog => (hprod_both t ht s hs1 hslog).2,
      fun t ht => (hweighted (t / L) (micro_time hLp ht)).2.2.2.1,
      ?_, hemp, fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hpt := micro_physical_moments_and_transverse hU hLp hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (dhm.corrFn_measurable 1 (t / L) htt)
        (hweighted (t / L) htt).1 (hweighted (t / L) htt).2.2.2.1
        (hL1_all t ht).1 (hL1_all t ht).2
      have hcomb : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) ≤
          Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
            L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ L * |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 := by positivity
        have heq : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact ⟨hpt.1.trans hcomb, hpt.2.trans hcomb⟩
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hch := micro_chebyshev_from_L1 hU hLp hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hL_le : Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0)) ≤
          Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hnn : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          positivity
        calc Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0))
            = Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + L⁻¹ * ((omegaRate T ε + ℓ) * d0)) := by
              field_simp [hLp.ne']
          _ ≤ Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + 1 * ((omegaRate T ε + ℓ) * d0)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hinv hnn) _) (by positivity)
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hL_le 2
      linarith
  · -- Branch 2: Case (a) Prepared Maxwellian data, ℓ ∈ [ℓ0 * ε, 1]
    intro R T L ε ℓ U0 D hR hT hsize he he1 hl0 hl1 hsupp hsmall
      F0per U wrapL unwrapL hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    have hl : 0 < ℓ := (mul_pos hℓ0 he).trans_le hl0
    have hTR : 0 < T + R + 1 := by positivity
    have hsize4 : 4 * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hK4 hTR.le).trans hsize
    have hL : 1 ≤ L := by linarith
    have hLp : 0 < L := zero_lt_one.trans_le hL
    have hTL : T ≤ L := by linarith
    have hsize' : Kk * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKk' hTR.le).trans hsize
    have hsmall_dk : HasSmallBV Ubar U0 dk := ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hdk'⟩
    have hsmall_prep : HasSmallBV Ubar U0 (ck.δCK_prepared βDHM) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hd_prep⟩
    have hsmall_ck : HasSmallBV Ubar U0 ck.δCK := ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hdck⟩
    have hkb := hprep hR he he1 hl0 hl1 hT hsupp hsmall_dk
    obtain ⟨F, hFm, hFp, hFsol, hFi, hFb, hFc, hFu⟩ := hkb.2 hsize'
    have hck := ck.thm10_3_prepared hb hβDHM_lt he he1 hl0 hl1 hsmall_prep hT
    have hck0 := hck.2.2.1
    have hinit : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = F0per p.1 p.2 := by
      simpa only [F0per, μ, periodizedSum, hck0] using hFi
    have hmass : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v) := fun t ht => by
      simpa only [F0per, μ, periodizedSum, hck0] using (hFc t ht).1
    have henergy : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0per x v) := fun t ht => by
      simpa only [F0per, μ, periodizedSum, hck0] using (hFc t ht).2.2
    have hflow : MicroFlow Ubar q B L ε T F0per F :=
      ⟨hFm, hFp, hFsol, hinit, fun t ht => (hFb t ht).mono fun _ h => h.2, hmass, henergy⟩
    let U0ℓ := eulerConv1D φ ℓ U0
    let G0 := fun x v => localMaxwellian (U0ℓ x) v
    obtain ⟨hUℓ_bd, hUℓ_der⟩ := micro_euler_conv_props hU hφ hl hd.le
      (euler_bv_measurable hsmall) (smallBV_pointwise_bound hsmall)
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hG0_m : Measurable (Function.uncurry G0) :=
      micro_localMaxwellian_comp_meas
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).1.continuousAt).measurable
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).2.1.continuousAt).measurable
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).2.2.1.continuousAt).measurable
    have hG0_nn : ∀ x v, 0 ≤ G0 x v := fun x v =>
      (hmaxw_lip (U0ℓ x) Ubar ((hUℓ_bd x).trans h3d_δM) hUbar0).2.1 v
    have hG0_bd : ∀ x v, weightQ q Ubar.bulkVel v * |G0 x v - μ v| ≤ CM * (3 * d0) := fun x v =>
      ((hmaxw_lip (U0ℓ x) Ubar ((hUℓ_bd x).trans h3d_δM) hUbar0).2.2.2.1 v).trans
        (mul_le_mul_of_nonneg_left (hUℓ_bd x) hCM.le)
    have hG0_supp : ∀ x, R + ℓ < |x| → ∀ v, G0 x v = μ v := by
      intro x hx v
      have hconv_eq : ∀ (f : ℝ → ℝ) (c : ℝ), (∀ y, R < |y| → f y = c) → conv1D φ ℓ f x = c := by
        intro f c hfc
        have hrep : conv1D φ ℓ f x = ∫ z : ℝ, scaledMollifier φ ℓ z * f (x - z) := by
          unfold conv1D
          simpa only [sub_sub_cancel] using
            integral_sub_left_eq_self (fun z : ℝ => scaledMollifier φ ℓ z * f (x - z)) volume x
        rw [hrep]
        calc (∫ z : ℝ, scaledMollifier φ ℓ z * f (x - z))
            = ∫ z : ℝ, scaledMollifier φ ℓ z * c := by
              apply integral_congr_ae; filter_upwards with z
              by_cases hz : |z| ≤ ℓ
              · have ht := abs_add_le (x - z) z; rw [sub_add_cancel] at ht
                rw [hfc _ (by linarith)]
              · have hz' : 1 < |z / ℓ| := by
                  rw [abs_div, abs_of_pos hl]; exact (one_lt_div hl).mpr (lt_of_not_ge hz)
                simp [scaledMollifier, hφ.supp _ hz']
          _ = c := by rw [integral_mul_const, micro_kernel_mass hφ hl, one_mul]
      have hUeq : U0ℓ x = Ubar := EulerState.ext
        (hconv_eq (fun y => (U0 y).ρ) Ubar.ρ fun y hy => congrArg EulerState.ρ (hsupp y hy))
        (hconv_eq (fun y => (U0 y).m) Ubar.m fun y hy => congrArg EulerState.m (hsupp y hy))
        (hconv_eq (fun y => (U0 y).E) Ubar.E fun y hy => congrArg EulerState.E (hsupp y hy))
      simp [G0, μ, hUeq]
    have htrace : MicroTrace Ubar q L ℓ J (CM * (3 * d0)) F0per := by
      apply micro_periodized_trace (R := R + ℓ) hLp (by linarith) hG0_m hG0_nn hG0_bd hG0_supp
      intro x v
      have hmd := hmaxw_deriv U0ℓ x _ _ _ ((hUℓ_bd x).trans h3d_δM)
        (hUℓ_der x).1.hasDerivAt (hUℓ_der x).2.1.hasDerivAt (hUℓ_der x).2.2.1.hasDerivAt v
      refine ⟨hmd.1, hmd.2.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hUℓ_der x).2.2.2 hCM.le
      have h2 : CM * (3 * Iφ * ℓ⁻¹ * d0) ≤ CM * (3 * Iφ + 1) * ℓ⁻¹ := by
        have : CM * (3 * Iφ * ℓ⁻¹ * d0) ≤ CM * (3 * Iφ * ℓ⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_one (by positivity)) hCM.le
        have hnn : 0 ≤ CM * ℓ⁻¹ := by positivity
        linarith only [this, hnn]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hmax : max 1 (T / L) = 1 := max_eq_left ((div_le_one hLp).mpr hTL)
    have hwin' : L ^ 2 * max 1 (T / L) / (ε * ℓ) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      rw [hmax, mul_one, hceq]; exact hwin
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0per) (F := F) (d := CM * (3 * d0)) (K := K) dhm
        hL he he1 hl hl1 hT h3CM_dm hKm' hDL hM hα rfl rfl hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let FR := ck.boltzPrepared ε ℓ U0
    have hUt_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (U t) δM := fun t ht => by
      have htv := ck.thm2_2_tv hsmall_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hsmall.2.2 hCCKp.le).trans hCCK_d_δM
    have htail := micro_periodized_tail_ae (q := q) (ubar := Ubar.bulkVel) (κ := κ)
      (R0 := R + ℓ) (Λ := Λ) (T := T) (L := L) (ε := ε) (A := Ck * dk)
      hκp hΛp he he1 hLp (by positivity)
      (by have h1 : 4 * (1 + Λ) * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKΛ hTR.le).trans hsize
          linarith only [h1, mul_nonneg hΛp.le hR.le, hΛp, hR, hT, hl1])
      (by have h1 : 4 / κ * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKκ hTR.le).trans hsize
          have h4κ : 0 < 4 / κ := by positivity
          nlinarith only [h1, h4κ, hT, hR])
      (g := fun t x v => FR t x v - μ v) (fun t ht => hkb.1 t ht)
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FR t p.1 p.2| ≤
          E_coef * Real.exp (-(cbox * L / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFb t ht, htail t ht] with p hp_eq hp_b hp_tail hx
      rw [hp_eq]
      have h1 : weightQ q Ubar.bulkVel p.2 *
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| ≤
          Ck * dk ^ 2 * Real.exp (-(cbox * L / ε)) := by
        refine hp_b.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        apply neg_le_neg; apply div_le_div_of_nonneg_right _ he.le
        have hγT : 0 ≤ γ * T := mul_nonneg hγ.le hT.le
        dsimp only [cbox, κ]; linarith only [hγT]
      have h2 := hp_tail hx
      rw [← hcbox_eq] at h2
      have htri : |F t p.1 p.2 - FR t p.1 p.2| ≤
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| +
          |periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2)| := by
        have := abs_add_le
          (F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2))
          (periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2))
        convert this using 2; ring
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ weightQ q Ubar.bulkVel p.2 by unfold weightQ; positivity)
      rw [mul_add] at hmul
      rw [hE_coef_eq]; linarith
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - U t x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume ∧
        (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' t x) - U t x).norm) ≤
          Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
      intro t ht
      have hhyd := hck.2.2.2.2.2 t ht
      have hTV_le : (eulerTV U0 Set.univ).toReal ≤ d0 :=
        (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsmall.2.2
      have hEck_le : normL1XH Set.univ μ (fun x v => FR t x v - 0 - localMaxwellian (U t x) v) ≤
          ck.C0 * (omegaRate T ε + ℓ) * d0 := by
        simp only [sub_zero]
        exact hhyd.2.2.trans (mul_le_mul_of_nonneg_left hTV_le (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity))
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 (K0 := fun _ _ => 0) hU hLp hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFRtm
        (hF'pt t) (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (hF'def_all t ht) (fun _ => measurable_const)
        (fun _ => by ext <;> simp [moments, show (0 : EulerState).ρ = 0 from rfl,
          show (0 : EulerState).m = 0 from rfl, show (0 : EulerState).E = 0 from rfl])
        (fun _ => by simp only [zero_pow (by decide : 2 ≠ 0), zero_div]; exact integrable_zero _ _ _)
        (by simpa only [sub_zero] using hhyd.1) (by simpa only [sub_zero] using hhyd.2.1) hEck_le
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 ≤ Chyd := hCH1_Chyd
      have hnn1 : 0 ≤ L * Real.exp (-(cbox * L / ε)) := by positivity
      have hnn2 : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    refine ⟨F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init, ?_,
      fun t ht s hs1 hslog => (hchaos (t / L) (micro_time hLp ht) s hs1 hslog).2,
      ?_, fun t ht => (hweighted (t / L) (micro_time hLp ht)).2.2.2.1,
      ?_, hemp, fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht s hs1 hslog
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F' t x v) = L * D.Mbar := by
        rw [hflow'.mass t ht, hM]; field_simp [hLp.ne']
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm, hM_int, hM_L1⟩ := micro_maxwellian_phase_L1 hU hLp hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUt_bv t ht))
        (smallBV_pointwise_bound (hUt_bv t ht))
      have hhyd := hck.2.2.2.2.2 t ht
      have hTV_le : (eulerTV U0 Set.univ).toReal ≤ d0 :=
        (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsmall.2.2
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hEck_le : normL1XH Set.univ μ (fun x v => FR t x v - localMaxwellian (U t x) v) ≤
          ck.C0 * (omegaRate T ε + ℓ) * d0 :=
        hhyd.2.2.trans (mul_le_mul_of_nonneg_left hTV_le (by have := ck.hC0; positivity))
      obtain ⟨_, hFG_L1⟩ := micro_L1_phase_from_hyd hU hLp (by positivity) (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFRtm hMm (hF'def_all t ht) hhyd.1 hhyd.2.1 hEck_le
      have hE1_le : Cw * (E_coef * Real.exp (-(cbox * L / ε))) +
          CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤
          C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 ≤ Chyd := hCH1_Chyd
        have hChyd_C1' : Chyd ≤ C1 := hChyd_C1
        have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hterm2 : CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤
            CH * ck.C0 * ((omegaRate T ε + ℓ) * d0) := by
          have hnn : 0 ≤ ck.C0 * (omegaRate T ε + ℓ) * d0 := by have := ck.hC0; positivity
          have : CH * L⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤ CH * 1 * (ck.C0 * (omegaRate T ε + ℓ) * d0) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinv hCH.le) hnn
          linarith
        nlinarith only [h1, h2, hChyd_C1, hterm2, Real.exp_pos (-(cbox * L / ε)), mul_nonneg (add_nonneg hω_nn hl.le) hd.le]
      have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (U t (wrapL p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
        exact hM_L1.trans (h1.trans hUM_M1)
      have hFM1 : D.Mbar ≤ M1 := hMP.trans hP_M1
      have hch := hchaos (t / L) htt s hs1 hslog
      have hbd := micro_dhm_euler_product_bound
        (E1 := C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0))
        hU hLp hMp hB.le hqp hehs hehs1 hR_rho
        (by linarith) (by positivity) (dhm.corrFn_measurable s (t / L) htt) hF'tm
        (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
        hMm hM_int hM_M1 hFM1 (hFG_L1.trans hE1_le) hch.2 hch.1
      exact hbd.trans (by
        rw [hCprod_eq]
        exact micro_dhm_product_collapse
          (E1 := C1 * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0))
          (E_err := Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0)
          hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
          (by positivity) le_rfl hehs)
    · intro t ht
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hpt := micro_physical_moments_and_transverse hU hLp hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (dhm.corrFn_measurable 1 (t / L) htt)
        (hweighted (t / L) htt).1 (hweighted (t / L) htt).2.2.2.1
        (hL1_all t ht).1 (hL1_all t ht).2
      have hcomb : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) ≤
          Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
            L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ L * |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0 := by positivity
        have heq : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact ⟨hpt.1.trans hcomb, hpt.2.trans hcomb⟩
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hch := micro_chebyshev_from_L1 hU hLp hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hL_le : Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0)) ≤
          Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hnn : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          positivity
        calc Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + (omegaRate T ε + ℓ) * d0))
            = Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + L⁻¹ * ((omegaRate T ε + ℓ) * d0)) := by
              field_simp [hLp.ne']
          _ ≤ Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + 1 * ((omegaRate T ε + ℓ) * d0)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hinv hnn) _) (by positivity)
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hL_le 2
      linarith
  · -- Branch 3: Case (a) Exact smooth unmollified Maxwellian data, ℓ = 0, fixed r ∈ (0, 1]
    intro R T L ε r U0 D hR hT hsize he he1 hr hr1 hsupp hsmall hsmooth
      F0per U wrapL unwrapL hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    have hTR : 0 < T + R + 1 := by positivity
    have hsize4 : 4 * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hK4 hTR.le).trans hsize
    have hL : 1 ≤ L := by linarith
    have hLp : 0 < L := zero_lt_one.trans_le hL
    have hTL : T ≤ L := by linarith
    have hsize' : Kk * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKk' hTR.le).trans hsize
    have hsmall_dk : HasSmallBV Ubar U0 dk := ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hdk'⟩
    have hsmall_ck : HasSmallBV Ubar U0 ck.δCK := ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hdck⟩
    have hkb := hexact_slab hR he he1 hT hsupp hsmall_dk
    obtain ⟨F, hFm, hFp, hFsol, hFi, hFb, hFc, hFu⟩ := hkb.2 hsize'
    let G0 := fun x v => localMaxwellian (U0 x) v
    obtain ⟨hG0_m, hG0_ev, hG0_nn, hG0_K, hG0_g⟩ := hmaxw1 hd.le hd_δM1 hsmall
    have hck := ck.thm2_1_mild he he1 (by positivity) hCM1_ck hG0_m hG0_ev hG0_nn hG0_K
    have hck0 : ∀ x v, ck.boltzNonEq ε G0 0 x v = G0 x v := hck.2.2.1
    have hinit : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = F0per p.1 p.2 := by
      filter_upwards [hFi] with p hp
      rw [hp]; dsimp only [F0per, μ, periodizedSum]; simp_rw [show ∀ x v, ck.boltzNonEq ε (fun x v => localMaxwellian (U0 x) v) 0 x v = localMaxwellian (U0 x) v from hck0]
    have hmass : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F0per x v) := fun t ht => by
      have h1 := (hFc t ht).1
      dsimp only [F0per, μ, periodizedSum] at h1 ⊢
      simp_rw [show ∀ x v, ck.boltzNonEq ε (fun x v => localMaxwellian (U0 x) v) 0 x v = localMaxwellian (U0 x) v from hck0] at h1; exact h1
    have henergy : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F t x v) =
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, ‖v‖ ^ 2 * F0per x v) := fun t ht => by
      have h1 := (hFc t ht).2.2
      dsimp only [F0per, μ, periodizedSum] at h1 ⊢
      simp_rw [show ∀ x v, ck.boltzNonEq ε (fun x v => localMaxwellian (U0 x) v) 0 x v = localMaxwellian (U0 x) v from hck0] at h1; exact h1
    have hflow : MicroFlow Ubar q B L ε T F0per F :=
      ⟨hFm, hFp, hFsol, hinit, fun t ht => (hFb t ht).mono fun _ h => h.2, hmass, henergy⟩
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hU0_pt : ∀ x, (U0 x - Ubar).norm ≤ δM := fun x =>
      (smallBV_pointwise_bound hsmall x).trans (by linarith [h3d_δM, hd])
    have hG0_bd : ∀ x v, weightQ q Ubar.bulkVel v * |G0 x v - μ v| ≤ CM * (3 * d0) := fun x v =>
      ((hmaxw_lip (U0 x) Ubar (hU0_pt x) hUbar0).2.2.2.1 v).trans
        (mul_le_mul_of_nonneg_left ((smallBV_pointwise_bound hsmall x).trans (by linarith)) hCM.le)
    have hG0_supp : ∀ x, R < |x| → ∀ v, G0 x v = μ v := fun x hx v => by
      simp [G0, μ, hsupp x hx]
    have htrace : MicroTrace Ubar q L r J (CM * (3 * d0)) F0per := by
      apply micro_periodized_trace (R := R) hLp (by linarith) hG0_m hG0_nn hG0_bd hG0_supp
      intro x v
      have hmd := hmaxw_deriv U0 x _ _ _ (hU0_pt x)
        (hsmooth x).1.hasDerivAt (hsmooth x).2.1.hasDerivAt (hsmooth x).2.2.1.hasDerivAt v
      refine ⟨hmd.1, hmd.2.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (hsmooth x).2.2.2 hCM.le
      have h2 : CM * (r⁻¹ * d0) ≤ CM * (3 * Iφ + 1) * r⁻¹ := by
        have h3 : CM * (r⁻¹ * d0) ≤ CM * (r⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_one (by positivity)) hCM.le
        have hnn : 0 ≤ CM * r⁻¹ := by positivity
        nlinarith only [h3, hnn, hIφ]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hmax : max 1 (T / L) = 1 := max_eq_left ((div_le_one hLp).mpr hTL)
    have hwin' : L ^ 2 * max 1 (T / L) / (ε * r) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      rw [hmax, mul_one, hceq]; exact hwin
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0per) (F := F) (d := CM * (3 * d0)) (K := K) dhm
        hL he he1 hr hr1 hT h3CM_dm hKm' hDL hM hα rfl rfl hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let FR := ck.boltzNonEq ε G0
    have hUt_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (U t) δM := fun t ht => by
      have htv := ck.thm2_2_tv hsmall_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      exact (mul_le_mul_of_nonneg_left hsmall.2.2 hCCKp.le).trans hCCK_d_δM
    have htail := micro_periodized_tail_ae (q := q) (ubar := Ubar.bulkVel) (κ := κ)
      (R0 := R) (Λ := Λ) (T := T) (L := L) (ε := ε) (A := Ck * dk)
      hκp hΛp he he1 hLp (by positivity)
      (by have h1 : 4 * (1 + Λ) * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKΛ hTR.le).trans hsize
          linarith only [h1, mul_nonneg hΛp.le hR.le, hΛp, hR, hT])
      (by have h1 : 4 / κ * (T + R + 1) ≤ L := (mul_le_mul_of_nonneg_right hKκ hTR.le).trans hsize
          have h4κ : 0 < 4 / κ := by positivity
          nlinarith only [h1, h4κ, hT, hR])
      (g := fun t x v => FR t x v - μ v) (fun t ht => hkb.1 t ht)
    have hmom_G0 : (fun x => moments (fun v => localMaxwellian (U0 x) v)) = U0 := by
      funext x; exact moments_localMaxwellian (hU_phys (U0 x) (hU0_pt x)).1
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FR t p.1 p.2| ≤
          E_coef * Real.exp (-(cbox * L / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFb t ht, htail t ht] with p hp_eq hp_b hp_tail hx
      rw [hp_eq]
      have h1 : weightQ q Ubar.bulkVel p.2 *
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| ≤
          Ck * dk ^ 2 * Real.exp (-(cbox * L / ε)) := by
        refine hp_b.1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
        apply neg_le_neg; apply div_le_div_of_nonneg_right _ he.le
        have hγT : 0 ≤ γ * T := mul_nonneg hγ.le hT.le
        dsimp only [cbox, κ]; linarith only [hγT]
      have h2 := hp_tail hx
      rw [← hcbox_eq] at h2
      have htri : |F t p.1 p.2 - FR t p.1 p.2| ≤
          |F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2)| +
          |periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2)| := by
        have := abs_add_le
          (F t p.1 p.2 - (μ p.2 + periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2))
          (periodizedSum L (fun s y w => FR s y w - μ w) t p.1 p.2 - (FR t p.1 p.2 - μ p.2))
        convert this using 2; ring
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ weightQ q Ubar.bulkVel p.2 by unfold weightQ; positivity)
      rw [mul_add] at hmul
      rw [hE_coef_eq]; linarith
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - U t x).norm) (Set.Icc (-(L / 2)) (L / 2)) volume ∧
        (∫ x in Set.Icc (-(L / 2)) (L / 2), (moments (F' t x) - U t x).norm) ≤
          Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) := by
      intro t ht
      have hlay := ck.thm2_1_layer (by positivity) hCM1_ck hG0_m hG0_ev hG0_nn hG0_K
        (t / ε) (div_nonneg ht.1 he.le)
      have hhyd := ck.thm2_2_hydro_noneq he he1 le_rfl zero_le_one (by positivity) hCM1_ck hT
        hG0_m hG0_ev hG0_nn hG0_K t ht
      simp only [ite_true, add_zero, hmom_G0] at hhyd
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      have hK0_H : ∀ x, Integrable (fun v => (ck.initLayer G0 (t / ε) x v) ^ 2 / μ v) := fun x => by
        apply (hlay.2 x).2.2.1.mono'
          ((((hlay.2 x).1.pow_const 2).div (micro_maxwellian_meas Ubar))).aestronglyMeasurable
        filter_upwards with v
        change ‖(ck.initLayer G0 (t / ε) x v) ^ 2 / μ v‖ ≤ _
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
        apply div_le_div_of_nonneg_right _ (hμp v).le
        have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
        exact le_mul_of_one_le_left (sq_nonneg _) hex
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 hU hLp hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFRtm
        (hF'pt t) (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (hF'def_all t ht) (fun x => (hlay.2 x).1) (fun x => (hlay.2 x).2.1) hK0_H
        hhyd.1 hhyd.2.1 hhyd.2.2
      refine ⟨hstep.1, hstep.2.trans ?_⟩
      have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 * CM1 ≤ Chyd := hCHCM1_Chyd
      have hnn1 : 0 ≤ L * Real.exp (-(cbox * L / ε)) := by positivity
      have hnn2 : 0 ≤ omegaRate T ε * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have h2' : CH * (ck.C0 * omegaRate T ε * (CM1 * d0)) = (CH * ck.C0 * CM1) * (omegaRate T ε * d0) := by ring
      rw [h2'] at hstep
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    refine ⟨F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init, ?_,
      fun t ht s hs1 hslog => (hchaos (t / L) (micro_time hLp ht) s hs1 hslog).2,
      ?_, fun t ht => (hweighted (t / L) (micro_time hLp ht)).2.2.2.1,
      ?_, hemp, fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht s hs1 hslog
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFRtm : Measurable (Function.uncurry (FR t)) :=
        hck.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, F' t x v) = L * D.Mbar := by
        rw [hflow'.mass t ht, hM]; field_simp [hLp.ne']
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm, hM_int, hM_L1⟩ := micro_maxwellian_phase_L1 hU hLp hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUt_bv t ht))
        (smallBV_pointwise_bound (hUt_bv t ht))
      have hhyd := ck.thm2_2_hydro_noneq he he1 le_rfl zero_le_one (by positivity) hCM1_ck hT
        hG0_m hG0_ev hG0_nn hG0_K t ht
      simp only [ite_true, add_zero, hmom_G0] at hhyd
      have hK0_ae0 : ∀ x, ∀ᵐ v : Vel, ck.initLayer G0 (t / ε) x v = 0 := fun x =>
        micro_initLayer_zero_of_maxwellian hU ck (by positivity) hCM1_ck
          (fun y => (hU_phys (U0 y) (hU0_pt y)).1) hG0_m hG0_ev hG0_nn hG0_K (div_nonneg ht.1 he.le) x
      have hH_ae : ∀ᵐ x : ℝ, Integrable (fun v : Vel =>
          (FR t x v - localMaxwellian (U t x) v) ^ 2 / μ v) := by
        filter_upwards [hhyd.1] with x hx
        refine hx.congr ?_
        filter_upwards [hK0_ae0 x] with v hv
        rw [hv, sub_zero]
      have hH_eq : ∀ x : ℝ, normH μ (fun v => FR t x v - localMaxwellian (U t x) v) =
          normH μ (fun v => FR t x v - ck.initLayer G0 (t / ε) x v - localMaxwellian (U t x) v) := fun x => by
        unfold normH normHsq; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hK0_ae0 x] with v hv
        rw [hv, sub_zero]
      have hH_L1_int : Integrable (fun x : ℝ => normH μ (fun v => FR t x v - localMaxwellian (U t x) v)) := by
        simp_rw [hH_eq]; exact hhyd.2.1
      have hH_L1 : normL1XH Set.univ μ (fun x v => FR t x v - localMaxwellian (U t x) v) ≤
          ck.C0 * omegaRate T ε * (CM1 * d0) := by
        unfold normL1XH; simp_rw [hH_eq]; exact hhyd.2.2
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      obtain ⟨_, hFG_L1⟩ := micro_L1_phase_from_hyd hU hLp (by positivity) (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFRtm hMm (hF'def_all t ht) hH_ae hH_L1_int hH_L1
      have hE1_le : Cw * (E_coef * Real.exp (-(cbox * L / ε))) +
          CH * L⁻¹ * (ck.C0 * omegaRate T ε * (CM1 * d0)) ≤
          C1 * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) := by
        have h1 : Cw * E_coef ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 * CM1 ≤ Chyd := hCHCM1_Chyd
        have hChyd_C1' : Chyd ≤ C1 := hChyd_C1
        have hLinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hterm2 : CH * L⁻¹ * (ck.C0 * omegaRate T ε * (CM1 * d0)) ≤
            (CH * ck.C0 * CM1) * (omegaRate T ε * d0) := by
          have hnn : 0 ≤ ck.C0 * omegaRate T ε * (CM1 * d0) := by have := ck.hC0; positivity
          have : CH * L⁻¹ * (ck.C0 * omegaRate T ε * (CM1 * d0)) ≤ CH * 1 * (ck.C0 * omegaRate T ε * (CM1 * d0)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLinv hCH.le) hnn
          linarith
        nlinarith only [h1, h2, hChyd_C1, hterm2, Real.exp_pos (-(cbox * L / ε)), mul_nonneg hω_nn hd.le]
      have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (U t (wrapL p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
        exact hM_L1.trans (h1.trans hUM_M1)
      have hFM1 : D.Mbar ≤ M1 := hMP.trans hP_M1
      have hch := hchaos (t / L) htt s hs1 hslog
      have hbd := micro_dhm_euler_product_bound
        (E1 := C1 * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0))
        hU hLp hMp hB.le hqp hehs hehs1 hR_rho
        (by linarith) (by positivity) (dhm.corrFn_measurable s (t / L) htt) hF'tm
        (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
        hMm hM_int hM_M1 hFM1 (hFG_L1.trans hE1_le) hch.2 hch.1
      exact hbd.trans (by
        rw [hCprod_eq]
        exact micro_dhm_product_collapse
          (E1 := C1 * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0))
          (E_err := Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0)
          hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
          (by positivity) le_rfl hehs)
    · intro t ht
      have htt : t / L ∈ Set.Icc 0 (T / L) := micro_time hLp ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hpt := micro_physical_moments_and_transverse hU hLp hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        (dhm.corrFn_measurable 1 (t / L) htt)
        (hweighted (t / L) htt).1 (hweighted (t / L) htt).2.2.2.1
        (hL1_all t ht).1 (hL1_all t ht).2
      have hcomb : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) ≤
          Ctrans * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ +
            L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ L * |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0 := by positivity
        have heq : 2 * D.Mbar * L * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (L * |Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact ⟨hpt.1.trans hcomb, hpt.2.trans hcomb⟩
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hch := micro_chebyshev_from_L1 hU hLp hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_bv_measurable (hUt_bv t ht)) (smallBV_pointwise_bound (hUt_bv t ht))
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have hL_le : Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0)) ≤
          Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0) := by
        have hinv : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
        have hnn : 0 ≤ omegaRate T ε * d0 := by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          positivity
        calc Mψ * L⁻¹ * (Chyd * (L * Real.exp (-(cbox * L / ε)) + omegaRate T ε * d0))
            = Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + L⁻¹ * (omegaRate T ε * d0)) := by
              field_simp [hLp.ne']
          _ ≤ Mψ * Chyd * (Real.exp (-(cbox * L / ε)) + 1 * (omegaRate T ε * d0)) :=
              mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hinv hnn) _) (by positivity)
          _ = _ := by ring
      have hsq := pow_le_pow_left₀ (by positivity) hL_le 2
      linarith

end HardSphereEuler
