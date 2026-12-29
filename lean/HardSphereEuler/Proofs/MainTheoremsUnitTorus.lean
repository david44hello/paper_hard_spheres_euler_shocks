-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Proofs.MainTheoremsHelpers
import Mathlib

/-!
# Main Theorem 1.3 (Fixed Unit Torus $\mathbb{T}^3$ and Periodic Wrap-Around Shocks)

Proves `thm_unit_torus` covering all three v2 cases of Theorem 1.3:
1. Case (b): general non-equilibrium $1$-periodic data (`F0per`, `ℓ ∈ [ℓ0 * ε, 1]`),
2. Case (a) prepared: mollified $1$-periodic Maxwellian data (`U0`, `ℓ ∈ [ℓ0 * ε, 1]`),
3. Case (a) exact smooth: unmollified $1$-periodic Maxwellian data (`U0`, `ℓ = 0`, `r ∈ (0, 1]`),

including in every branch:
- unique periodic local small-BV Euler solution `Uper` in `IsPeriodicLocalEulerSol ck T δ0 U0`,
- $1$-periodic Boltzmann solution `FT1` (measurability, periodicity, mild equation, initial trace,
  Gaussian bound),
- masked propagation of chaos up to `1 ≤ s ≤ |log εHS|`,
- fixed-order `s`-particle product convergence against `M_{Uper t} + K_0(t/ε)` (v2 eq. 1.23,
  using Chen–Kim spatial locality so `K_0` is evaluated on the raw periodic datum `F0per`),
  plus the positive-time pure-Maxwellian bound where `K_0` decays as `exp(-c_lay * t / ε)`,
- weighted one-particle moment error,
- 3D physical one-particle moments `L^1(unitCube3)` vs `Uper` (Thm 1.3(ii)),
- genuine `Measurable` + `Integrable` empirical fluid $L^2$ variance (Prop. 5.3(i)),
- macroscopic Boltzmann `L^1([-1/2, 1/2])` moments vs `Uper`,
- explicit quantitative Chebyshev probability bound against `Uper` (v2 eq. 1.24).
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

/-- **Main Theorem 1.3 (Fixed unit torus $\mathbb{T}^3$ and periodic wrap-around shocks, v2).** -/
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
  intro μ q βDHM
  obtain ⟨hb, hbq, hq⟩ := micro_exponents hU hβ1 hβ2
  have hqp : 0 < q := by linarith
  let κ := nuLowerConst Ubar / 2
  have hκp : 0 < κ := half_pos (nuLowerConst_pos hU)
  obtain ⟨dg, hdg, ds, hds, Λ, hΛ, γ, hγ, Cg, hCg, Kg, hKg,
    hball, hglue_prep, hglue_noneq, hglue_exact⟩ :=
    thm_unit_gluing hU hφ hℓ0 hℓ01 hϱ hϱ4 hβ1 hβ2 ck
  obtain ⟨δM, hδM, CM, hCM, hmaxw_lip, hmaxw_deriv⟩ :=
    maxwellian_small_bounds hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨δM2, hδM2, CM2, hCM2, hmaxw2⟩ :=
    maxwellian_smallPeriodicBV_to_kinetic hU hϱ hϱ4 hβ1 hβ2
  obtain ⟨Cmom_per, hCmom_per, hmom_per⟩ := unit_moment_bound hU (show 0 < 3 * ϱ / 2 by positivity)
  obtain ⟨Cw, hCw, hCw_pf⟩ := micro_weightQ_moments_const hU hqp
  obtain ⟨CH, hCH, hCH_pf⟩ := micro_H_moments_const hU
  obtain ⟨hμ1, _, _⟩ := micro_maxwellian_moments_int hU
  have hΛp : 0 < Λ := by
    have : 0 ≤ |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK := by
      unfold EulerState.soundSpeed; have := ck.hCCK; have := ck.hδCK; positivity
    linarith
  have hβDHM_lt : βDHM < 1 / (4 * Ubar.temp) := by
    have ht := micro_temperature hU; dsimp [βDHM]; field_simp [ht.ne']; norm_num
  have hδprep := ck.hδCK_prepared hb hβDHM_lt
  let B := Cg * dg
  have hB : 0 < B := mul_pos hCg hdg
  let Iφ := ∫ y : ℝ, |deriv φ y|
  have hIφ : 0 ≤ Iφ := integral_nonneg fun _ => abs_nonneg _
  let J := max (Iφ + 1) (CM * (3 * Iφ + 1))
  have hJ : 0 < J := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  obtain ⟨dm, hdm, Km, hKm, a, ha, P, hP, Cm, hCm, Ce, hCe, hbridge⟩ :=
    micro_bridge_uniform_full Ω hU hb hbq hq hB hJ
  have hCCKp : 0 < ck.CCK := lt_of_lt_of_le zero_lt_one ck.hCCK
  let CM_max := max 1 CM
  let CM2_max := max 1 CM2
  have hCM_max : 0 < CM_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hCM2_max : 0 < CM2_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let d1 := min 1 (min dg (min ck.δCK (min dm (ck.δCK_prepared βDHM))))
  let d2 := min (δM / 3) (min (dm / (3 * CM_max)) δM2)
  let d0 := min d1 d2
  have hd1p : 0 < d1 := lt_min zero_lt_one (lt_min hdg (lt_min ck.hδCK (lt_min hdm hδprep.1)))
  have hd2p : 0 < d2 := lt_min (by positivity) (lt_min (by positivity) hδM2)
  have hd : 0 < d0 := lt_min hd1p hd2p
  have hd1_le : d0 ≤ d1 := min_le_left _ _
  have hd2_le : d0 ≤ d2 := min_le_right _ _
  have hd_one : d0 ≤ 1 := hd1_le.trans (min_le_left _ _)
  have hdg' : d0 ≤ dg := hd1_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdck : d0 ≤ ck.δCK := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdm' : d0 ≤ dm := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hd_prep : d0 ≤ ck.δCK_prepared βDHM := hd1_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h3d_δM : 3 * d0 ≤ δM := by
    have := hd2_le.trans (min_le_left _ _); linarith
  have h3CM_dm : CM * (3 * d0) ≤ dm := by
    have h1 := (le_div_iff₀ (show 0 < 3 * CM_max by positivity)).mp (hd2_le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h2 : CM ≤ CM_max := le_max_right _ _
    nlinarith only [h1, h2, hd]
  have hd_δM2 : d0 ≤ δM2 := hd2_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  let aM : ℝ := (Λ + 2 * γ / κ) + (2 / κ + 4) + 2
  have haM : 0 < aM := by dsimp [aM]; positivity
  let Kcut := 256 * ck.CCK * Cmom_per * CM2_max * aM
  have hKcut : 0 < Kcut := by
    have : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per
    dsimp [Kcut]; positivity
  let K := max (max 1 (max Kg Km)) Kcut
  have hK1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hK : 0 < K := zero_lt_one.trans_le hK1
  have hKg' : Kg ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKm' : Km ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)
  have hKcut' : Kcut ≤ K := le_max_right _ _
  let Chyd := max (Cw * (Cg * dg)) (CH * ck.C0) + 1
  have hChyd : 0 < Chyd := by
    have : 0 ≤ max (Cw * (Cg * dg)) (CH * ck.C0) := le_trans (by positivity) (le_max_left _ _)
    dsimp [Chyd]; linarith
  have hCw_Chyd : Cw * (Cg * dg) ≤ Chyd := (le_max_left _ _).trans (by dsimp [Chyd]; linarith)
  have hCH_Chyd : CH * ck.C0 ≤ Chyd := (le_max_right _ _).trans (by dsimp [Chyd]; linarith)
  -- Uniform density ceiling, phase-space L^1 ceiling, product constant, and 3D moment constant
  let R_rho := max 1 ((Ubar.ρ + Cw * B) / a)
  have hR_rho : 1 ≤ R_rho := le_max_left _ _
  have hR_rho_ge : (Ubar.ρ + Cw * B) / a ≤ R_rho := le_max_right _ _
  let B0_lay := 2 * (d0 + CM * d0)
  have hB0_lay : 0 ≤ B0_lay := by dsimp [B0_lay]; positivity
  have hB0_eq : B0_lay = 2 * (d0 + CM * d0) := rfl
  let Clay := 2 * CH * ck.C0 * (1 + CM)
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
  have hM_cone_pf : ∀ T > 0,
      (|Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK) * T + 7 / 2 ≤
        (Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4) : ℝ) := fun T hT => by
    have hceil := Nat.le_ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
    have h1 : 0 < 2 * γ / κ * T := by positivity
    have h2 : 0 < 2 / κ := by positivity
    have h3 : (|Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK) * T ≤ Λ * T :=
      mul_le_mul_of_nonneg_right hΛ.le hT.le
    linarith
  have hM_lt_pf : ∀ T > 0,
      (Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4) : ℝ) + 1 ≤ aM * (1 + T) := fun T hT => by
    have hceil : (Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4) : ℝ) <
        ((Λ + 2 * γ / κ) * T + 2 / κ + 4) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 0 < 2 / κ + 4 := by positivity
    have h2 : 0 < Λ + 2 * γ / κ := by positivity
    dsimp [aM]; nlinarith only [hceil, h1, h2, hT]
  have hcut_scale : ∀ T > 0,
      32 * ((Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4) : ℝ) + 1) *
        (Cmom_per * CM2_max * (d0 / (K * (1 + T)))) ≤ d0 / (8 * ck.CCK) := by
    intro T hT
    have h1 := hM_lt_pf T hT
    have hden : 0 < K * (1 + T) := by positivity
    have hfac : 0 < Cmom_per * CM2_max * (d0 / (K * (1 + T))) := by
      have : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per; positivity
    rw [le_div_iff₀ (show 0 < 8 * ck.CCK by positivity)]
    calc 32 * ((Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4) : ℝ) + 1) *
            (Cmom_per * CM2_max * (d0 / (K * (1 + T)))) * (8 * ck.CCK)
        ≤ 32 * (aM * (1 + T)) * (Cmom_per * CM2_max * (d0 / (K * (1 + T)))) * (8 * ck.CCK) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1 (by norm_num)) hfac.le) (by positivity)
      _ = Kcut * (1 + T) * (d0 / (K * (1 + T))) := by dsimp [Kcut]; ring
      _ ≤ K * (1 + T) * (d0 / (K * (1 + T))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKcut' (by positivity)) (by positivity)
      _ = d0 := mul_div_cancel₀ _ hden.ne'
  clear_value d1 d2 d0 K Chyd R_rho B0_lay Clay C1 M1 Cprod Ctrans
  refine ⟨d0, hd, K, hK, γ, hγ, B / d0, div_pos hB hd, Cm, hCm, Ce, hCe, Chyd, hChyd,
    Cprod, hCprod, Ctrans, hCtrans, ?_⟩
  intro θ cDHM hθ hθ1 hc
  refine ⟨?_, ?_, ?_⟩
  · -- Branch 1: Case (b) General non-equilibrium periodic data, ℓ ∈ [ℓ0 * ε, 1]
    intro T ε ℓ F0per D hT he he1 hl0 hl1 hm hp hev hn hsmall hg F0tr U0
      hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    have hl : 0 < ℓ := (mul_pos hℓ0 he).trans_le hl0
    let d' := d0 / (K * (1 + T))
    have hd'p : 0 < d' := by dsimp [d']; positivity
    have hden : 1 ≤ K * (1 + T) := one_le_mul_of_one_le_of_one_le hK1 (by linarith only [hT])
    have hd'd : d' ≤ d0 := div_le_self hd.le hden
    have hd'g : d' ≤ dg / (Kg * (1 + T)) := micro_unit_smallness hd hdg' hKg hKg' hT
    have hsmall' := micro_periodic_data_mono hsmall hd'g
    have hg' : ∀ᵐ p : ℝ × Vel, weightQ q Ubar.bulkVel p.2 * |F0per p.1 p.2 - μ p.2| ≤
        dg / (Kg * (1 + T)) := Eventually.of_forall fun p => (hg p.1 p.2).trans hd'g
    obtain ⟨_, ⟨F, hFm, hFp, hFsol, _, hFi, hFb, hFcomp, hFc, _⟩, _, _⟩ :=
      hglue_noneq hT he he1 hl.le hl1 hm hp hev hn hsmall' hg'
    let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
    have hM_ge4 : (4 : ℝ) ≤ (M : ℝ) := by
      have hceil := Nat.le_ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
      have : 0 < (Λ + 2 * γ / κ) * T + 2 / κ := by positivity
      linarith
    have hU0_per : IsPeriodic1D 1 U0 := fun x => by simp only [U0, hp x]
    have hU0_bv_per := hmom_per hd'p.le hm hsmall
    have hU0_bv_per' : HasSmallPeriodicBV Ubar U0 1 (Cmom_per * CM2_max * d') :=
      ⟨hU0_bv_per.1, hU0_bv_per.2.1, hU0_bv_per.2.2.trans
        (by have hcm : 1 ≤ CM2_max := le_max_left _ _
            have hcp : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per
            have h1 : Cmom_per * d' ≤ Cmom_per * d' * CM2_max := le_mul_of_one_le_right (by positivity) hcm
            linarith only [h1])⟩
    have hU0M_tight : HasSmallBV Ubar (truncEulerM M Ubar U0) (d0 / (8 * ck.CCK)) := by
      have hcut := unit_euler_cut (by have : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per; positivity)
        hU0_per hU0_bv_per' M 0
      have hcut0 : truncEulerM M Ubar U0 = fun x => truncEulerM M Ubar U0 (x + 0) := by funext x; simp
      rw [hcut0]
      exact ⟨hcut.1, hcut.2.1, hcut.2.2.trans (hcut_scale T hT)⟩
    obtain ⟨hUper_sol, _, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hd hdck hU0_per (hM_cone_pf T hT) hU0M_tight
    let Uper : ℝ → ℝ → EulerState := fun t x => ck.eulerSemigroup (truncEulerM M Ubar U0) t (Int.fract x)
    have hUper_uniq : ∀ Utilde, IsPeriodicLocalEulerSol ck T d0 U0 Utilde →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x := fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hd hdck hUt hUper_sol
    have hflow : MicroFlow Ubar q B 1 ε T F0tr F :=
      ⟨hFm, hFp, hFsol, by simpa only [F0tr, if_neg hl.ne'] using hFi, hFb,
        fun t ht => by simpa only [F0tr, if_neg hl.ne'] using (hFc t ht).1,
        fun t ht => by simpa only [F0tr, if_neg hl.ne'] using (hFc t ht).2.2⟩
    obtain ⟨hGm, hGn, hGb, hGp, _⟩ := micro_mollification hU hφ hl hd'p.le hm hn hg
    have hder := micro_periodic_gradient hU hφ hl hl1 hd'p.le hm hp hn hg
    have htrace : MicroTrace Ubar q 1 ℓ J d' F0tr :=
      ⟨hGm, hGp 1 hp, hGn, hGb, fun x v => (hder x v).1,
        fun x v => (micro_gradient_weaken hl (hd'd.trans hd_one) (hder x v).2).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hwin' : (1 : ℝ) ^ 2 * max 1 (T / 1) / (ε * ℓ) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      simpa only [hceq, one_pow, one_mul, div_one] using hwin
    have hM' : D.Mbar = (1 : ℝ)⁻¹ * (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) := by
      simpa only [inv_one, one_mul] using hM
    have hα' : D.α = D.Mbar * 1 / ε := by simpa only [mul_one] using hα
    have hn0 : n0 = (fun x v => D.Mbar⁻¹ * F0tr (1 * x 0) v) := by funext x v; simp only [n0, one_mul]
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0tr) (F := F) (d := d') (K := K) (L := 1) (T := T) dhm
        le_rfl he he1 hl hl1 hT (hd'd.trans hdm') hKm' hDL hM' hα' (div_one T).symm hn0
        hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let F0M := truncKineticM M μ F0per
    let F0Mℓ := kineticConv1D φ ℓ F0M
    let FM := ck.boltzNonEq ε F0Mℓ
    let UM := ck.eulerSemigroup (truncEulerM M Ubar U0)
    have hF0M_m : Measurable (Function.uncurry F0M) := by
      have hset : MeasurableSet {p : ℝ × Vel | -(M : ℝ) - 1 / 2 ≤ p.1 ∧ p.1 < (M : ℝ) + 1 / 2} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      exact Measurable.ite hset hm ((micro_maxwellian_meas Ubar).comp measurable_snd)
    have hF0M_ev : ∀ x, IsTransverselyEven (F0M x) := fun x => by
      by_cases hx : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      · have : F0M x = F0per x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos hx]
        rw [this]; exact hev x
      · have : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg hx]
        rw [this]; exact localMaxwellian_isTransverselyEven Ubar
    have hF0M_nn : ∀ x v, 0 ≤ F0M x v := fun x v => by
      dsimp only [F0M, truncKineticM]; split_ifs
      · exact hn x v
      · have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
    have hF0M_bd : ∀ x v, weightQ q Ubar.bulkVel v * |F0M x v - μ v| ≤ d' := fun x v => by
      dsimp only [F0M, truncKineticM]; split_ifs
      · exact hg x v
      · simp [hd'p.le]
    have hF0M_K : HasSmallKineticData μ (3 * ϱ / 2) F0M d0 := by
      have hkc := unit_kinetic_cut hU hd'p.le hm hp hsmall M
      have hle : 32 * ((M : ℝ) + 1) * d' ≤ d0 := by
        have h1 := hcut_scale T hT
        have h2 : 1 ≤ Cmom_per * CM2_max := by
          have hcm : 1 ≤ CM2_max := le_max_left _ _; exact one_le_mul_of_one_le_of_one_le hCmom_per hcm
        have h3 : d0 / (8 * ck.CCK) ≤ d0 := div_le_self hd.le (by linarith [ck.hCCK])
        have h4 : 32 * ((M : ℝ) + 1) * d' ≤ 32 * ((M : ℝ) + 1) * (Cmom_per * CM2_max * d') :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd'p.le h2) (by positivity)
        linarith
      exact micro_small_data_mono hkc hle
    obtain ⟨hF0Mℓ_m, hF0Mℓ_nn, _, _, _⟩ := micro_mollification hU hφ hl hd'p.le hF0M_m hF0M_nn hF0M_bd
    have hF0Mℓ_ev : ∀ x, IsTransverselyEven (F0Mℓ x) := micro_conv_even hF0M_ev
    have hF0Mℓ_K : HasSmallKineticData μ (3 * ϱ / 2) F0Mℓ d0 :=
      micro_mollified_small hU hφ hl hd.le hF0M_m hF0M_ev hF0M_nn
        (fun x v => (hF0M_bd x v).trans hd'd) hF0M_K
    have hckM := ck.thm2_1_mild he he1 hd.le hdck hF0Mℓ_m hF0Mℓ_ev hF0Mℓ_nn hF0Mℓ_K
    have hmom_F0M : (fun x => moments (F0M x)) = truncEulerM M Ubar U0 := by
      funext x
      by_cases hx : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      · have h1 : F0M x = F0per x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos hx]
        simp only [truncEulerM, if_pos hx, h1, U0]
      · have h1 : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg hx]
        simp only [truncEulerM, if_neg hx, h1]; exact moments_localMaxwellian hU
    have hUM_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (UM t) δM := fun t ht => by
      have hU0M_ck : HasSmallBV Ubar (truncEulerM M Ubar U0) ck.δCK :=
        ⟨hU0M_tight.1, hU0M_tight.2.1, hU0M_tight.2.2.trans
          ((div_le_self hd.le (by linarith [ck.hCCK])).trans hdck)⟩
      have htv := ck.thm2_2_tv hU0M_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hU0M_tight.2.2 hCCKp.le
      have h2 : ck.CCK * (d0 / (8 * ck.CCK)) = d0 / 8 := by field_simp [hCCKp.ne']
      linarith [h3d_δM]
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hK0_bd : ∀ᵐ x : ℝ, normHbeta μ (3 * ϱ / 2)
        (fun v => F0M x v - localMaxwellian (moments (F0M x)) v) ≤ B0_lay := by
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      filter_upwards [micro_smallKineticData_ae_normHbeta hF0M_m (micro_maxwellian_meas Ubar) hF0M_K] with x hx
      have hU0x_le : (moments (F0M x) - Ubar).norm ≤ d0 := by
        have h1 : (truncEulerM M Ubar U0 x - Ubar).norm ≤ d0 / (8 * ck.CCK) :=
          smallBV_pointwise_bound hU0M_tight x
        have h2 : d0 / (8 * ck.CCK) ≤ d0 := div_le_self hd.le (by linarith [ck.hCCK])
        rw [show moments (F0M x) = truncEulerM M Ubar U0 x from congrFun hmom_F0M x]
        exact h1.trans h2
      have hU0x : (moments (F0M x) - Ubar).norm ≤ δM := hU0x_le.trans (by linarith [h3d_δM])
      have hml := hmaxw_lip (moments (F0M x)) Ubar hU0x hUbar0
      have h2 : (2 : ℝ) * (3 * ϱ / 2) = 3 * ϱ := by ring
      have hf1 : Integrable (fun v : Vel => Real.exp (2 * (3 * ϱ / 2) * ‖v‖ ^ 2) * (F0M x v - μ v) ^ 2 / μ v) :=
        hF0M_K.1 x
      have hg1 : Integrable (fun v : Vel => Real.exp (2 * (3 * ϱ / 2) * ‖v‖ ^ 2) *
          (localMaxwellian (moments (F0M x)) v - μ v) ^ 2 / μ v) := by
        rw [h2]; exact hml.2.2.2.2.1
      have hsub_eq : (fun v => F0M x v - localMaxwellian (moments (F0M x)) v) =
          fun v => (F0M x v - μ v) - (localMaxwellian (moments (F0M x)) v - μ v) := by funext v; ring
      rw [hsub_eq]
      have hfxm : Measurable (F0M x) := hF0M_m.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)
      have hsub_le := micro_normHbeta_sub_le hμp (micro_maxwellian_meas Ubar) hf1 hg1
        ((hfxm.sub (micro_maxwellian_meas Ubar)).sub ((micro_maxwellian_meas _).sub (micro_maxwellian_meas Ubar)))
      have hml_le : normHbeta μ (3 * ϱ / 2) (fun v => localMaxwellian (moments (F0M x)) v - μ v) ≤ CM * d0 :=
        hml.2.2.2.2.2.trans (mul_le_mul_of_nonneg_left hU0x_le hCM.le)
      rw [hB0_eq]; linarith
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FM t p.1 p.2| ≤
          Cg * dg * Real.exp (-((γ * T + 1) / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFcomp t ht] with p hp_eq hp_c hx
      rw [hp_eq]
      have hx12 : p.1 ∈ Set.Icc (-1) 2 := by
        obtain ⟨h1, h2⟩ := abs_le.mp hx; exact ⟨by linarith, by linarith⟩
      simpa only [FM, F0Mℓ, F0M, if_neg hl.ne'] using hp_c hx12
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - Uper t x).norm) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume ∧
        (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (F' t x) - Uper t x).norm) ≤
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
      intro t ht
      have hlay := ck.thm2_1_layer hd.le hdck hF0M_m hF0M_ev hF0M_nn hF0M_K
        (t / ε) (div_nonneg ht.1 he.le)
      have hhyd := ck.thm2_2_hydro_noneq he he1 hl.le hl1 hd.le hdck hT
        hF0M_m hF0M_ev hF0M_nn hF0M_K t ht
      simp only [if_neg hl.ne', hmom_F0M] at hhyd
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      have hK0_H : ∀ x, Integrable (fun v => (ck.initLayer F0M (t / ε) x v) ^ 2 / μ v) := fun x => by
        apply (hlay.2 x).2.2.1.mono'
          ((((hlay.2 x).1.pow_const 2).div (micro_maxwellian_meas Ubar))).aestronglyMeasurable
        filter_upwards with v
        change ‖(ck.initLayer F0M (t / ε) x v) ^ 2 / μ v‖ ≤ _
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
        apply div_le_div_of_nonneg_right _ (hμp v).le
        have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
        exact le_mul_of_one_le_left (sq_nonneg _) hex
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 hU zero_lt_one hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFMtm
        (hF'pt t) (euler_bv_measurable (hUM_bv t ht)) (smallBV_pointwise_bound (hUM_bv t ht))
        (hF'def_all t ht) (fun x => (hlay.2 x).1) (fun x => (hlay.2 x).2.1) hK0_H
        hhyd.1 hhyd.2.1 hhyd.2.2
      have hae_eq : (fun x => (moments (F' t x) - UM t x).norm) =ᵐ[volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))]
          (fun x => (moments (F' t x) - Uper t x).norm) := by
        filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with x hx hxI
        dsimp only [Uper, UM]; rw [hx ⟨by linarith [hxI.1], by linarith [hxI.2]⟩]
      refine ⟨hstep.1.congr hae_eq, ?_⟩
      rw [← integral_congr_ae hae_eq]
      refine hstep.2.trans ?_
      have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
      have hnn1 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    have hprod_both : ∀ t ∈ Set.Icc 0 T, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
        (∫ z : Fin s → Vel × Vel,
          (if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s t z -
              ∏ i : Fin s, (localMaxwellian (Uper t ((z i).1 0)) (z i).2 +
                ck.initLayer F0per (t / ε) ((z i).1 0) (z i).2)|
           else 0)) ≤
          Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
            (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0)) ∧
        (∫ z : Fin s → Vel × Vel,
          (if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s t z -
              ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
           else 0)) ≤
          Cprod ^ s * (D.εHS ^ dhm.θ + (s : ℝ) ^ 2 * D.εHS ^ 3 +
            (s : ℝ) * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 +
              Real.exp (-(ck.clay * (t / ε))) * d0)) := by
      intro t ht s hs1 hslog
      let wrap1 : Vel → ℝ := fun x => if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1
      have hwrap_m : Measurable wrap1 := by
        dsimp only [wrap1]
        have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
        exact Measurable.ite (measurableSet_lt hx0 measurable_const)
          (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
      have hwrap_Uper : ∀ x : Vel, Uper t (wrap1 x) = Uper t (x 0) := fun x => by
        dsimp only [wrap1]; split_ifs
        · simp
        · have := (hUper_sol.1 t ht (1 * x 0 - 1)).symm; simpa only [sub_add_cancel, one_mul] using this
      have hwrap_K0 : ∀ x ∈ unitCube3,
          ck.initLayer F0M (t / ε) (wrap1 x) = ck.initLayer F0per (t / ε) (x 0) := fun x hx => by
        have hx0 := hx 0
        have hw_in : -(M : ℝ) - 1 / 2 ≤ wrap1 x ∧ wrap1 x < (M : ℝ) + 1 / 2 := by
          dsimp only [wrap1]; split_ifs <;> constructor <;> linarith [hx0.1, hx0.2, hM_ge4]
        have hF0M_eq : F0M (wrap1 x) = F0per (x 0) := by
          funext v
          dsimp only [F0M, truncKineticM]
          rw [if_pos hw_in]
          dsimp only [wrap1]; split_ifs
          · simp
          · have := congrFun (hp (1 * x 0 - 1)).symm v
            simpa only [sub_add_cancel, one_mul] using this
        exact ck.thm2_1_layer_local (div_nonneg ht.1 he.le) hF0M_eq
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F' t x v) = 1 * D.Mbar := by
        rw [hflow'.mass t ht, hM, one_mul]
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm_per, hM_per_int, hM_per_L1⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
      obtain ⟨hMm_M, _, _⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUM_bv t ht))
        (smallBV_pointwise_bound (hUM_bv t ht))
      obtain ⟨hKm, hK_int, hK_L1⟩ := micro_initLayer_phase_L1 hU hϱ ck zero_lt_one
        (div_nonneg ht.1 he.le) hd.le hdck hB0_lay hCH hCH_pf hF0M_m hF0M_ev hF0M_nn hF0M_K hK0_bd
      have hhyd := ck.thm2_2_hydro_noneq he he1 hl.le hl1 hd.le hdck hT
        hF0M_m hF0M_ev hF0M_nn hF0M_K t ht
      simp only [if_neg hl.ne', hmom_F0M] at hhyd
      let G_M : ℝ → Vel → ℝ := fun x v => localMaxwellian (UM t x) v + ck.initLayer F0M (t / ε) x v
      let G_per : ℝ → Vel → ℝ := fun x v => localMaxwellian (Uper t x) v + ck.initLayer F0M (t / ε) x v
      have hG_M_m : Measurable (Function.uncurry G_M) := hMm_M.add hKm
      have hG_per_m : Measurable (Function.uncurry G_per) := hMm_per.add hKm
      have hsub_eq : ∀ x v, FM t x v - G_M x v =
          FM t x v - ck.initLayer F0M (t / ε) x v - localMaxwellian (UM t x) v := fun x v => by
        dsimp only [G_M]; ring
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      obtain ⟨hFG_M_int, hFG_M_L1⟩ := micro_L1_phase_from_hyd (E_ck := ck.C0 * (omegaRate T ε + ℓ) * d0)
        hU zero_lt_one (by positivity) (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFMtm hG_M_m (hF'def_all t ht)
        (by simpa only [hsub_eq] using hhyd.1)
        (by simpa only [hsub_eq] using hhyd.2.1)
        (by simpa only [hsub_eq] using hhyd.2.2)
      -- Transfer a.e. UM = Uper from [-1/2, 1/2] to unitCube3 × Vel
      have hae_UM_Uper : ∀ᵐ p : Vel × Vel ∂microPhaseMeasure,
          UM t (wrap1 p.1) = Uper t (wrap1 p.1) := by
        have hae_I : ∀ᵐ y ∂(volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))), UM t y = Uper t y := by
          filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with y hy hyI
          exact (hy ⟨by linarith [hyI.1], by linarith [hyI.2]⟩).symm
        have hae_map : ∀ᵐ y ∂(Measure.map wrap1 (volume.restrict unitCube3)), UM t y = Uper t y := by
          rw [micro_wrapL_map_eq zero_lt_one]; exact Measure.ae_smul_measure hae_I _
        have hae_cube : ∀ᵐ x ∂(volume.restrict unitCube3), UM t (wrap1 x) = Uper t (wrap1 x) :=
          ae_of_ae_map hwrap_m.aemeasurable hae_map
        exact Measure.quasiMeasurePreserving_fst.ae hae_cube
      have hFG_per_int : Integrable (fun p : Vel × Vel =>
          F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2) microPhaseMeasure := by
        refine hFG_M_int.congr ?_
        filter_upwards [hae_UM_Uper] with p hp
        dsimp only [G_M, G_per]; rw [hp]
      have hFG_per_L1 : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2|
            ∂microPhaseMeasure) ≤
          Cw * (Cg * dg * Real.exp (-((γ * T + 1) / ε))) +
          CH * (1 : ℝ)⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) := by
        have heq : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2| ∂microPhaseMeasure) =
            ∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - G_M (wrap1 p.1) p.2| ∂microPhaseMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hae_UM_Uper] with p hp
          dsimp only [G_M, G_per]; rw [hp]
        rw [heq]; exact hFG_M_L1
      have hG_per_int : Integrable (fun p : Vel × Vel => G_per (wrap1 p.1) p.2) microPhaseMeasure :=
        hM_per_int.add hK_int
      have hG_per_M1 : (∫ p : Vel × Vel, |G_per (wrap1 p.1) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have htri : (∫ p : Vel × Vel, |G_per (wrap1 p.1) p.2| ∂microPhaseMeasure) ≤
            (∫ p : Vel × Vel, |localMaxwellian (Uper t (wrap1 p.1)) p.2| ∂microPhaseMeasure) +
            (∫ p : Vel × Vel, |ck.initLayer F0M (t / ε) (wrap1 p.1) p.2| ∂microPhaseMeasure) := by
          rw [← integral_add hM_per_int.abs hK_int.abs]
          exact integral_mono hG_per_int.abs (hM_per_int.abs.add hK_int.abs) fun p => abs_add_le _ _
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
      have hE1_le : Cw * (Cg * dg * Real.exp (-((γ * T + 1) / ε))) +
          CH * (1 : ℝ)⁻¹ * (ck.C0 * (omegaRate T ε + ℓ) * d0) ≤
          C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
        rw [inv_one, mul_one]
        nlinarith only [h1, h2, hChyd_C1, Real.exp_pos (-((γ * T + 1) / ε)), mul_nonneg (add_nonneg hω_nn hl.le) hd.le]
      have hch := hchaos t ht s hs1 hslog
      refine ⟨?_, ?_⟩
      · have hbd := micro_dhm_euler_product_bound
          (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0))
          hU zero_lt_one hMp hB.le hqp hehs hehs1 hR_rho
          (by linarith) (by positivity) (by simpa only [div_one] using dhm.corrFn_measurable s t ht) hF'tm
          (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
          hG_per_m hG_per_int hG_per_M1 hFM1 (hFG_per_L1.trans hE1_le)
          (by simpa only [div_one] using hch.2) (by simpa only [div_one] using hch.1)
        have heq_int : (∫ z : Fin s → Vel × Vel,
            if ∀ i, (z i).1 ∈ unitCube3 then
              |D.Mbar ^ s * D.corrFn s t z -
                ∏ i : Fin s, (localMaxwellian (Uper t ((z i).1 0)) (z i).2 +
                  ck.initLayer F0per (t / ε) ((z i).1 0) (z i).2)|
            else 0) =
            ∫ z : Fin s → Vel × Vel,
              if ∀ i, (z i).1 ∈ unitCube3 then
                |D.Mbar ^ s * D.corrFn s (t / 1) z -
                  ∏ i : Fin s, G_per (wrap1 (z i).1) (z i).2|
              else 0 := by
          congr 1; funext z; rw [div_one]
          split_ifs with hz
          · congr 2
            refine Finset.prod_congr rfl fun i _ => ?_
            dsimp only [G_per]
            rw [hwrap_Uper (z i).1, hwrap_K0 (z i).1 (hz i)]
          · rfl
        rw [heq_int]
        exact hbd.trans (by
          rw [hCprod_eq]
          exact micro_dhm_product_collapse hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
            (by positivity) le_rfl hehs)
      · have hFM_L1 : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
            ∂microPhaseMeasure) ≤
            C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 +
              Real.exp (-(ck.clay * (t / ε))) * d0) := by
          have htri_int : Integrable (fun p : Vel × Vel =>
              |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|) microPhaseMeasure := by
            have heq : (fun p : Vel × Vel => |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|) =
                fun p => |(F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2) + ck.initLayer F0M (t / ε) (wrap1 p.1) p.2| :=
              funext fun p => by dsimp only [G_per]; congr 1; ring
            rw [heq]; exact (hFG_per_int.add hK_int).abs
          have htri : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
              ∂microPhaseMeasure) ≤
              (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2| ∂microPhaseMeasure) +
              (∫ p : Vel × Vel, |ck.initLayer F0M (t / ε) (wrap1 p.1) p.2| ∂microPhaseMeasure) := by
            rw [← integral_add hFG_per_int.abs hK_int.abs]
            refine integral_mono htri_int (hFG_per_int.abs.add hK_int.abs) fun p => ?_
            have := abs_add_le (F' t (wrap1 p.1) p.2 - G_per (wrap1 p.1) p.2) (ck.initLayer F0M (t / ε) (wrap1 p.1) p.2)
            convert this using 2; dsimp only [G_per]; ring
          have hK_eq : CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay =
              Clay * (Real.exp (-(ck.clay * (t / ε))) * d0) := by
            calc CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay
                = Real.exp (-(ck.clay * (t / ε))) * (CH * ck.C0 * B0_lay) := by ring
              _ = Clay * (Real.exp (-(ck.clay * (t / ε))) * d0) := by rw [hK_lay_eq]; ring
          have hK_le : CH * ck.C0 * Real.exp (-(ck.clay * (t / ε))) * B0_lay ≤
              C1 * (Real.exp (-(ck.clay * (t / ε))) * d0) := by
            rw [hK_eq]; exact mul_le_mul_of_nonneg_right hClay_C1 (by positivity)
          linarith [hFG_per_L1.trans hE1_le]
        have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (Uper t (wrap1 p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
          have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
          exact hM_per_L1.trans (h1.trans hUM_M1)
        have hbd := micro_dhm_euler_product_bound
          (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0))
          hU zero_lt_one hMp hB.le hqp hehs hehs1 hR_rho
          (by linarith) (by positivity) (by simpa only [div_one] using dhm.corrFn_measurable s t ht) hF'tm
          (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
          hMm_per hM_per_int hM_M1 hFM1 hFM_L1
          (by simpa only [div_one] using hch.2) (by simpa only [div_one] using hch.1)
        have heq_int : (∫ z : Fin s → Vel × Vel,
            if ∀ i, (z i).1 ∈ unitCube3 then
              |D.Mbar ^ s * D.corrFn s t z -
                ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
            else 0) =
            ∫ z : Fin s → Vel × Vel,
              if ∀ i, (z i).1 ∈ unitCube3 then
                |D.Mbar ^ s * D.corrFn s (t / 1) z -
                  ∏ i : Fin s, localMaxwellian (Uper t (wrap1 (z i).1)) (z i).2|
              else 0 := by
          congr 1; funext z; rw [div_one]
          split_ifs with hz
          · congr 2
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [hwrap_Uper (z i).1]
          · rfl
        rw [heq_int]
        exact hbd.trans (by
          rw [hCprod_eq]
          exact micro_dhm_product_collapse
            (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0))
            (E_err := Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 + Real.exp (-(ck.clay * (t / ε))) * d0)
            hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
            (by positivity) le_rfl hehs)
    refine ⟨Uper, hUper_sol, hUper_uniq, F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init,
      ?_, fun t ht s hs1 hslog => by simpa only [div_one] using (hchaos t ht s hs1 hslog).2,
      fun t ht s hs1 hslog => (hprod_both t ht s hs1 hslog).1,
      fun t ht s hs1 hslog => (hprod_both t ht s hs1 hslog).2,
      fun t ht => by simpa only [div_one] using (hweighted t ht).2.2.2.1,
      ?_, fun ht hMψ hψ hψb => by simpa only [div_one, one_smul] using hemp ht hMψ hψ hψb,
      fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hw1 : Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 (t / 1) (fun _ => p) - rescaledBoltzmann 1 D.Mbar F' (t / 1) p.1 p.2|)
          microPhaseMeasure := by
        rw [div_one]; exact (hweighted t ht).1
      have hpt := (micro_physical_moments_and_transverse
        (E_mom := Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ)
        hU zero_lt_one hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        (by simpa only [div_one] using dhm.corrFn_measurable 1 t ht)
        hw1
        (by simpa only [div_one] using (hweighted t ht).2.2.2.1)
        (hL1_all t ht).1 (hL1_all t ht).2).1
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hpt_eq : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) =
          1 * (∫ x in unitCube3,
            (moments (fun v => D.Mbar * D.corrFn 1 (t / 1) (fun _ => (x, v))) -
              Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).norm) := by
        rw [one_mul, div_one]; congr 1; funext x; simp only [one_mul]; rw [hwrap_eq x]
      have hpt' : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) ≤
          2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
            Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        rw [hpt_eq]; exact hpt.trans (by simp only [mul_one]; exact le_rfl)
      have hcomb : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) ≤
          Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
            Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 := by positivity
        have heq : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (|Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact hpt'.trans hcomb
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hch := micro_chebyshev_from_L1 hU zero_lt_one hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hch_eq : (⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩ : EulerState) =
          ⟨∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).ρ,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).m,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).E⟩ := by
        congr 1 <;> (congr 1; funext x; simp only [one_smul, one_mul]; rw [hwrap_eq x])
      dsimp only
      rw [hch_eq]
      exact hch.trans (by simp only [inv_one, mul_one, mul_assoc]; exact le_rfl)
  · -- Branch 2: Case (a) Prepared periodic Maxwellian data, ℓ ∈ [ℓ0 * ε, 1]
    intro T ε ℓ U0 D hT he he1 hl0 hl1 hp hsmall F0tr hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    have hl : 0 < ℓ := (mul_pos hℓ0 he).trans_le hl0
    let d' := d0 / (K * (1 + T))
    have hd'p : 0 < d' := by dsimp [d']; positivity
    have hden : 1 ≤ K * (1 + T) := one_le_mul_of_one_le_of_one_le hK1 (by linarith only [hT])
    have hd'd : d' ≤ d0 := div_le_self hd.le hden
    have hd'g : d' ≤ dg / (Kg * (1 + T)) := micro_unit_smallness hd hdg' hKg hKg' hT
    have hsmall' : HasSmallPeriodicBV Ubar U0 1 (dg / (Kg * (1 + T))) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hd'g⟩
    obtain ⟨_, ⟨F, hFm, hFp, hFsol, _, hFi, hFb, hFcomp, hFc, _⟩, _, _⟩ :=
      hglue_prep hT he he1 hl0 hl1 hp hsmall'
    let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
    have hU0_bv_per' : HasSmallPeriodicBV Ubar U0 1 (Cmom_per * CM2_max * d') :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans
        (by have : 1 ≤ Cmom_per * CM2_max := by
              have hcm : 1 ≤ CM2_max := le_max_left _ _; exact one_le_mul_of_one_le_of_one_le hCmom_per hcm
            exact le_mul_of_one_le_left hd'p.le this)⟩
    have hU0M_tight : HasSmallBV Ubar (truncEulerM M Ubar U0) (d0 / (8 * ck.CCK)) := by
      have hcut := unit_euler_cut (by have : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per; positivity)
        hp hU0_bv_per' M 0
      have hcut0 : truncEulerM M Ubar U0 = fun x => truncEulerM M Ubar U0 (x + 0) := by funext x; simp
      rw [hcut0]
      exact ⟨hcut.1, hcut.2.1, hcut.2.2.trans (hcut_scale T hT)⟩
    obtain ⟨hUper_sol, _, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hd hdck hp (hM_cone_pf T hT) hU0M_tight
    let Uper : ℝ → ℝ → EulerState := fun t x => ck.eulerSemigroup (truncEulerM M Ubar U0) t (Int.fract x)
    have hUper_uniq : ∀ Utilde, IsPeriodicLocalEulerSol ck T d0 U0 Utilde →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x := fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hd hdck hUt hUper_sol
    have hflow : MicroFlow Ubar q B 1 ε T F0tr F :=
      ⟨hFm, hFp, hFsol, hFi, hFb, fun t ht => (hFc t ht).1, fun t ht => (hFc t ht).2.2⟩
    let U0ℓ := eulerConv1D φ ℓ U0
    obtain ⟨hUℓ_bd, hUℓ_der⟩ := micro_euler_conv_props hU hφ hl hd'p.le
      (euler_periodic_bv_measurable hp hsmall) (smallPeriodicBV_pointwise_bound hp hsmall)
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hUℓ_per : IsPeriodic1D 1 U0ℓ := by
      intro x
      have hcp : ∀ f : ℝ → ℝ, IsPeriodic1D 1 f → conv1D φ ℓ f (x + 1) = conv1D φ ℓ f x := by
        intro f hfp; unfold conv1D
        have := integral_add_right_eq_self (μ := (volume : Measure ℝ))
          (fun y : ℝ => scaledMollifier φ ℓ (x + 1 - y) * f y) 1
        rw [← this]; refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        rw [show x + 1 - (y + 1) = x - y by ring, hfp y]
      exact EulerState.ext
        (hcp (fun y => (U0 y).ρ) (fun y => congrArg EulerState.ρ (hp y)))
        (hcp (fun y => (U0 y).m) (fun y => congrArg EulerState.m (hp y)))
        (hcp (fun y => (U0 y).E) (fun y => congrArg EulerState.E (hp y)))
    have hF0tr_m : Measurable (Function.uncurry F0tr) :=
      micro_localMaxwellian_comp_meas
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).1.continuousAt).measurable
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).2.1.continuousAt).measurable
        (continuous_iff_continuousAt.mpr fun x => (hUℓ_der x).2.2.1.continuousAt).measurable
    have hF0tr_bd_pt : ∀ x, (U0ℓ x - Ubar).norm ≤ δM := fun x =>
      (hUℓ_bd x).trans (by linarith [h3d_δM, hd'd])
    have htrace : MicroTrace Ubar q 1 ℓ J (CM * (3 * d')) F0tr := by
      refine ⟨hF0tr_m, fun x => funext fun v => by
          change localMaxwellian (U0ℓ (x + 1)) v = localMaxwellian (U0ℓ x) v; rw [hUℓ_per x],
        fun x v => (hmaxw_lip (U0ℓ x) Ubar (hF0tr_bd_pt x) hUbar0).2.1 v,
        fun x v => ((hmaxw_lip (U0ℓ x) Ubar (hF0tr_bd_pt x) hUbar0).2.2.2.1 v).trans
          (mul_le_mul_of_nonneg_left (hUℓ_bd x) hCM.le),
        fun x v => (hmaxw_deriv U0ℓ x _ _ _ (hF0tr_bd_pt x)
          (hUℓ_der x).1.hasDerivAt (hUℓ_der x).2.1.hasDerivAt (hUℓ_der x).2.2.1.hasDerivAt v).1,
        fun x v => ?_⟩
      have hmd := hmaxw_deriv U0ℓ x _ _ _ (hF0tr_bd_pt x)
        (hUℓ_der x).1.hasDerivAt (hUℓ_der x).2.1.hasDerivAt (hUℓ_der x).2.2.1.hasDerivAt v
      refine hmd.2.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hUℓ_der x).2.2.2 hCM.le
      have h2 : CM * (3 * Iφ * ℓ⁻¹ * d') ≤ CM * (3 * Iφ + 1) * ℓ⁻¹ := by
        have h3 : CM * (3 * Iφ * ℓ⁻¹ * d') ≤ CM * (3 * Iφ * ℓ⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd'd.trans hd_one) (by positivity)) hCM.le
        have hnn : 0 ≤ CM * ℓ⁻¹ := by positivity
        linarith only [h3, hnn]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hwin' : (1 : ℝ) ^ 2 * max 1 (T / 1) / (ε * ℓ) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      simpa only [hceq, one_pow, one_mul, div_one] using hwin
    have hM' : D.Mbar = (1 : ℝ)⁻¹ * (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) := by
      simpa only [inv_one, one_mul] using hM
    have hα' : D.α = D.Mbar * 1 / ε := by simpa only [mul_one] using hα
    have hn0 : n0 = (fun x v => D.Mbar⁻¹ * F0tr (1 * x 0) v) := by funext x v; simp only [n0, one_mul]
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0tr) (F := F) (d := CM * (3 * d')) (K := K) (L := 1) (T := T) dhm
        le_rfl he he1 hl hl1 hT ((mul_le_mul_of_nonneg_left (by linarith) hCM.le).trans h3CM_dm)
        hKm' hDL hM' hα' (div_one T).symm hn0 hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let U0M := truncEulerM M Ubar U0
    let FM := ck.boltzPrepared ε ℓ U0M
    let UM := ck.eulerSemigroup U0M
    have hU0M_prep : HasSmallBV Ubar U0M (ck.δCK_prepared βDHM) :=
      ⟨hU0M_tight.1, hU0M_tight.2.1, hU0M_tight.2.2.trans
        ((div_le_self hd.le (by linarith [ck.hCCK])).trans hd_prep)⟩
    have hckM := ck.thm10_3_prepared hb hβDHM_lt he he1 hl0 hl1 hU0M_prep hT
    have hUM_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (UM t) δM := fun t ht => by
      have hU0M_ck : HasSmallBV Ubar U0M ck.δCK :=
        ⟨hU0M_tight.1, hU0M_tight.2.1, hU0M_tight.2.2.trans
          ((div_le_self hd.le (by linarith [ck.hCCK])).trans hdck)⟩
      have htv := ck.thm2_2_tv hU0M_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hU0M_tight.2.2 hCCKp.le
      have h2 : ck.CCK * (d0 / (8 * ck.CCK)) = d0 / 8 := by field_simp [hCCKp.ne']
      linarith [h3d_δM]
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FM t p.1 p.2| ≤
          Cg * dg * Real.exp (-((γ * T + 1) / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFcomp t ht] with p hp_eq hp_c hx
      rw [hp_eq]
      exact hp_c ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - Uper t x).norm) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume ∧
        (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (F' t x) - Uper t x).norm) ≤
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
      intro t ht
      have hhyd := hckM.2.2.2.2.2 t ht
      have hTV_le : (eulerTV U0M Set.univ).toReal ≤ d0 :=
        ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hU0M_tight.2.2).trans
          (div_le_self hd.le (by linarith [ck.hCCK]))
      have hEck_le : normL1XH Set.univ μ (fun x v => FM t x v - 0 - localMaxwellian (UM t x) v) ≤
          ck.C0 * (omegaRate T ε + ℓ) * d0 := by
        simp only [sub_zero]
        exact hhyd.2.2.trans (mul_le_mul_of_nonneg_left hTV_le (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity))
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 (K0 := fun _ _ => 0) hU zero_lt_one hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFMtm
        (hF'pt t) (euler_bv_measurable (hUM_bv t ht)) (smallBV_pointwise_bound (hUM_bv t ht))
        (hF'def_all t ht) (fun _ => measurable_const)
        (fun _ => by ext <;> simp [moments, show (0 : EulerState).ρ = 0 from rfl,
          show (0 : EulerState).m = 0 from rfl, show (0 : EulerState).E = 0 from rfl])
        (fun _ => by simp only [zero_pow (by decide : 2 ≠ 0), zero_div]; exact integrable_zero _ _ _)
        (by simpa only [sub_zero] using hhyd.1) (by simpa only [sub_zero] using hhyd.2.1) hEck_le
      have hae_eq : (fun x => (moments (F' t x) - UM t x).norm) =ᵐ[volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))]
          (fun x => (moments (F' t x) - Uper t x).norm) := by
        filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with x hx hxI
        dsimp only [Uper, UM]; rw [hx ⟨by linarith [hxI.1], by linarith [hxI.2]⟩]
      refine ⟨hstep.1.congr hae_eq, ?_⟩
      rw [← integral_congr_ae hae_eq]
      refine hstep.2.trans ?_
      have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
      have hnn1 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ (omegaRate T ε + ℓ) * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    refine ⟨Uper, hUper_sol, hUper_uniq, F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init,
      ?_, fun t ht s hs1 hslog => by simpa only [div_one] using (hchaos t ht s hs1 hslog).2,
      ?_, fun t ht => by simpa only [div_one] using (hweighted t ht).2.2.2.1,
      ?_, fun ht hMψ hψ hψb => by simpa only [div_one, one_smul] using hemp ht hMψ hψ hψb,
      fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht s hs1 hslog
      let wrap1 : Vel → ℝ := fun x => if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1
      have hwrap_m : Measurable wrap1 := by
        dsimp only [wrap1]
        have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
        exact Measurable.ite (measurableSet_lt hx0 measurable_const)
          (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
      have hwrap_Uper : ∀ x : Vel, Uper t (wrap1 x) = Uper t (x 0) := fun x => by
        dsimp only [wrap1]; split_ifs
        · simp
        · have := (hUper_sol.1 t ht (1 * x 0 - 1)).symm; simpa only [sub_add_cancel, one_mul] using this
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F' t x v) = 1 * D.Mbar := by
        rw [hflow'.mass t ht, hM, one_mul]
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm_per, hM_per_int, hM_per_L1⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
      obtain ⟨hMm_M, _, _⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUM_bv t ht))
        (smallBV_pointwise_bound (hUM_bv t ht))
      have hhyd := hckM.2.2.2.2.2 t ht
      have hTV_le : (eulerTV U0M Set.univ).toReal ≤ d0 :=
        ((le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hU0M_tight.2.2).trans
          (div_le_self hd.le (by linarith [ck.hCCK]))
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hEck_le : normL1XH Set.univ μ (fun x v => FM t x v - localMaxwellian (UM t x) v) ≤
          ck.C0 * (omegaRate T ε + ℓ) * d0 :=
        hhyd.2.2.trans (mul_le_mul_of_nonneg_left hTV_le (by have := ck.hC0; positivity))
      obtain ⟨_, hFG_M_L1⟩ := micro_L1_phase_from_hyd hU zero_lt_one (by positivity) (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFMtm hMm_M (hF'def_all t ht) hhyd.1 hhyd.2.1 hEck_le
      have hae_UM_Uper : ∀ᵐ p : Vel × Vel ∂microPhaseMeasure,
          UM t (wrap1 p.1) = Uper t (wrap1 p.1) := by
        have hae_I : ∀ᵐ y ∂(volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))), UM t y = Uper t y := by
          filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with y hy hyI
          exact (hy ⟨by linarith [hyI.1], by linarith [hyI.2]⟩).symm
        have hae_map : ∀ᵐ y ∂(Measure.map wrap1 (volume.restrict unitCube3)), UM t y = Uper t y := by
          rw [micro_wrapL_map_eq zero_lt_one]; exact Measure.ae_smul_measure hae_I _
        exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map hwrap_m.aemeasurable hae_map)
      have hFG_per_L1 : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
            ∂microPhaseMeasure) ≤
          C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have heq : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
              ∂microPhaseMeasure) =
            ∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (UM t (wrap1 p.1)) p.2|
              ∂microPhaseMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hae_UM_Uper] with p hp; rw [hp]
        rw [heq]
        have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
        have hChyd_C1' : Chyd ≤ C1 := hChyd_C1
        refine hFG_M_L1.trans ?_
        rw [inv_one, mul_one]
        nlinarith only [h1, h2, hChyd_C1, Real.exp_pos (-((γ * T + 1) / ε)), mul_nonneg (add_nonneg hω_nn hl.le) hd.le]
      have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (Uper t (wrap1 p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
        exact hM_per_L1.trans (h1.trans hUM_M1)
      have hFM1 : D.Mbar ≤ M1 := hMP.trans hP_M1
      have hch := hchaos t ht s hs1 hslog
      have hbd := micro_dhm_euler_product_bound
        (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0))
        hU zero_lt_one hMp hB.le hqp hehs hehs1 hR_rho
        (by linarith) (by positivity) (by simpa only [div_one] using dhm.corrFn_measurable s t ht) hF'tm
        (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
        hMm_per hM_per_int hM_M1 hFM1 hFG_per_L1
        (by simpa only [div_one] using hch.2) (by simpa only [div_one] using hch.1)
      have heq_int : (∫ z : Fin s → Vel × Vel,
          if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s t z -
              ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
          else 0) =
          ∫ z : Fin s → Vel × Vel,
            if ∀ i, (z i).1 ∈ unitCube3 then
              |D.Mbar ^ s * D.corrFn s (t / 1) z -
                ∏ i : Fin s, localMaxwellian (Uper t (wrap1 (z i).1)) (z i).2|
            else 0 := by
        congr 1; funext z; rw [div_one]
        split_ifs with hz
        · congr 2; refine Finset.prod_congr rfl fun i _ => by rw [hwrap_Uper (z i).1]
        · rfl
      rw [heq_int]
      exact hbd.trans (by
        rw [hCprod_eq]
        exact micro_dhm_product_collapse
          (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0))
          (E_err := Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0)
          hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
          (by positivity) le_rfl hehs)
    · intro t ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hw1 : Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 (t / 1) (fun _ => p) - rescaledBoltzmann 1 D.Mbar F' (t / 1) p.1 p.2|)
          microPhaseMeasure := by
        rw [div_one]; exact (hweighted t ht).1
      have hpt := (micro_physical_moments_and_transverse
        (E_mom := Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ)
        hU zero_lt_one hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        (by simpa only [div_one] using dhm.corrFn_measurable 1 t ht)
        hw1
        (by simpa only [div_one] using (hweighted t ht).2.2.2.1)
        (hL1_all t ht).1 (hL1_all t ht).2).1
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hpt_eq : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) =
          1 * (∫ x in unitCube3,
            (moments (fun v => D.Mbar * D.corrFn 1 (t / 1) (fun _ => (x, v))) -
              Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).norm) := by
        rw [one_mul, div_one]; congr 1; funext x; simp only [one_mul]; rw [hwrap_eq x]
      have hpt' : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) ≤
          2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
            Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        rw [hpt_eq]; exact hpt.trans (by simp only [mul_one]; exact le_rfl)
      have hcomb : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) ≤
          Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
            Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0 := by positivity
        have heq : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (|Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact hpt'.trans hcomb
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (Real.exp (-((γ * T + 1) / ε)) + (omegaRate T ε + ℓ) * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hch := micro_chebyshev_from_L1 hU zero_lt_one hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hch_eq : (⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩ : EulerState) =
          ⟨∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).ρ,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).m,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).E⟩ := by
        congr 1 <;> (congr 1; funext x; simp only [one_smul, one_mul]; rw [hwrap_eq x])
      dsimp only
      rw [hch_eq]
      exact hch.trans (by simp only [inv_one, mul_one, mul_assoc]; exact le_rfl)
  · -- Branch 3: Case (a) Exact smooth unmollified periodic Maxwellian data, ℓ = 0, fixed r ∈ (0, 1]
    intro T ε r U0 D hT he he1 hr hr1 hp hsmall hsmooth F0tr hDL hM hα n0 dhm hθeq hceq hw
    letI := dhm.isProb
    let d' := d0 / (K * (1 + T))
    have hd'p : 0 < d' := by dsimp [d']; positivity
    have hden : 1 ≤ K * (1 + T) := one_le_mul_of_one_le_of_one_le hK1 (by linarith only [hT])
    have hd'd : d' ≤ d0 := div_le_self hd.le hden
    have hd'g : d' ≤ dg / (Kg * (1 + T)) := micro_unit_smallness hd hdg' hKg hKg' hT
    have hsmall' : HasSmallPeriodicBV Ubar U0 1 (dg / (Kg * (1 + T))) :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans hd'g⟩
    obtain ⟨_, ⟨F, hFm, hFp, hFsol, _, hFi, hFb, hFcomp, hFc, _⟩, _, _⟩ :=
      hglue_exact hT he he1 hp hsmall'
    let M : ℕ := Nat.ceil ((Λ + 2 * γ / κ) * T + 2 / κ + 4)
    have hU0_bv_per' : HasSmallPeriodicBV Ubar U0 1 (Cmom_per * CM2_max * d') :=
      ⟨hsmall.1, hsmall.2.1, hsmall.2.2.trans
        (by have : 1 ≤ Cmom_per * CM2_max := by
              have hcm : 1 ≤ CM2_max := le_max_left _ _; exact one_le_mul_of_one_le_of_one_le hCmom_per hcm
            exact le_mul_of_one_le_left hd'p.le this)⟩
    have hU0M_tight : HasSmallBV Ubar (truncEulerM M Ubar U0) (d0 / (8 * ck.CCK)) := by
      have hcut := unit_euler_cut (by have : 0 < Cmom_per := lt_of_lt_of_le zero_lt_one hCmom_per; positivity)
        hp hU0_bv_per' M 0
      have hcut0 : truncEulerM M Ubar U0 = fun x => truncEulerM M Ubar U0 (x + 0) := by funext x; simp
      rw [hcut0]
      exact ⟨hcut.1, hcut.2.1, hcut.2.2.trans (hcut_scale T hT)⟩
    obtain ⟨hUper_sol, _, hUper_eq⟩ :=
      periodic_local_euler_exists ck hT hd hdck hp (hM_cone_pf T hT) hU0M_tight
    let Uper : ℝ → ℝ → EulerState := fun t x => ck.eulerSemigroup (truncEulerM M Ubar U0) t (Int.fract x)
    have hUper_uniq : ∀ Utilde, IsPeriodicLocalEulerSol ck T d0 U0 Utilde →
        ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, Utilde t x = Uper t x := fun Utilde hUt =>
      periodic_local_euler_unique hU ck hT hd hdck hUt hUper_sol
    have hflow : MicroFlow Ubar q B 1 ε T F0tr F :=
      ⟨hFm, hFp, hFsol, hFi, hFb, fun t ht => (hFc t ht).1, fun t ht => (hFc t ht).2.2⟩
    obtain ⟨hF0tr_m, hF0tr_per, hF0tr_ev, hF0tr_nn, hF0tr_K, hF0tr_g⟩ :=
      hmaxw2 hd'p.le (hd'd.trans hd_δM2) hp hsmall
    have hUbar0 : (Ubar - Ubar).norm ≤ δM := by
      have : (Ubar - Ubar).norm = 0 := by
        unfold EulerState.norm
        change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
      rw [this]; exact hδM.le
    have hU0_pt : ∀ x, (U0 x - Ubar).norm ≤ δM := fun x =>
      (smallPeriodicBV_pointwise_bound hp hsmall x).trans (by linarith [h3d_δM, hd'd])
    have htrace : MicroTrace Ubar q 1 r J (CM * (3 * d')) F0tr := by
      refine ⟨hF0tr_m, hF0tr_per, hF0tr_nn,
        fun x v => ((hmaxw_lip (U0 x) Ubar (hU0_pt x) hUbar0).2.2.2.1 v).trans
          (mul_le_mul_of_nonneg_left ((smallPeriodicBV_pointwise_bound hp hsmall x).trans (by linarith)) hCM.le),
        fun x v => (hmaxw_deriv U0 x _ _ _ (hU0_pt x)
          (hsmooth x).1.hasDerivAt (hsmooth x).2.1.hasDerivAt (hsmooth x).2.2.1.hasDerivAt v).1,
        fun x v => ?_⟩
      have hmd := hmaxw_deriv U0 x _ _ _ (hU0_pt x)
        (hsmooth x).1.hasDerivAt (hsmooth x).2.1.hasDerivAt (hsmooth x).2.2.1.hasDerivAt v
      refine hmd.2.trans ?_
      have h1 := mul_le_mul_of_nonneg_left (hsmooth x).2.2.2 hCM.le
      have h2 : CM * (r⁻¹ * d') ≤ CM * (3 * Iφ + 1) * r⁻¹ := by
        have h3 : CM * (r⁻¹ * d') ≤ CM * (r⁻¹ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hd'd.trans hd_one) (by positivity)) hCM.le
        have hnn : 0 ≤ CM * r⁻¹ := by positivity
        nlinarith only [h3, hnn, hIφ]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
    obtain ⟨hehs, hehs1, _, _, _, hwin⟩ := hw
    have hwin' : (1 : ℝ) ^ 2 * max 1 (T / 1) / (ε * r) ≤
        dhm.cDHM βDHM / K * Real.sqrt (Real.log |Real.log D.εHS|) := by
      simpa only [hceq, one_pow, one_mul, div_one] using hwin
    have hM' : D.Mbar = (1 : ℝ)⁻¹ * (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F0tr x v) := by
      simpa only [inv_one, one_mul] using hM
    have hα' : D.α = D.Mbar * 1 / ε := by simpa only [mul_one] using hα
    have hn0 : n0 = (fun x v => D.Mbar⁻¹ * F0tr (1 * x 0) v) := by funext x v; simp only [n0, one_mul]
    obtain ⟨F', hflow', hMa, hMP, hF'nn, hF'eq, hF'pt, hchaos, hweighted, hemp⟩ :=
      hbridge (G := F0tr) (F := F) (d := CM * (3 * d')) (K := K) (L := 1) (T := T) dhm
        le_rfl he he1 hr hr1 hT ((mul_le_mul_of_nonneg_left (by linarith) hCM.le).trans h3CM_dm)
        hKm' hDL hM' hα' (div_one T).symm hn0 hehs hehs1 hwin' htrace hflow
    have hMp : 0 < D.Mbar := ha.trans_le hMa
    let F0M := truncKineticM M μ F0tr
    let FM := ck.boltzNonEq ε F0M
    let UM := ck.eulerSemigroup (truncEulerM M Ubar U0)
    have hF0M_eq_maxw : F0M = fun x v => localMaxwellian (truncEulerM M Ubar U0 x) v := by
      funext x v; dsimp only [F0M, truncKineticM, truncEulerM, F0tr, μ]; split_ifs <;> rfl
    have hF0M_m : Measurable (Function.uncurry F0M) := by
      have hset : MeasurableSet {p : ℝ × Vel | -(M : ℝ) - 1 / 2 ≤ p.1 ∧ p.1 < (M : ℝ) + 1 / 2} :=
        (measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_const)
      exact Measurable.ite hset hF0tr_m ((micro_maxwellian_meas Ubar).comp measurable_snd)
    have hF0M_ev : ∀ x, IsTransverselyEven (F0M x) := fun x => by
      by_cases hx : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      · have : F0M x = F0tr x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos hx]
        rw [this]; exact hF0tr_ev x
      · have : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg hx]
        rw [this]; exact localMaxwellian_isTransverselyEven Ubar
    have hF0M_nn : ∀ x v, 0 ≤ F0M x v := fun x v => by
      dsimp only [F0M, truncKineticM]; split_ifs
      · exact hF0tr_nn x v
      · have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
    have hF0M_K : HasSmallKineticData μ (3 * ϱ / 2) F0M d0 := by
      have hkc := unit_kinetic_cut hU (by positivity) hF0tr_m hF0tr_per hF0tr_K M
      have hle : 32 * ((M : ℝ) + 1) * (CM2 * d') ≤ d0 := by
        have h1 := hcut_scale T hT
        have h2 : CM2 ≤ Cmom_per * CM2_max := by
          have hcm : CM2 ≤ CM2_max := le_max_right _ _
          exact hcm.trans (le_mul_of_one_le_left hCM2_max.le hCmom_per)
        have h3 : d0 / (8 * ck.CCK) ≤ d0 := div_le_self hd.le (by linarith [ck.hCCK])
        have h4 : 32 * ((M : ℝ) + 1) * (CM2 * d') ≤ 32 * ((M : ℝ) + 1) * (Cmom_per * CM2_max * d') :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hd'p.le) (by positivity)
        linarith
      exact micro_small_data_mono hkc hle
    have hckM := ck.thm2_1_mild he he1 hd.le hdck hF0M_m hF0M_ev hF0M_nn hF0M_K
    have hmom_F0M : (fun x => moments (F0M x)) = truncEulerM M Ubar U0 := by
      funext x
      by_cases hx : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2
      · have h1 : F0M x = F0tr x := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_pos hx]
        simp only [truncEulerM, if_pos hx, h1, F0tr]
        exact moments_localMaxwellian (hU_phys (U0 x) (hU0_pt x)).1
      · have h1 : F0M x = μ := funext fun v => by dsimp only [F0M, truncKineticM]; rw [if_neg hx]
        simp only [truncEulerM, if_neg hx, h1]; exact moments_localMaxwellian hU
    have hUM_bv : ∀ t ∈ Set.Icc 0 T, HasSmallBV Ubar (UM t) δM := fun t ht => by
      have hU0M_ck : HasSmallBV Ubar (truncEulerM M Ubar U0) ck.δCK :=
        ⟨hU0M_tight.1, hU0M_tight.2.1, hU0M_tight.2.2.trans
          ((div_le_self hd.le (by linarith [ck.hCCK])).trans hdck)⟩
      have htv := ck.thm2_2_tv hU0M_ck t ht.1
      refine ⟨htv.1, htv.2.1, htv.2.2.trans ?_⟩
      have h1 := mul_le_mul_of_nonneg_left hU0M_tight.2.2 hCCKp.le
      have h2 : ck.CCK * (d0 / (8 * ck.CCK)) = d0 / 8 := by field_simp [hCCKp.ne']
      linarith [h3d_δM]
    have hF'def_all : ∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ 1 / 2 →
        weightQ q Ubar.bulkVel p.2 * |F' t p.1 p.2 - FM t p.1 p.2| ≤
          Cg * dg * Real.exp (-((γ * T + 1) / ε)) := by
      intro t ht
      filter_upwards [hF'eq t ht, hFcomp t ht] with p hp_eq hp_c hx
      rw [hp_eq]
      exact hp_c ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
    have hL1_all : ∀ t ∈ Set.Icc 0 T,
        IntegrableOn (fun x => (moments (F' t x) - Uper t x).norm) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) volume ∧
        (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), (moments (F' t x) - Uper t x).norm) ≤
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) := by
      intro t ht
      have hlay := ck.thm2_1_layer hd.le hdck hF0M_m hF0M_ev hF0M_nn hF0M_K
        (t / ε) (div_nonneg ht.1 he.le)
      have hhyd := ck.thm2_2_hydro_noneq he he1 le_rfl zero_le_one hd.le hdck hT
        hF0M_m hF0M_ev hF0M_nn hF0M_K t ht
      simp only [ite_true, add_zero, hmom_F0M] at hhyd
      have hμp : ∀ v, 0 < μ v := fun v => by
        have := hU.1; have := micro_temperature hU; dsimp [μ, localMaxwellian]; positivity
      have hK0_H : ∀ x, Integrable (fun v => (ck.initLayer F0M (t / ε) x v) ^ 2 / μ v) := fun x => by
        apply (hlay.2 x).2.2.1.mono'
          ((((hlay.2 x).1.pow_const 2).div (micro_maxwellian_meas Ubar))).aestronglyMeasurable
        filter_upwards with v
        change ‖(ck.initLayer F0M (t / ε) x v) ^ 2 / μ v‖ ≤ _
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμp v).le)]
        apply div_le_div_of_nonneg_right _ (hμp v).le
        have hex : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp_iff.mpr (by positivity)
        exact le_mul_of_one_le_left (sq_nonneg _) hex
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hstep := micro_hyd_moments_L1 hU zero_lt_one hB.le (by positivity) (by
          have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
          have := ck.hC0; positivity)
        hqp Cw CH hCw hCH hCw_pf hCH_pf hU_phys
        hF'tm hFMtm
        (hF'pt t) (euler_bv_measurable (hUM_bv t ht)) (smallBV_pointwise_bound (hUM_bv t ht))
        (hF'def_all t ht) (fun x => (hlay.2 x).1) (fun x => (hlay.2 x).2.1) hK0_H
        hhyd.1 hhyd.2.1 hhyd.2.2
      have hae_eq : (fun x => (moments (F' t x) - UM t x).norm) =ᵐ[volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))]
          (fun x => (moments (F' t x) - Uper t x).norm) := by
        filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with x hx hxI
        dsimp only [Uper, UM]; rw [hx ⟨by linarith [hxI.1], by linarith [hxI.2]⟩]
      refine ⟨hstep.1.congr hae_eq, ?_⟩
      rw [← integral_congr_ae hae_eq]
      refine hstep.2.trans ?_
      have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
      have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
      have hnn1 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) := (Real.exp_pos _).le
      have hnn2 : 0 ≤ omegaRate T ε * d0 := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      nlinarith only [hstep.2, mul_le_mul_of_nonneg_right h1 hnn1, mul_le_mul_of_nonneg_right h2 hnn2]
    refine ⟨Uper, hUper_sol, hUper_uniq, F', hflow'.meas, hflow'.per, hflow'.mild, hflow'.init,
      ?_, fun t ht s hs1 hslog => by simpa only [div_one] using (hchaos t ht s hs1 hslog).2,
      ?_, fun t ht => by simpa only [div_one] using (hweighted t ht).2.2.2.1,
      ?_, fun ht hMψ hψ hψb => by simpa only [div_one, one_smul] using hemp ht hMψ hψ hψb,
      fun t ht => (hL1_all t ht).2, ?_⟩
    · rw [div_mul_cancel₀ _ hd.ne']; exact hflow'.bound
    · intro t ht s hs1 hslog
      let wrap1 : Vel → ℝ := fun x => if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1
      have hwrap_m : Measurable wrap1 := by
        dsimp only [wrap1]
        have hx0 : Measurable (fun x : Vel => x 0) := (EuclideanSpace.proj 0).continuous.measurable
        exact Measurable.ite (measurableSet_lt hx0 measurable_const)
          (measurable_const.mul hx0) ((measurable_const.mul hx0).sub measurable_const)
      have hwrap_Uper : ∀ x : Vel, Uper t (wrap1 x) = Uper t (x 0) := fun x => by
        dsimp only [wrap1]; split_ifs
        · simp
        · have := (hUper_sol.1 t ht (1 * x 0 - 1)).symm; simpa only [sub_add_cancel, one_mul] using this
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hF'tm : Measurable (Function.uncurry (F' t)) :=
        hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hFMtm : Measurable (Function.uncurry (FM t)) :=
        hckM.1.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop)
      have hF'mass : (∫ x in Set.Icc (-(1 / 2 : ℝ)) (1 / 2), ∫ v : Vel, F' t x v) = 1 * D.Mbar := by
        rw [hflow'.mass t ht, hM, one_mul]
      have hF'rho : ∀ x : ℝ, (∫ v : Vel, F' t x v) ≤ D.Mbar * R_rho := fun x =>
        hF'rho_gen hMa (hF'tm.comp (show Measurable (fun v : Vel => (x, v)) by fun_prop)) (hF'pt t x)
      obtain ⟨hMm_per, hM_per_int, hM_per_L1⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
      obtain ⟨hMm_M, _, _⟩ := micro_maxwellian_phase_L1 hU zero_lt_one hδM.le
        (fun U hUb => (hU_phys U hUb).1) (euler_bv_measurable (hUM_bv t ht))
        (smallBV_pointwise_bound (hUM_bv t ht))
      have hhyd := ck.thm2_2_hydro_noneq he he1 le_rfl zero_le_one hd.le hdck hT
        hF0M_m hF0M_ev hF0M_nn hF0M_K t ht
      simp only [ite_true, add_zero, hmom_F0M] at hhyd
      have hU0M_phys : ∀ y, (truncEulerM M Ubar U0 y).IsPhysical := fun y => by
        dsimp only [truncEulerM]; split_ifs
        · exact (hU_phys (U0 y) (hU0_pt y)).1
        · exact hU
      have hK0_ae0 : ∀ x, ∀ᵐ v : Vel, ck.initLayer F0M (t / ε) x v = 0 := fun x => by
        have hm' : Measurable (Function.uncurry (fun y w => localMaxwellian (truncEulerM M Ubar U0 y) w)) := by
          simpa only [← hF0M_eq_maxw] using hF0M_m
        have hev' : ∀ y, IsTransverselyEven (fun w => localMaxwellian (truncEulerM M Ubar U0 y) w) := fun y => by
          rw [← congrFun hF0M_eq_maxw y]; exact hF0M_ev y
        have hnn' : ∀ y w, 0 ≤ localMaxwellian (truncEulerM M Ubar U0 y) w := fun y w => by
          rw [← congrFun (congrFun hF0M_eq_maxw y) w]; exact hF0M_nn y w
        have hK' : HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2)
            (fun y w => localMaxwellian (truncEulerM M Ubar U0 y) w) d0 := by
          simpa only [← hF0M_eq_maxw] using hF0M_K
        simpa only [← hF0M_eq_maxw] using
          micro_initLayer_zero_of_maxwellian hU ck hd.le hdck hU0M_phys hm' hev' hnn' hK' (div_nonneg ht.1 he.le) x
      have hH_ae : ∀ᵐ x : ℝ, Integrable (fun v : Vel =>
          (FM t x v - localMaxwellian (UM t x) v) ^ 2 / μ v) := by
        filter_upwards [hhyd.1] with x hx
        refine hx.congr ?_
        filter_upwards [hK0_ae0 x] with v hv
        rw [hv, sub_zero]
      have hH_eq : ∀ x : ℝ, normH μ (fun v => FM t x v - localMaxwellian (UM t x) v) =
          normH μ (fun v => FM t x v - ck.initLayer F0M (t / ε) x v - localMaxwellian (UM t x) v) := fun x => by
        unfold normH normHsq; congr 1
        refine integral_congr_ae ?_
        filter_upwards [hK0_ae0 x] with v hv
        rw [hv, sub_zero]
      have hH_L1_int : Integrable (fun x : ℝ => normH μ (fun v => FM t x v - localMaxwellian (UM t x) v)) := by
        simp_rw [hH_eq]; exact hhyd.2.1
      have hH_L1 : normL1XH Set.univ μ (fun x v => FM t x v - localMaxwellian (UM t x) v) ≤
          ck.C0 * omegaRate T ε * d0 := by
        unfold normL1XH; simp_rw [hH_eq]; exact hhyd.2.2
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      obtain ⟨_, hFG_M_L1⟩ := micro_L1_phase_from_hyd hU zero_lt_one (by positivity) (by have := ck.hC0; positivity)
        Cw CH hCH hCw_pf hCH_pf hF'tm hFMtm hMm_M (hF'def_all t ht) hH_ae hH_L1_int hH_L1
      have hae_UM_Uper : ∀ᵐ p : Vel × Vel ∂microPhaseMeasure,
          UM t (wrap1 p.1) = Uper t (wrap1 p.1) := by
        have hae_I : ∀ᵐ y ∂(volume.restrict (Set.Icc (-(1 / 2 : ℝ)) (1 / 2))), UM t y = Uper t y := by
          filter_upwards [ae_restrict_of_ae (hUper_eq t ht), ae_restrict_mem measurableSet_Icc] with y hy hyI
          exact (hy ⟨by linarith [hyI.1], by linarith [hyI.2]⟩).symm
        have hae_map : ∀ᵐ y ∂(Measure.map wrap1 (volume.restrict unitCube3)), UM t y = Uper t y := by
          rw [micro_wrapL_map_eq zero_lt_one]; exact Measure.ae_smul_measure hae_I _
        exact Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map hwrap_m.aemeasurable hae_map)
      have hFG_per_L1 : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
            ∂microPhaseMeasure) ≤
          C1 * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) := by
        have heq : (∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (Uper t (wrap1 p.1)) p.2|
              ∂microPhaseMeasure) =
            ∫ p : Vel × Vel, |F' t (wrap1 p.1) p.2 - localMaxwellian (UM t (wrap1 p.1)) p.2|
              ∂microPhaseMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [hae_UM_Uper] with p hp; rw [hp]
        rw [heq]
        have h1 : Cw * (Cg * dg) ≤ Chyd := hCw_Chyd
        have h2 : CH * ck.C0 ≤ Chyd := hCH_Chyd
        have hChyd_C1' : Chyd ≤ C1 := hChyd_C1
        refine hFG_M_L1.trans ?_
        rw [inv_one, mul_one]
        nlinarith only [h1, h2, hChyd_C1, Real.exp_pos (-((γ * T + 1) / ε)), mul_nonneg hω_nn hd.le]
      have hM_M1 : (∫ p : Vel × Vel, |localMaxwellian (Uper t (wrap1 p.1)) p.2| ∂microPhaseMeasure) ≤ M1 := by
        have h1 : Ubar.ρ + δM ≤ Ubar.ρ + δM + CH * ck.C0 * B0_lay :=
          le_add_of_nonneg_right (by have := ck.hC0; positivity)
        exact hM_per_L1.trans (h1.trans hUM_M1)
      have hFM1 : D.Mbar ≤ M1 := hMP.trans hP_M1
      have hch := hchaos t ht s hs1 hslog
      have hbd := micro_dhm_euler_product_bound
        (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0))
        hU zero_lt_one hMp hB.le hqp hehs hehs1 hR_rho
        (by linarith) (by positivity) (by simpa only [div_one] using dhm.corrFn_measurable s t ht) hF'tm
        (fun x => funext fun v => hflow'.per t x v) (hF'nn t ht) (hF'pt t) hF'mass hF'rho
        hMm_per hM_per_int hM_M1 hFM1 hFG_per_L1
        (by simpa only [div_one] using hch.2) (by simpa only [div_one] using hch.1)
      have heq_int : (∫ z : Fin s → Vel × Vel,
          if ∀ i, (z i).1 ∈ unitCube3 then
            |D.Mbar ^ s * D.corrFn s t z -
              ∏ i : Fin s, localMaxwellian (Uper t ((z i).1 0)) (z i).2|
          else 0) =
          ∫ z : Fin s → Vel × Vel,
            if ∀ i, (z i).1 ∈ unitCube3 then
              |D.Mbar ^ s * D.corrFn s (t / 1) z -
                ∏ i : Fin s, localMaxwellian (Uper t (wrap1 (z i).1)) (z i).2|
            else 0 := by
        congr 1; funext z; rw [div_one]
        split_ifs with hz
        · congr 2; refine Finset.prod_congr rfl fun i _ => by rw [hwrap_Uper (z i).1]
        · rfl
      rw [heq_int]
      exact hbd.trans (by
        rw [hCprod_eq]
        exact micro_dhm_product_collapse
          (E1 := C1 * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0))
          (E_err := Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0)
          hs1 hMp hMP hP hR_rho hM1 (by positivity) hC1
          (by positivity) le_rfl hehs)
    · intro t ht
      have hω_nn : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hw1 : Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 (t / 1) (fun _ => p) - rescaledBoltzmann 1 D.Mbar F' (t / 1) p.1 p.2|)
          microPhaseMeasure := by
        rw [div_one]; exact (hweighted t ht).1
      have hpt := (micro_physical_moments_and_transverse
        (E_mom := Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ)
        hU zero_lt_one hMp hB.le hqp
        (by positivity) (by positivity) hδM.le
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        (by simpa only [div_one] using dhm.corrFn_measurable 1 t ht)
        hw1
        (by simpa only [div_one] using (hweighted t ht).2.2.2.1)
        (hL1_all t ht).1 (hL1_all t ht).2).1
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hpt_eq : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) =
          1 * (∫ x in unitCube3,
            (moments (fun v => D.Mbar * D.corrFn 1 (t / 1) (fun _ => (x, v))) -
              Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).norm) := by
        rw [one_mul, div_one]; congr 1; funext x; simp only [one_mul]; rw [hwrap_eq x]
      have hpt' : (∫ x in unitCube3,
          (moments (fun v => D.Mbar * D.corrFn 1 t (fun _ => (x, v))) - Uper t (x 0)).norm) ≤
          2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
            Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) := by
        rw [hpt_eq]; exact hpt.trans (by simp only [mul_one]; exact le_rfl)
      have hcomb : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) +
          Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) ≤
          Ctrans * (|Real.log D.εHS| * D.εHS ^ dhm.θ +
            Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) := by
        have h1 : 2 * D.Mbar * Cm ≤ Ctrans :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMP (by norm_num)) hCm.le).trans h2PCm_Ctrans
        have h2 : Chyd ≤ Ctrans := hChyd_Ctrans
        have hn1 : 0 ≤ |Real.log D.εHS| * D.εHS ^ dhm.θ := by positivity
        have hn2 : 0 ≤ Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0 := by positivity
        have heq : 2 * D.Mbar * (Cm * |Real.log D.εHS| * D.εHS ^ dhm.θ) =
            (2 * D.Mbar * Cm) * (|Real.log D.εHS| * D.εHS ^ dhm.θ) := by ring
        rw [heq]; linarith only [mul_le_mul_of_nonneg_right h1 hn1, mul_le_mul_of_nonneg_right h2 hn2]
      exact hpt'.trans hcomb
    · intro t ψ Mψ ζ ht hMψ hζ hψm hψb
      have hE_nn : 0 ≤ Chyd * (Real.exp (-((γ * T + 1) / ε)) + omegaRate T ε * d0) := by
        have : 0 ≤ omegaRate T ε := by unfold omegaRate; exact le_min hT.le (by positivity)
        positivity
      have hUper_ball : ∀ x, (Uper t x - Ubar).norm ≤ δM := fun x =>
        (smallPeriodicBV_pointwise_bound (hUper_sol.1 t ht) (hUper_sol.2.1 t ht) x).trans (by linarith [h3d_δM])
      have hch := micro_chebyshev_from_L1 hU zero_lt_one hMp hB.le hqp hCe hMψ hζ hE_nn hδM.le hehs ht
        (hflow'.meas.comp (show Measurable (fun p : ℝ × Vel => (t, p.1, p.2)) by fun_prop))
        (fun x => funext fun v => hflow'.per t x v) (hF'pt t)
        (euler_periodic_bv_measurable (hUper_sol.1 t ht) (hUper_sol.2.1 t ht)) hUper_ball
        hemp (hL1_all t ht).1 (hL1_all t ht).2 hψm hψb
      have hwrap_eq : ∀ x : Vel, Uper t (if x 0 < 1 / 2 then x 0 else x 0 - 1) = Uper t (x 0) :=
        fun x => by
          split_ifs
          · rfl
          · have := (hUper_sol.1 t ht (x 0 - 1)).symm; simpa only [sub_add_cancel] using this
      have hch_eq : (⟨∫ x in unitCube3, ψ x * (Uper t (x 0)).ρ,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).m,
          ∫ x in unitCube3, ψ x * (Uper t (x 0)).E⟩ : EulerState) =
          ⟨∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).ρ,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).m,
           ∫ x in unitCube3, ψ ((1 : ℝ) • x) * (Uper t (if x 0 < 1 / 2 then 1 * x 0 else 1 * x 0 - 1)).E⟩ := by
        congr 1 <;> (congr 1; funext x; simp only [one_smul, one_mul]; rw [hwrap_eq x])
      dsimp only
      rw [hch_eq]
      exact hch.trans (by simp only [inv_one, mul_one, mul_assoc]; exact le_rfl)

end HardSphereEuler
