-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.External.BoltzmannCollision
public import Mathlib.Analysis.BoundedVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Core Definitions: Planar Hard-Sphere Boltzmann Equation, Periodic Domains, and Entropy Functionals

All core mathematical definitions used in the formal statements of the periodic Boltzmann bridge,
microscopic empirical-field bounds, and entropy-production estimates live in this module (building
on the hard-sphere collision kinematics in `HardSphereEuler.External.BoltzmannCollision`, with
external preprint input structures and strict finite-variation predicates in
`HardSphereEuler.ExternalInputs`).

## Conventions
- Planar 1D-in-$x_1$, 3D-in-$v$ velocity space `Vel := EuclideanSpace ℝ (Fin 3)` with longitudinal
  unit vector `e1 := EuclideanSpace.single 0 1`.
- Hard-sphere collision constant `c_* = 1/2` so `boltzmannQ F F = boltzmannQ_DHM F` identically
  and collision entropy dissipation carries prefactor `c_*/4 = 1/8`.
- `xlogx r = r * Real.log r` satisfies `xlogx 0 = 0` automatically since `Real.log 0 = 0` in
  Mathlib.
- Periodic domains $\mathbb{T}^1_L = \mathbb{R}/(L\mathbb{Z})$ and $\mathbb{T}^1 = \mathbb{R}/\mathbb{Z}$
  are represented via $L$-periodic (respectively $1$-periodic) functions on $\mathbb{R}$ integrated
  over their fundamental period $[-L/2, L/2]$ (respectively $[-1/2, 1/2]$ or $[0, 1]$), matching the
  universal-cover lifts used throughout Sections 4–5 of the paper.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff

namespace HardSphereEuler

/-! ### 1. Velocity Space, Macroscopic Euler States, and Local Maxwellians (§1.2) -/

/-- Three-dimensional velocity space $\mathbb{R}^3$. -/
abbrev Vel : Type := EuclideanSpace ℝ (Fin 3)

/-- Longitudinal unit basis vector $e_1 = (1, 0, 0) \in \mathbb{R}^3$. -/
noncomputable def e1 : Vel := EuclideanSpace.single 0 1

/-- Japanese bracket $\langle v \rangle := (1 + \|v\|^2)^{1/2}$. -/
noncomputable def velBracket (v : Vel) : ℝ := Real.sqrt (1 + ‖v‖ ^ 2)

/-- Spatial Japanese bracket $\langle x \rangle := (1 + x^2)^{1/2}$. -/
noncomputable def spaceBracket (x : ℝ) : ℝ := Real.sqrt (1 + x ^ 2)

/-- Conserved planar macroscopic Euler state $U = (\rho, m, E)^{\mathsf{T}}$. -/
@[ext]
structure EulerState where
  ρ : ℝ
  m : ℝ
  E : ℝ

/-- Pointwise addition of Euler states (for differences $U - \bar U$). -/
instance : Add EulerState where
  add a b := ⟨a.ρ + b.ρ, a.m + b.m, a.E + b.E⟩

/-- Pointwise subtraction of Euler states. -/
instance : Sub EulerState where
  sub a b := ⟨a.ρ - b.ρ, a.m - b.m, a.E - b.E⟩

/-- Pointwise negation of Euler states. -/
instance : Neg EulerState where
  neg a := ⟨-a.ρ, -a.m, -a.E⟩

/-- Zero Euler state. -/
instance : Zero EulerState where
  zero := ⟨0, 0, 0⟩

/-- Scalar multiplication on Euler states. -/
instance : SMul ℝ EulerState where
  smul c a := ⟨c * a.ρ, c * a.m, c * a.E⟩

/-- $\ell^1$ norm on $\mathbb{R}^3$ for Euler states (equivalent to Euclidean norm). -/
def EulerState.norm (U : EulerState) : ℝ := |U.ρ| + |U.m| + |U.E|

/-- Distance between Euler states. -/
def EulerState.dist (U V : EulerState) : ℝ := (U - V).norm

/-- Physicality condition: $\rho > 0$ and $2 \rho E > m^2$ (strictly positive temperature). -/
def EulerState.IsPhysical (U : EulerState) : Prop :=
  0 < U.ρ ∧ U.m ^ 2 < 2 * U.ρ * U.E

/-- Bulk longitudinal velocity $u = m / \rho$. -/
noncomputable def EulerState.bulkVel (U : EulerState) : ℝ := U.m / U.ρ

/-- Gas temperature $\theta = (2 \rho E - m^2) / (3 \rho^2)$. -/
noncomputable def EulerState.temp (U : EulerState) : ℝ :=
  (2 * U.ρ * U.E - U.m ^ 2) / (3 * U.ρ ^ 2)

/-- Ideal monatomic gas pressure $\pi = \rho \theta$. -/
noncomputable def EulerState.pressure (U : EulerState) : ℝ := U.ρ * U.temp

/-- Reference sound speed $c = \sqrt{5 \theta / 3}$. -/
noncomputable def EulerState.soundSpeed (U : EulerState) : ℝ :=
  Real.sqrt (5 * U.temp / 3)

/-- 1D full compressible Euler flux $\mathcal{F}(U) = (m, m u + \rho\theta, (E + \rho\theta) u)$. -/
noncomputable def EulerState.flux (U : EulerState) : EulerState :=
  ⟨U.m, U.m * U.bulkVel + U.pressure, (U.E + U.pressure) * U.bulkVel⟩

/-- Planar local Maxwellian $M_U(v) = \frac{\rho}{(2\pi\theta)^{3/2}} \exp\bigl(-\frac{|v - u e_1|^2}{2\theta}\bigr)$. -/
noncomputable def localMaxwellian (U : EulerState) (v : Vel) : ℝ :=
  U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2) *
    Real.exp (-(‖v - U.bulkVel • e1‖ ^ 2) / (2 * U.temp))

/-- Conserved kinetic moments $\mathcal{M} F = \int_{\mathbb{R}^3} (1, v_1, \frac{1}{2}|v|^2) F(v)\,dv$. -/
noncomputable def moments (F : Vel → ℝ) : EulerState :=
  ⟨∫ v : Vel, F v, ∫ v : Vel, v 0 * F v, ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F v⟩

/-- Physical mathematical Euler entropy density $\eta(U) = \rho \log(\rho / (2\pi\theta)^{3/2}) - \frac{3}{2}\rho$. -/
noncomputable def eulerEntropy (U : EulerState) : ℝ :=
  U.ρ * Real.log (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) - (3 / 2 : ℝ) * U.ρ

/-- Physical mathematical Euler entropy flux $q(U) = u\,\eta(U)$. -/
noncomputable def eulerEntropyFlux (U : EulerState) : ℝ :=
  U.bulkVel * eulerEntropy U

/-- Physical specific entropy $s_{\mathrm{ph}}(U) = \frac{3}{2}\log\theta - \log\rho + \frac{3}{2}(1 + \log(2\pi))$. -/
noncomputable def specificEntropy (U : EulerState) : ℝ :=
  (3 / 2 : ℝ) * Real.log U.temp - Real.log U.ρ + (3 / 2 : ℝ) * (1 + Real.log (2 * Real.pi))

/-- Exact Rankine–Hugoniot monatomic shock entropy jump $d(R) = \frac{3}{2}\log R - \frac{5}{2}\log\frac{4R+1}{R+4}$. -/
noncomputable def rhShockDissipation (R : ℝ) : ℝ :=
  (3 / 2 : ℝ) * Real.log R - (5 / 2 : ℝ) * Real.log ((4 * R + 1) / (R + 4))

/-- Reflection flipping the second velocity component $v_2 \mapsto -v_2$. -/
noncomputable def flipV2 (v : Vel) : Vel :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 1 then -v i else v i)

/-- Reflection flipping the third velocity component $v_3 \mapsto -v_3$. -/
noncomputable def flipV3 (v : Vel) : Vel :=
  WithLp.toLp 2 (fun i : Fin 3 => if i = 2 then -v i else v i)

/-- Separate transverse evenness in $v_2$ and in $v_3$. -/
def IsTransverselyEven (F : Vel → ℝ) : Prop :=
  (∀ v : Vel, F (flipV2 v) = F v) ∧ (∀ v : Vel, F (flipV3 v) = F v)

/-! ### 2. Gaussian Weights, Collision Operator, Collision Frequency, and Linearized Operator (§1.2, §2.1, §2.3) -/

/-- Shifted Gaussian weight $w_{q,\bar u}(v) = e^{q |v - \bar u e_1|^2}$. -/
noncomputable def weightQ (q ubar : ℝ) (v : Vel) : ℝ :=
  Real.exp (q * ‖v - ubar • e1‖ ^ 2)

/-- Unshifted Gaussian weight $w_q(v) = e^{q |v|^2}$. -/
noncomputable def weightQ0 (q : ℝ) (v : Vel) : ℝ :=
  Real.exp (q * ‖v‖ ^ 2)

/-- Hard-sphere collision frequency $\nu_F(v) = \pi \int_{\mathbb{R}^3} |v - v_*| F(v_*)\,dv_*$ ($c_* = 1/2$). -/
noncomputable def collFreq (F : Vel → ℝ) (v : Vel) : ℝ :=
  Real.pi * ∫ vStar : Vel, ‖v - vStar‖ * F vStar

/-- Explicit lower collision-frequency constant $\nu_0(\bar U) = \frac{\pi}{2}\bar\rho \min(1, 2\sqrt{2\bar\theta/\pi})$ of Lemma 2.2. -/
noncomputable def nuLowerConst (Ubar : EulerState) : ℝ :=
  (Real.pi / 2) * Ubar.ρ * min 1 (2 * Real.sqrt (2 * Ubar.temp / Real.pi))

/-- Explicit upper collision-frequency constant $\nu_1(\bar U) = \pi\bar\rho(1 + 2\sqrt{2\bar\theta/\pi})$ of Lemma 2.2. -/
noncomputable def nuUpperConst (Ubar : EulerState) : ℝ :=
  Real.pi * Ubar.ρ * (1 + 2 * Real.sqrt (2 * Ubar.temp / Real.pi))

lemma nuLowerConst_pos {Ubar : EulerState} (hU : Ubar.IsPhysical) :
    0 < nuLowerConst Ubar := by
  unfold nuLowerConst
  have hρ : 0 < Ubar.ρ := hU.1
  have hθ : 0 < Ubar.temp := by
    unfold EulerState.temp
    exact div_pos (by linarith [hU.2]) (by positivity)
  have hmin : 0 < min (1 : ℝ) (2 * Real.sqrt (2 * Ubar.temp / Real.pi)) :=
    lt_min zero_lt_one (by positivity)
  positivity

/-- Symmetric bilinear hard-sphere gain operator $Q^+(F, G)(v)$ at $c_* = 1/2$. -/
noncomputable def boltzmannQPlus (F G : Vel → ℝ) (v : Vel) : ℝ :=
  (1 / 4 : ℝ) * ∫ vStar : Vel,
    (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
      (F (elasticPostVel v vStar σ) * G (elasticPostVelStar v vStar σ) +
       G (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ))
      ∂(sphereSurfaceMeasure 3))

/-- Symmetric bilinear hard-sphere loss operator $Q^-(F, G)(v)$ at $c_* = 1/2$. -/
noncomputable def boltzmannQMinus (F G : Vel → ℝ) (v : Vel) : ℝ :=
  (1 / 4 : ℝ) * ∫ vStar : Vel,
    (∫ σ : Vel, |inner ℝ (v - vStar) σ| * (F v * G vStar + G v * F vStar)
      ∂(sphereSurfaceMeasure 3))

/-- Symmetric bilinear hard-sphere collision operator $Q(F, G)(v)$ at $c_* = 1/2$. -/
noncomputable def boltzmannQ (F G : Vel → ℝ) (v : Vel) : ℝ :=
  (1 / 4 : ℝ) * ∫ vStar : Vel,
    (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
      (F (elasticPostVel v vStar σ) * G (elasticPostVelStar v vStar σ) +
       G (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) -
       F v * G vStar - G v * F vStar)
      ∂(sphereSurfaceMeasure 3))

/-- Deng–Hani–Ma hard-sphere collision operator $Q_{\mathrm{DHM}}(n, n)(v)$ (DHM eq. 1.15). -/
noncomputable def boltzmannQ_DHM (n : Vel → ℝ) (v : Vel) : ℝ :=
  ∫ vStar : Vel,
    (∫ σ : Vel, max (inner ℝ (v - vStar) σ) 0 *
      (n (elasticPostVel v vStar σ) * n (elasticPostVelStar v vStar σ) - n v * n vStar)
      ∂(sphereSurfaceMeasure 3))

/-- Linearized Carleman–Grad compact operator $K_\mu g := 2 Q^+(\mu, g) - \nu_g \mu$. -/
noncomputable def linearK (μ g : Vel → ℝ) (v : Vel) : ℝ :=
  2 * boltzmannQPlus μ g v - collFreq g v * μ v

/-- Galilean boost $\widetilde F(t, \tilde x, \tilde v) := F(t, \tilde x + \bar u t, \tilde v + \bar u e_1)$. -/
noncomputable def galileanBoost (ubar : ℝ) (F : ℝ → ℝ → Vel → ℝ) (t x : ℝ) (v : Vel) : ℝ :=
  F t (x + ubar * t) (v + ubar • e1)

/-- Velocity-only shift $\tilde f(\tilde v) := f(\tilde v + \bar u e_1)$. -/
noncomputable def velShift (ubar : ℝ) (f : Vel → ℝ) (v : Vel) : ℝ :=
  f (v + ubar • e1)

/-! ### 3. Weighted Hilbert Norms, Essential Sup Norms, and Total Variation -/

/-- Squared $H$-norm $\|g\|_H^2 = \int_{\mathbb{R}^3} g(v)^2 \mu(v)^{-1}\,dv$. -/
noncomputable def normHsq (μ g : Vel → ℝ) : ℝ :=
  ∫ v : Vel, (g v) ^ 2 / μ v

/-- $H$-norm $\|g\|_H = \sqrt{\int g(v)^2 \mu(v)^{-1}\,dv}$. -/
noncomputable def normH (μ g : Vel → ℝ) : ℝ :=
  Real.sqrt (normHsq μ g)

/-- Weighted Hilbert norm $\|g\|_{H_\beta} = \sqrt{\int e^{2\beta|v|^2} g(v)^2 \mu(v)^{-1}\,dv}$. -/
noncomputable def normHbeta (μ : Vel → ℝ) (β : ℝ) (g : Vel → ℝ) : ℝ :=
  Real.sqrt (∫ v : Vel, Real.exp (2 * β * ‖v‖ ^ 2) * (g v) ^ 2 / μ v)

/-- Dissipation Hilbert norm $\|g\|_V = \sqrt{\int \nu(v) g(v)^2 \mu(v)^{-1}\,dv}$. -/
noncomputable def normV (μ g : Vel → ℝ) : ℝ :=
  Real.sqrt (∫ v : Vel, collFreq μ v * (g v) ^ 2 / μ v)

/-- Dual dissipation Hilbert norm $\|g\|_{V'} = \sqrt{\int \nu(v)^{-1} g(v)^2 \mu(v)^{-1}\,dv}$. -/
noncomputable def normVPrime (μ g : Vel → ℝ) : ℝ :=
  Real.sqrt (∫ v : Vel, (g v) ^ 2 / (collFreq μ v * μ v))

/-- Essential supremum of `weightQ q ubar v * |g v|` in $v \in \mathbb{R}^3$. -/
noncomputable def essSupV (q ubar : ℝ) (g : Vel → ℝ) : ℝ :=
  (eLpNorm (fun v : Vel => weightQ q ubar v * g v) ⊤ volume).toReal

/-- Essential supremum of `weightQ q ubar v * |g x v|` on $\mathbb{R} \times \mathbb{R}^3$. -/
noncomputable def essSupXV (q ubar : ℝ) (g : ℝ → Vel → ℝ) : ℝ :=
  (eLpNorm (fun p : ℝ × Vel => weightQ q ubar p.2 * g p.1 p.2) ⊤ volume).toReal

/-- Essential supremum of `weightQ q ubar v * |g x v|` on a spatial subset $S \times \mathbb{R}^3$. -/
noncomputable def essSupOnXV (S : Set ℝ) (q ubar : ℝ) (g : ℝ → Vel → ℝ) : ℝ :=
  (eLpNorm (fun p : ℝ × Vel => weightQ q ubar p.2 * g p.1 p.2) ⊤
    ((volume.restrict S).prod volume)).toReal

/-- Spatial total variation of a macroscopic Euler state on a set $S \subset \mathbb{R}$,
measured with the $\ell^1$ metric on $\mathbb{R}^3$. -/
noncomputable def eulerTV (U : ℝ → EulerState) (S : Set ℝ) : ℝ≥0∞ :=
  eVariationOn (fun x => (U x).ρ) S +
  eVariationOn (fun x => (U x).m) S +
  eVariationOn (fun x => (U x).E) S

/-- Small-BV data size $D_0(U_0) = \|U_0 - \bar U\|_{L^\infty(\mathbb{R})} + \mathrm{TV}_{\mathbb{R}}(U_0)$. -/
noncomputable def smallBVNorm (Ubar : EulerState) (U0 : ℝ → EulerState) : ℝ :=
  (eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume).toReal + (eulerTV U0 Set.univ).toReal

/-- Periodic total variation of $U_0$ on one period $[0, L]$. -/
noncomputable def eulerPeriodicTV (L : ℝ) (U : ℝ → EulerState) : ℝ :=
  (eulerTV U (Set.Icc 0 L)).toReal

/-- Spatial $L^\infty_x H_\beta$ norm of a kinetic perturbation. -/
noncomputable def normLinfXHbeta (μ : Vel → ℝ) (β : ℝ) (g : ℝ → Vel → ℝ) : ℝ :=
  (eLpNorm (fun x : ℝ => normHbeta μ β (g x)) ⊤ volume).toReal

/-- Spatial total variation of a kinetic function in $H_\beta$ on a set $S \subset \mathbb{R}$. -/
noncomputable def kineticTV (μ : Vel → ℝ) (β : ℝ) (F : ℝ → Vel → ℝ) (S : Set ℝ) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (p : Fin (n + 1) → ℝ) (_ : Monotone p) (_ : ∀ i, p i ∈ S),
    ∑ i : Fin n, ENNReal.ofReal (normHbeta μ β (fun v => F (p i.succ) v - F (p i.castSucc) v))

/-- Spatial $L^1(S; H)$ norm $\int_S \|g(x)\|_H\,dx$. -/
noncomputable def normL1XH (S : Set ℝ) (μ : Vel → ℝ) (g : ℝ → Vel → ℝ) : ℝ :=
  ∫ x in S, normH μ (g x)

/-! ### 4. Mild Solutions, Signed Integral Solutions, Periodicity, and Cone Weights (§2.2–§4) -/

/-- Spatial $L$-periodicity $F(t, x + L, v) = F(t, x, v)$. -/
def IsSpatiallyPeriodic (L : ℝ) (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∀ t x v, F t (x + L) v = F t x v

/-- Spatial $L$-periodicity for a time-independent function $f(x + L) = f(x)$. -/
def IsPeriodic1D {α : Type*} (L : ℝ) (f : ℝ → α) : Prop :=
  ∀ x : ℝ, f (x + L) = f x

/-- Signed integral solution of the planar Boltzmann equation on $[t_0, t_1]$. -/
def IsSignedIntegralSolOn (ε t0 t1 : ℝ) (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel,
    F t p.1 p.2 = F t0 (p.1 - (t - t0) * p.2 0) p.2 +
      ε⁻¹ * ∫ s in t0..t,
        boltzmannQ (F s (p.1 - (t - s) * p.2 0)) (F s (p.1 - (t - s) * p.2 0)) p.2

/-- Nonnegative mild solution of the planar Boltzmann equation on $[t_0, t_1]$. -/
def IsMildSolOn (ε t0 t1 : ℝ) (F : ℝ → ℝ → Vel → ℝ) : Prop :=
  (∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel, 0 ≤ F t p.1 p.2) ∧
  IsSignedIntegralSolOn ε t0 t1 F

/-- Exponential (Duhamel) integral equation for $g = F - \mu$ on $[t_0, t_1]$. -/
def IsExpMildSolOn (μ : Vel → ℝ) (ε t0 t1 : ℝ) (g : ℝ → ℝ → Vel → ℝ) : Prop :=
  ∀ t ∈ Set.Icc t0 t1, ∀ᵐ p : ℝ × Vel,
    g t p.1 p.2 =
      Real.exp (-(collFreq μ p.2 * (t - t0) / ε)) * g t0 (p.1 - (t - t0) * p.2 0) p.2 +
      ε⁻¹ * ∫ s in t0..t,
        Real.exp (-(collFreq μ p.2 * (t - s) / ε)) *
          (linearK μ (g s (p.1 - (t - s) * p.2 0)) p.2 +
           boltzmannQ (g s (p.1 - (t - s) * p.2 0)) (g s (p.1 - (t - s) * p.2 0)) p.2)

/-- Exterior kinetic comparison cone weight $\Psi(t, x) = \kappa(|x| - R_0 - \Lambda t)_+$. -/
def extConeWeight (κ R0 Λ : ℝ) (t x : ℝ) : ℝ :=
  κ * max (|x| - R0 - Λ * t) 0

/-- Boosted exterior cone weight $\Psi_{\bar u}(t, x) = \kappa(|x - \bar u t| - R_0 - \Lambda_0 t)_+$. -/
def extConeWeightBoosted (κ R0 Λ0 ubar : ℝ) (t x : ℝ) : ℝ :=
  κ * max (|x - ubar * t| - R0 - Λ0 * t) 0

/-- Interior kinetic comparison cone weight $\Phi(t, x) = \kappa(M_0 - \Lambda t - |x|)_+$ (Cor. 3.2). -/
def intConeWeight (κ M0 Λ : ℝ) (t x : ℝ) : ℝ :=
  κ * max (M0 - Λ * t - |x|) 0

/-- Boosted interior cone weight $\Phi_{\bar u}(t, x) = \kappa(M_0 - \Lambda_0 t - |x - \bar u t|)_+$. -/
def intConeWeightBoosted (κ M0 Λ0 ubar : ℝ) (t x : ℝ) : ℝ :=
  κ * max (M0 - Λ0 * t - |x - ubar * t|) 0

/-- Periodized perturbation $\widetilde g(t, x, v) = \sum_{k \in \mathbb{Z}} g(t, x - k L, v)$. -/
noncomputable def periodizedSum (L : ℝ) (g : ℝ → ℝ → Vel → ℝ) (t x : ℝ) (v : Vel) : ℝ :=
  ∑' k : ℤ, g t (x - (k : ℝ) * L) v

/-- Smooth 1D mollifier kernel $\phi_\ell(x) = \ell^{-1} \phi(x / \ell)$. -/
noncomputable def scaledMollifier (φ : ℝ → ℝ) (ℓ : ℝ) (x : ℝ) : ℝ :=
  ℓ⁻¹ * φ (x / ℓ)

/-- Valid smooth nonnegative mollifier $\phi \in C_c^\infty(\mathbb{R})$ with $\operatorname{supp}\phi \subset [-1,1]$, $\int \phi = 1$. -/
structure ValidMollifier (φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  nonneg : ∀ x, 0 ≤ φ x
  supp : ∀ x, 1 < |x| → φ x = 0
  integral_one : ∫ x : ℝ, φ x = 1

/-- 1D spatial convolution $(\phi_\ell * f)(x) = \int_{\mathbb{R}} \phi_\ell(x - y) f(y)\,dy$. -/
noncomputable def conv1D (φ : ℝ → ℝ) (ℓ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, scaledMollifier φ ℓ (x - y) * f y

/-- Componentwise 1D convolution of an Euler state. -/
noncomputable def eulerConv1D (φ : ℝ → ℝ) (ℓ : ℝ) (U : ℝ → EulerState) (x : ℝ) : EulerState :=
  ⟨conv1D φ ℓ (fun y => (U y).ρ) x,
   conv1D φ ℓ (fun y => (U y).m) x,
   conv1D φ ℓ (fun y => (U y).E) x⟩

/-- Velocity-pointwise 1D spatial convolution of a kinetic density. -/
noncomputable def kineticConv1D (φ : ℝ → ℝ) (ℓ : ℝ) (F : ℝ → Vel → ℝ) (x : ℝ) (v : Vel) : ℝ :=
  conv1D φ ℓ (fun y => F y v) x

/-- $(2M+1)$-period truncation of a $1$-periodic Euler datum (Thm 4.4). -/
noncomputable def truncEulerM (M : ℕ) (Ubar : EulerState) (U0 : ℝ → EulerState) (x : ℝ) : EulerState :=
  if -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 then U0 x else Ubar

/-- $(2M+1)$-period truncation of a $1$-periodic kinetic datum (Thm 4.4). -/
noncomputable def truncKineticM (M : ℕ) (μ : Vel → ℝ) (F0 : ℝ → Vel → ℝ) (x : ℝ) (v : Vel) : ℝ :=
  if -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 then F0 x v else μ v

/-! ### 5. One-Particle Entropy Functionals and Collision Dissipation (§1.3, §4.3, §5.3) -/

/-- Elementary entropy integrand $x \log x$ (automatically $0$ at $x = 0$ since `Real.log 0 = 0`). -/
noncomputable def xlogx (r : ℝ) : ℝ := r * Real.log r

/-- One-particle Boltzmann entropy density $\mathcal{H}_1[f] = \int_{\mathbb{R}^3} f(v)\log f(v)\,dv$. -/
noncomputable def boltzmannH (f : Vel → ℝ) : ℝ :=
  ∫ v : Vel, xlogx (f v)

/-- One-particle Boltzmann entropy flux $\mathcal{J}_1[f] = \int_{\mathbb{R}^3} v_1 f(v)\log f(v)\,dv$. -/
noncomputable def boltzmannJ (f : Vel → ℝ) : ℝ :=
  ∫ v : Vel, v 0 * xlogx (f v)

/-- Relative entropy density relative to $\mu$: $h_\mu(a) = a\log(a/\mu) - a + \mu$. -/
noncomputable def relEntIntegrand (μv a : ℝ) : ℝ :=
  a * Real.log (a / μv) - a + μv

/-- Integrated relative entropy density $\mathcal{E}_\mu(f) = \int h_\mu(f(v))\,dv$. -/
noncomputable def relEntDensity (μ f : Vel → ℝ) : ℝ :=
  ∫ v : Vel, relEntIntegrand (μ v) (f v)

/-- Integrated relative entropy flux $\mathcal{J}_\mu(f) = \int v_1 h_\mu(f(v))\,dv$. -/
noncomputable def relEntFlux (μ f : Vel → ℝ) : ℝ :=
  ∫ v : Vel, v 0 * relEntIntegrand (μ v) (f v)

/-- Initial relative entropy density $H_0(x_1) = \int F_0(x_1, v) \log(F_0(x_1, v) / M_{U_0(x_1)}(v))\,dv$. -/
noncomputable def initialRelEntropy (F0 : ℝ → Vel → ℝ) (U0 : ℝ → EulerState) (x : ℝ) : ℝ :=
  ∫ v : Vel, F0 x v * Real.log (F0 x v / localMaxwellian (U0 x) v)

/-- Regularized dissipation kernel $\Phi_\lambda(a, b) = (a - b)\log\frac{a+\lambda}{b+\lambda}$. -/
noncomputable def phiLambda (lam a b : ℝ) : ℝ :=
  (a - b) * Real.log ((a + lam) / (b + lam))

/-- Exact nonnegative dissipation kernel $\Phi_0(a, b) \in [0, \infty]$ (CK eq. 13.4). -/
noncomputable def phiZero (a b : ℝ) : ℝ≥0∞ :=
  if a = 0 ∧ b = 0 then 0
  else if a = 0 ∨ b = 0 then ⊤
  else ENNReal.ofReal ((a - b) * Real.log (a / b))

/-- Regularized collision dissipation $D_{H, R_{\mathrm{cut}}}^{(\lambda)}(f)$ with prefactor $c_*/4 = 1/8$. -/
noncomputable def regCollisionDissipation (Rcut lam : ℝ) (f : Vel → ℝ) : ℝ :=
  (1 / 8 : ℝ) * ∫ v in Metric.closedBall (0 : Vel) Rcut,
    (∫ vStar in Metric.closedBall (0 : Vel) Rcut,
      (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
        phiLambda lam
          (f (elasticPostVel v vStar σ) * f (elasticPostVelStar v vStar σ))
          (f v * f vStar)
        ∂(sphereSurfaceMeasure 3)))

/-- Exact hard-sphere Boltzmann collision dissipation $D_H(f) \in [0, \infty]$ with prefactor $1/8$ (Cor. 4.5). -/
noncomputable def exactCollisionDissipation (f : Vel → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (1 / 8 : ℝ) * ∫⁻ v : Vel,
    (∫⁻ vStar : Vel,
      (∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ (v - vStar) σ| *
        phiZero
          (f (elasticPostVel v vStar σ) * f (elasticPostVelStar v vStar σ))
          (f v * f vStar)
        ∂(sphereSurfaceMeasure 3)))

/-- Height-truncated one-particle density $\bar f_1^{(M_{\mathrm{tr}})} = \min(F_1, M_{\mathrm{tr}})$. -/
def heightTrunc (Mtr : ℝ) (F1 : ℝ → ℝ → Vel → ℝ) (t x : ℝ) (v : Vel) : ℝ :=
  min (F1 t x v) Mtr

/-- 4D phase-space mollifier $\Phi_\eta(x_1, v) = \eta^{-4}\phi(x_1/\eta)\prod_{i=1}^3 \phi(v_i/\eta)$. -/
noncomputable def phaseMollifier (φ : ℝ → ℝ) (η : ℝ) (x : ℝ) (v : Vel) : ℝ :=
  η ^ (-(4 : ℤ)) * φ (x / η) * φ (v 0 / η) * φ (v 1 / η) * φ (v 2 / η)

/-- Mesoscopically coarse-grained one-particle density $f_{1,\eta} = \Phi_\eta *_{x_1, v} F_1$. -/
noncomputable def coarseGrainedF1 (φ : ℝ → ℝ) (η : ℝ) (F1 : ℝ → ℝ → Vel → ℝ)
    (t x : ℝ) (v : Vel) : ℝ :=
  ∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F1 t y w

/-! ### 6. Microscopic 3D Hard-Sphere System and Empirical Fields (§1.2, §5) -/

/-- Unit cube $[0, 1)^3 \subset \mathbb{R}^3$ representing the unit 3-torus $\mathbb{T}^3$. -/
def unitCube3 : Set Vel :=
  {x : Vel | ∀ i : Fin 3, 0 ≤ x i ∧ x i < 1}

/-- Periodic box $[-L/2, L/2]^3 \subset \mathbb{R}^3$ representing $\mathbb{T}^3_L$. -/
def boxCube3 (L : ℝ) : Set Vel :=
  {x : Vel | ∀ i : Fin 3, -(L / 2) ≤ x i ∧ x i ≤ L / 2}

/-- Periodic distance between two points on $\mathbb{T}^3$ (minimum over integer lattice shifts). -/
noncomputable def torusDist (x y : Vel) : ℝ :=
  ⨅ k : Fin 3 → ℤ, ‖x - y - WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖

/-- Hard-sphere non-overlap phase space $\mathcal{D}_s \subset (\mathbb{T}^3 \times \mathbb{R}^3)^s$
at diameter $\varepsilon_{\mathrm{HS}}$ (DHM Def. 1.1). -/
def hardSphereDomain (s : ℕ) (εHS : ℝ) : Set (Fin s → Vel × Vel) :=
  {z | ∀ i j : Fin s, i ≠ j → εHS ≤ torusDist (z i).1 (z j).1}

/-- Rescaled unit-torus Boltzmann density $n(\tilde t, \tilde x, v) = \bar M^{-1} F^{\varepsilon,\mathrm{per}}(L\tilde t, L\tilde x_1, v)$. -/
noncomputable def rescaledBoltzmann (L Mbar : ℝ) (Fper : ℝ → ℝ → Vel → ℝ)
    (tTilde : ℝ) (xTilde v : Vel) : ℝ :=
  Mbar⁻¹ * Fper (L * tTilde) (L * xTilde 0) v

/-- Physical-coordinate $s$-particle correlation function $f_s^{\mathrm{phys}}$. -/
noncomputable def physCorrFn (L Mbar : ℝ) (s : ℕ)
    (fTilde : ℝ → (Fin s → Vel × Vel) → ℝ) (t : ℝ) (z : Fin s → Vel × Vel) : ℝ :=
  Mbar ^ s * fTilde (t / L) (fun i => (L⁻¹ • (z i).1, (z i).2))

/-- Planarly averaged physical one-particle density $F_1(t, x_1, v) = L^{-2} \int_{[-L/2,L/2]^2} f_1^{\mathrm{phys}}$ (§5.3). -/
noncomputable def planarAvgF1 (L : ℝ) (f1Phys : ℝ → Vel → Vel → ℝ) (t x1 : ℝ) (v : Vel) : ℝ :=
  L ^ (-(2 : ℤ)) *
    ∫ x2 in Set.Icc (-(L / 2)) (L / 2),
      (∫ x3 in Set.Icc (-(L / 2)) (L / 2),
        f1Phys t (WithLp.toLp 2 ![x1, x2, x3]) v)

/-- Data container for the microscopic particle system on $\mathbb{T}^3$ (rescaled from $\mathbb{T}^3_L$),
storing the probability measure `P`, scaling parameters, particle counts, trajectories `(posTilde, velTilde)`,
and rescaled correlation functions `corrFn`. The hard-sphere dynamics itself is not defined in Lean;
see `HardSphereEuler.DHM2025Input`. -/
structure HardSphereData (Ω : Type*) [MeasurableSpace Ω] where
  P : Measure Ω
  L : ℝ
  εHS : ℝ
  α : ℝ
  Mbar : ℝ
  Npart : Ω → ℕ
  posTilde : ℝ → Ω → ℕ → Vel
  velTilde : ℝ → Ω → ℕ → Vel
  corrFn : (s : ℕ) → ℝ → (Fin s → Vel × Vel) → ℝ

/-- Activity parameter $\bar N = \alpha \varepsilon_{\mathrm{HS}}^{-2}$. -/
noncomputable def HardSphereData.Nbar {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) : ℝ :=
  D.α * D.εHS⁻¹ ^ 2

/-- Microscopic hard-sphere kinetic Hamiltonian $H_N(\tilde t) = \sum_{j=1}^N |v_j(\tilde t)|^2$. -/
noncomputable def HardSphereData.hamiltonian {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (tTilde : ℝ) (samp : Ω) : ℝ :=
  ∑ j ∈ Finset.range (D.Npart samp), ‖D.velTilde tTilde samp j‖ ^ 2

/-- Augmented microscopic invariant $\widetilde H_N(\tilde t) = N + H_N(\tilde t) = \sum_{j=1}^N (1 + |v_j(\tilde t)|^2)$. -/
noncomputable def HardSphereData.augHamiltonian {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (tTilde : ℝ) (samp : Ω) : ℝ :=
  ∑ j ∈ Finset.range (D.Npart samp), (1 + ‖D.velTilde tTilde samp j‖ ^ 2)

/-- Untruncated empirical fluid fields $U_{\mathrm{em}}(t)[\psi] = (\rho_{\mathrm{em}}, m_{\mathrm{em}}, E_{\mathrm{em}})$. -/
noncomputable def HardSphereData.empFields {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (ψ : Vel → ℝ) (samp : Ω) : EulerState :=
  let c := D.Mbar / D.Nbar
  ⟨c * ∑ j ∈ Finset.range (D.Npart samp), ψ (D.L • D.posTilde (t / D.L) samp j),
   c * ∑ j ∈ Finset.range (D.Npart samp),
         ψ (D.L • D.posTilde (t / D.L) samp j) * (D.velTilde (t / D.L) samp j) 0,
   c * ∑ j ∈ Finset.range (D.Npart samp),
         ψ (D.L • D.posTilde (t / D.L) samp j) * ((1 / 2 : ℝ) * ‖D.velTilde (t / D.L) samp j‖ ^ 2)⟩

/-- Scaling rate $\omega_T(\varepsilon) := \min\{T, T^{3/4} \varepsilon^{1/4}\}$ (Thm 1.1). -/
noncomputable def omegaRate (T ε : ℝ) : ℝ :=
  min T (T ^ ((3 : ℝ) / 4) * ε ^ ((1 : ℝ) / 4))

/-- Simultaneous Boltzmann–Grad / hydrodynamic window on $\mathbb{T}^3_L$. -/
def LargeBoxWindow (c_dhm L ε ℓ_eff εHS : ℝ) : Prop :=
  0 < εHS ∧ εHS < 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < ℓ_eff ∧
  L ^ 2 / (ε * ℓ_eff) ≤ c_dhm * Real.sqrt (Real.log |Real.log εHS|)

/-- Simultaneous Boltzmann–Grad / hydrodynamic window on fixed unit torus $\mathbb{T}^3$. -/
def UnitTorusWindow (c_dhm T ε ℓ_eff εHS : ℝ) : Prop :=
  0 < εHS ∧ εHS < 1 / 2 ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < ℓ_eff ∧
  max 1 T / (ε * ℓ_eff) ≤ c_dhm * Real.sqrt (Real.log |Real.log εHS|)

end HardSphereEuler
