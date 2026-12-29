-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs

/-!
# Named External Preprint Input Structures (`DHM2025` & `CK2026`)

Zero custom axioms are introduced anywhere in this project. The two external preprints bridged by
the paper enter as explicit Lean structures (`CK2026WholeLine`, `CK2026EntropyTheory`,
`DHM2025Input`) that bundle the constants and solution maps of the preprints (data) with their
cited estimates (propositions); accordingly, all constants in the conditional theorems may depend
on the supplied structure.

1. **Chen–Kim (`arXiv:2612.37304v1`)** (`CK2026WholeLine`, `CK2026EntropyTheory`):
   - Theorem 2.1: global whole-line nonnegative mild solutions `boltzNonEq` in
     $L^\infty_{t,x} H_{3\varrho/2}$ (preserving separate transverse evenness) and an initial-layer
     map `initLayer` constrained by joint measurability (`Measurable (Function.uncurry (initLayer F0 s))`),
     two-position spatial locality (`thm2_1_layer_local`, reflecting the fiberwise ODE
     $\partial_s f = Q(f, f)$, $f(0) = F_0(x, \cdot)$ of Chen–Kim eq. (2.10) & p. 92 Lemma 12.1 / eq. (12.2)
     via a common fiberwise solution map with a fixed velocity representative, extended consistently on
     inadmissible fibers by the local datum rather than profile-dependent zeroing), zero conserved moments,
     $H_{3\varrho/2}$ integrability, exponential decay, and the hydrodynamic estimate, strictly for
     finite-variation data (`HasSmallKineticData`).
   - Theorem 2.2 & Supplementary Theorems 2.5–2.6: a macroscopic map `eulerSemigroup` constrained
     only by initial trace, variation control, local a.e. uniqueness (finite propagation speed
     $\Lambda_\delta$), spatial translation covariance (Theorem 2.2(i), with local uniqueness in
     Theorem 2.2(ii)), and
     quantitative $L^1_x H$ hydrodynamic convergence (the Euler PDE and entropy inequality
     themselves are not formalized here), strictly for finite-variation data (`HasSmallBV`).
   - Theorem 10.3 & eqs. (3.48)–(3.49): global pointwise Gaussian bound (in CK2026's unshifted
     weight $e^{\beta_1 |v|^2} \mu(v)^{-1/2}$) for prepared Maxwellian data `boltzPrepared`
     ($\ell \ge \ell_0 \varepsilon$), with $\beta_1$-dependent smallness threshold
     `δCK_prepared β1` and constant `Cβ1_prepared β1` independent of $(U_0, \varepsilon, \ell, T)$,
     together with the $L^1_x H$ hydrodynamic convergence and explicit integrability (CK2026 eq. (2.31)).
   - Lemma 13.2: weak relative-entropy balance and local space-time integrability of collision
     dissipation on $[0, T] \times \mathbb{R}$ against compactly supported $C_c^1([0, T] \times \mathbb{R})$
     tests for jointly measurable nonnegative mild solutions in
     $L^\infty([0, T] \times \mathbb{R}; H) \cap C([0, T]; L^2_{\mathrm{loc}}(\mathbb{R}; H))$.
   - Theorems 2.3, 17.4, 18.2, 21.1 & Corollary 19.7: weak convergence of $\varepsilon^{-1} D_H$
     to $H_0 \delta_0 + \mathcal{P}$, distributional identity, and whole-line Lagrangian mass-path
     jump law.

2. **Deng–Hani–Ma (`arXiv:2503.01800v1`)** (`DHM2025Input`):
   - The hard-sphere flow is not defined in Lean: `DHM2025Input D n0 tFin` assumes, for the given
     data container `D`, the grand-canonical initial correlation law (`gc_Z_pos`, `gc_Z_ne_top`,
     `gc_init_series`), the $s = 1, 2$ Tonelli expectation identities (`emp_expect_1`,
     `emp_expect_2`), almost-sure conservation of particle number and kinetic energy
     (`prop1_2_conservation`), and the conclusion of DHM2025 Theorem 1 (`thm1_boltzmann_grad`) for
     jointly measurable nonnegative $1$-periodic a.e. mild solutions $n$ on $\mathbb{T}^3$ with
     spatially differentiable $n_0$ and $\beta_{\mathrm{DHM}}$-dependent window constant
     `cDHM βDHM`. It is intended to be instantiated only for the true hard-sphere system.

See `WHAT_TO_READ.md` and `CLAIM_MAP.tsv` for the exact theorem-by-theorem correspondence and scope.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff Classical

namespace HardSphereEuler

/-! ### 0. Strict Finite-Variation & Periodicity Predicates (Preventing `ENNReal.toReal ⊤ = 0`) -/

/-- Strict finite small-BV data bound on $\mathbb{R}$: excludes infinite-TV and unbounded data. -/
def HasSmallBV (Ubar : EulerState) (U0 : ℝ → EulerState) (δ : ℝ) : Prop :=
  eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume ≠ ⊤ ∧
  eulerTV U0 Set.univ ≠ ⊤ ∧
  smallBVNorm Ubar U0 ≤ δ

/-- Strict finite small-BV periodic data bound on $[0, L]$. -/
def HasSmallPeriodicBV (Ubar : EulerState) (U0 : ℝ → EulerState) (L δ : ℝ) : Prop :=
  eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume ≠ ⊤ ∧
  eulerTV U0 (Set.Icc 0 L) ≠ ⊤ ∧
  (eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume).toReal +
    (eulerTV U0 (Set.Icc 0 L)).toReal ≤ δ

/-- Strict finite kinetic $L^\infty_x H_\beta + \mathrm{TV}_x(H_\beta)$ data bound on $\mathbb{R}$,
explicitly requiring $H_\beta$-integrability of $F_0(x) - \mu$ and pairwise differences
$F_0(x) - F_0(y)$ so Bochner integration cannot collapse infinite norms to $0$. -/
def HasSmallKineticData (μ : Vel → ℝ) (β : ℝ) (F0 : ℝ → Vel → ℝ) (δ : ℝ) : Prop :=
  (∀ x : ℝ, Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (F0 x v - μ v) ^ 2 / μ v)) ∧
  (∀ x y : ℝ, Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (F0 x v - F0 y v) ^ 2 / μ v)) ∧
  eLpNorm (fun x : ℝ => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume ≠ ⊤ ∧
  kineticTV μ β F0 Set.univ ≠ ⊤ ∧
  normLinfXHbeta μ β (fun x v => F0 x v - μ v) + (kineticTV μ β F0 Set.univ).toReal ≤ δ

/-- Strict finite periodic kinetic $L^\infty_x H_\beta + \mathrm{TV}_{[0, L]}(H_\beta)$ data bound,
explicitly requiring $H_\beta$-integrability of $F_0(x) - \mu$ and pairwise differences. -/
def HasSmallPeriodicKineticData (μ : Vel → ℝ) (β : ℝ) (F0 : ℝ → Vel → ℝ) (L δ : ℝ) : Prop :=
  (∀ x : ℝ, Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (F0 x v - μ v) ^ 2 / μ v)) ∧
  (∀ x y : ℝ, Integrable (fun v : Vel => Real.exp (2 * β * ‖v‖ ^ 2) * (F0 x v - F0 y v) ^ 2 / μ v)) ∧
  eLpNorm (fun x : ℝ => normHbeta μ β (fun v => F0 x v - μ v)) ⊤ volume ≠ ⊤ ∧
  kineticTV μ β F0 (Set.Icc 0 L) ≠ ⊤ ∧
  normLinfXHbeta μ β (fun x v => F0 x v - μ v) + (kineticTV μ β F0 (Set.Icc 0 L)).toReal ≤ δ

/-- Spatial $\mathbb{Z}^3$-periodicity on the unit torus $\mathbb{T}^3$. -/
def IsPeriodic3D (n : Vel → Vel → ℝ) : Prop :=
  ∀ (x v : Vel) (k : Fin 3 → ℤ),
    n (x + WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))) v = n x v

/-- Explicit grand-canonical hard-core configuration integral series from DHM2025 Definition 1.3
(eqs. 1.9–1.10, 1.13): at $s = 0$ this is the partition function $Z$, and for general $s$ and
$z \in (\mathbb{T}^3 \times \mathbb{R}^3)^s$ this is the conditional hard-core series with the
$s$ particles fixed at $z$. -/
noncomputable def gcConfigWeight (n0 : Vel → Vel → ℝ) (εHS Nbar : ℝ)
    (s : ℕ) (z : Fin s → Vel × Vel) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal (Nbar ^ n / (Nat.factorial n : ℝ)) *
    ∫⁻ w : Fin n → Vel × Vel,
      (if (∀ j : Fin n, (w j).1 ∈ unitCube3) ∧ Fin.append z w ∈ hardSphereDomain (s + n) εHS
       then ∏ j : Fin n, ENNReal.ofReal (n0 (w j).1 (w j).2)
       else 0)

/-! ### 1. Chen–Kim (`arXiv:2612.37304v1`) Whole-Line Kinetic-to-Euler Theory -/

/-- External input from Chen–Kim (`arXiv:2612.37304v1`, Theorems 2.1, 2.2, 10.3, and
Supplementary Theorems 2.5–2.6) for a fixed background state $\bar U$, mollifier $\phi$,
parameter $\ell_0 \in (0, 1]$, and velocity exponent $\varrho > 0$ with $4\varrho < (4\bar\theta)^{-1}$. -/
structure CK2026WholeLine (Ubar : EulerState) (φ : ℝ → ℝ) (ℓ0 ϱ : ℝ) where
  /-- Small-data threshold $\delta_{\mathrm{CK}} > 0$ of CK2026 Thms 2.1–2.2. -/
  δCK : ℝ
  hδCK : 0 < δCK
  /-- $\beta_1$-dependent small-data threshold $\delta_{\mathrm{CK},\mathrm{prep}}(\beta_1) \in (0, \delta_{\mathrm{CK}}]$
      and pointwise Gaussian constant $C_{\beta_1} > 0$ of CK2026 Thm 10.3 (independent of $U_0, \varepsilon, \ell, T$). -/
  δCK_prepared : ℝ → ℝ
  Cβ1_prepared : ℝ → ℝ
  hδCK_prepared : ∀ {β1 : ℝ}, 0 < β1 → β1 < 1 / (4 * Ubar.temp) →
    0 < δCK_prepared β1 ∧ δCK_prepared β1 ≤ δCK
  hCβ1_prepared : ∀ {β1 : ℝ}, 0 < β1 → β1 < 1 / (4 * Ubar.temp) →
    0 < Cβ1_prepared β1
  /-- Constants $C_0, C_{\mathrm{CK}} \ge 1$ and initial-layer decay rate $c_{\mathrm{lay}} > 0$. -/
  C0 : ℝ
  CCK : ℝ
  clay : ℝ
  hC0 : 1 ≤ C0
  hCCK : 1 ≤ CCK
  hclay : 0 < clay
  /-- Euler semigroup $K_t U_0$ on $\mathbb{R}$ (CK2026 Thm 2.2). -/
  eulerSemigroup : (ℝ → EulerState) → ℝ → ℝ → EulerState
  /-- Whole-line global non-equilibrium mild Boltzmann solution $G^\varepsilon[F_0]$ (CK2026 Thm 2.1). -/
  boltzNonEq : ℝ → (ℝ → Vel → ℝ) → ℝ → ℝ → Vel → ℝ
  /-- Initial-layer map $K_0(s, x, v)$ (CK2026 Thm 2.1, eq. 2.10 & p. 92 Lemma 12.1 / eq. 12.2);
      constrained in Lean by joint measurability, two-position spatial locality (`thm2_1_layer_local`),
      zero conserved moments, $H_{3\varrho/2}$ integrability, exponential decay, and the hydrodynamic
      estimate. -/
  initLayer : (ℝ → Vel → ℝ) → ℝ → ℝ → Vel → ℝ
  /-- Whole-line prepared Maxwellian mild solution $F_\ell^\varepsilon[U_0]$ (CK2026 Supp Thm 2.5, Thm 10.3). -/
  boltzPrepared : ℝ → ℝ → (ℝ → EulerState) → ℝ → ℝ → Vel → ℝ
  /-- CK2026 Thm 2.1(i): Global existence, joint measurability, nonnegativity, separate transverse
      evenness, mild equation, and genuine $L^\infty_{t,x} H_{3\varrho/2}$ integrability and bound. -/
  thm2_1_mild : ∀ {F0 : ℝ → Vel → ℝ} {ε δ : ℝ},
    0 < ε → ε ≤ 1 → 0 ≤ δ → δ ≤ δCK →
    Measurable (Function.uncurry F0) →
    (∀ x, IsTransverselyEven (F0 x)) →
    (∀ x v, 0 ≤ F0 x v) →
    HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2) F0 δ →
    Measurable (fun p : ℝ × ℝ × Vel => boltzNonEq ε F0 p.1 p.2.1 p.2.2) ∧
    (∀ T > 0, IsMildSolOn ε 0 T (boltzNonEq ε F0)) ∧
    (∀ x v, boltzNonEq ε F0 0 x v = F0 x v) ∧
    (∀ t ≥ 0, ∀ x, IsTransverselyEven (boltzNonEq ε F0 t x)) ∧
    (∀ t ≥ 0,
      (∀ᵐ x : ℝ, Integrable (fun v : Vel =>
        Real.exp (3 * ϱ * ‖v‖ ^ 2) *
          (boltzNonEq ε F0 t x v - localMaxwellian Ubar v) ^ 2 / localMaxwellian Ubar v)) ∧
      eLpNorm (fun x : ℝ => normHbeta (localMaxwellian Ubar) (3 * ϱ / 2)
        (fun v => boltzNonEq ε F0 t x v - localMaxwellian Ubar v)) ⊤ volume ≠ ⊤ ∧
      normLinfXHbeta (localMaxwellian Ubar) (3 * ϱ / 2)
        (fun x v => boltzNonEq ε F0 t x v - localMaxwellian Ubar v) ≤ C0 * δ)
  /-- CK2026 Thm 2.1(i) (eq. 2.13): Homogeneous initial-layer joint measurability, exponential decay,
      $H_{3\varrho/2}$ integrability, and zero conserved moments. -/
  thm2_1_layer : ∀ {F0 : ℝ → Vel → ℝ} {δ : ℝ},
    0 ≤ δ → δ ≤ δCK →
    Measurable (Function.uncurry F0) →
    (∀ x, IsTransverselyEven (F0 x)) →
    (∀ x v, 0 ≤ F0 x v) →
    HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2) F0 δ →
    ∀ s ≥ 0,
      Measurable (Function.uncurry (initLayer F0 s)) ∧
      (∀ x,
        Measurable (initLayer F0 s x) ∧
        moments (initLayer F0 s x) = 0 ∧
        Integrable (fun v : Vel =>
          Real.exp (3 * ϱ * ‖v‖ ^ 2) * (initLayer F0 s x v) ^ 2 / localMaxwellian Ubar v) ∧
        normHbeta (localMaxwellian Ubar) (3 * ϱ / 2) (initLayer F0 s x) ≤
          C0 * Real.exp (-(clay * s)) *
            normHbeta (localMaxwellian Ubar) (3 * ϱ / 2)
              (fun v => F0 x v - localMaxwellian (moments (F0 x)) v))
  /-- CK2026 Thm 2.1 (eq. 2.10 & p. 92 Lemma 12.1 / eq. 12.2): Two-position spatial locality of the
      autonomous fiberwise homogeneous initial-layer ODE $\partial_s f = Q(f, f)$, $f(0) = F_0(x, \cdot)$:
      `initLayer F s x` depends only on the local velocity profile `F x` (via a common fiberwise
      solution map with a fixed velocity representative, extended consistently on inadmissible fibers). -/
  thm2_1_layer_local : ∀ {F1 F2 : ℝ → Vel → ℝ} {s x1 x2 : ℝ},
    0 ≤ s → F1 x1 = F2 x2 → initLayer F1 s x1 = initLayer F2 s x2
  /-- CK2026 Thm 2.2(0): Initial trace of the small-BV Euler semigroup. -/
  thm2_2_init : ∀ {U0 : ℝ → EulerState},
    HasSmallBV Ubar U0 δCK → ∀ᵐ x : ℝ, eulerSemigroup U0 0 x = U0 x
  /-- CK2026 Thm 2.2(i): Variation control of the small-BV Euler semigroup. -/
  thm2_2_tv : ∀ {U0 : ℝ → EulerState},
    HasSmallBV Ubar U0 δCK →
    ∀ t ≥ 0, HasSmallBV Ubar (eulerSemigroup U0 t) (CCK * smallBVNorm Ubar U0)
  /-- CK2026 Thm 2.2(ii): Finite propagation speed $\Lambda_\delta = |\bar u| + \bar c + C_{\mathrm{CK}}\delta$
      and local a.e. uniqueness of small-BV Euler entropy solutions. -/
  thm2_2_local_unique : ∀ {U0 V0 : ℝ → EulerState} {a b t : ℝ},
    HasSmallBV Ubar U0 δCK → HasSmallBV Ubar V0 δCK → 0 ≤ t →
    (∀ᵐ x, x ∈ Set.Icc a b → U0 x = V0 x) →
    let Λδ := |Ubar.bulkVel| + Ubar.soundSpeed + CCK * δCK
    ∀ᵐ x, x ∈ Set.Icc (a + Λδ * t) (b - Λδ * t) →
      eulerSemigroup U0 t x = eulerSemigroup V0 t x
  /-- CK2026 Thm 2.2(i) (p. 10; with local uniqueness in Thm 2.2(ii)): Spatial translation covariance of the autonomous small-BV Euler semigroup. -/
  thm2_2_shift : ∀ {U0 : ℝ → EulerState} (h : ℝ),
    HasSmallBV Ubar U0 δCK → ∀ t ≥ 0, ∀ᵐ x : ℝ,
      eulerSemigroup (fun y => U0 (y + h)) t x = eulerSemigroup U0 t (x + h)
  /-- CK2026 Thm 2.2(i) (p. 10): Semigroup composition property $K_t (K_s U_0) = K_{s + t} U_0$. -/
  thm2_2_semigroup : ∀ {U0 : ℝ → EulerState} {s t : ℝ},
    HasSmallBV Ubar U0 δCK → 0 ≤ s → 0 ≤ t →
    HasSmallBV Ubar (eulerSemigroup U0 s) δCK →
    ∀ᵐ x : ℝ, eulerSemigroup (eulerSemigroup U0 s) t x = eulerSemigroup U0 (s + t) x
  /-- CK2026 Thm 2.2(i) (p. 10): $L^1(\mathbb{R})$ Lipschitz time continuity $\|K_t U_0 - K_s U_0\|_1 \le C_{\mathrm{CK}} |t - s| \mathrm{TV}_x(U_0)$. -/
  thm2_2_time_lip : ∀ {U0 : ℝ → EulerState} {s t : ℝ},
    HasSmallBV Ubar U0 δCK → 0 ≤ s → 0 ≤ t →
    Integrable (fun x : ℝ => (eulerSemigroup U0 t x - eulerSemigroup U0 s x).norm) ∧
    (∫ x : ℝ, (eulerSemigroup U0 t x - eulerSemigroup U0 s x).norm) ≤
      CCK * |t - s| * (eulerTV U0 Set.univ).toReal
  /-- CK2026 Thm 2.2 eq. (2.19) & Supp Thm 2.6 eq. (2.44) (with the post-(2.44) raw-layer bound
      $\|K_\ell - K_0\|_{L^1_x H} \le C \ell e^{-c t / \varepsilon} \mathrm{TV}_x(F_0)$):
      Quantitative $L^1_x H$ hydrodynamic limit for non-equilibrium data against the raw initial layer `initLayer F0 (t / ε)`. -/
  thm2_2_hydro_noneq : ∀ {F0 : ℝ → Vel → ℝ} {ε ℓ δ T : ℝ},
    0 < ε → ε ≤ 1 → 0 ≤ ℓ → ℓ ≤ 1 → 0 ≤ δ → δ ≤ δCK → 0 < T →
    Measurable (Function.uncurry F0) →
    (∀ x, IsTransverselyEven (F0 x)) →
    (∀ x v, 0 ≤ F0 x v) →
    HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2) F0 δ →
    let U0 := fun x => moments (F0 x)
    let F0ℓ := if ℓ = 0 then F0 else kineticConv1D φ ℓ F0
    ∀ t ∈ Set.Icc 0 T,
      (∀ᵐ x : ℝ, Integrable (fun v : Vel =>
        (boltzNonEq ε F0ℓ t x v - initLayer F0 (t / ε) x v -
          localMaxwellian (eulerSemigroup U0 t x) v) ^ 2 / localMaxwellian Ubar v)) ∧
      Integrable (fun x : ℝ => normH (localMaxwellian Ubar)
        (fun v => boltzNonEq ε F0ℓ t x v - initLayer F0 (t / ε) x v -
          localMaxwellian (eulerSemigroup U0 t x) v)) ∧
      normL1XH Set.univ (localMaxwellian Ubar)
        (fun x v => boltzNonEq ε F0ℓ t x v - initLayer F0 (t / ε) x v -
          localMaxwellian (eulerSemigroup U0 t x) v) ≤
        C0 * (omegaRate T ε + ℓ) * δ
  /-- CK2026 Thm 10.3 & Supp Thm 2.5: Global pointwise Gaussian bound (in CK2026's unshifted weight
      $e^{\beta_1 |v|^2} \mu(v)^{-1/2}$, with $\beta_1$-dependent threshold $\delta_{\mathrm{CK},\mathrm{prep}}(\beta_1)$
      and constant $C_{\beta_1}$) and $L^1_x H$ hydrodynamic convergence for prepared Maxwellian data
      $M_{\phi_\ell * U_0}$ ($\ell \ge \ell_0 \varepsilon$). -/
  thm10_3_prepared : ∀ {β1 : ℝ}, 0 < β1 → β1 < 1 / (4 * Ubar.temp) →
    ∀ {U0 : ℝ → EulerState} {ε ℓ T : ℝ},
      0 < ε → ε ≤ 1 → ℓ0 * ε ≤ ℓ → ℓ ≤ 1 →
      HasSmallBV Ubar U0 (δCK_prepared β1) → 0 < T →
      Measurable (fun p : ℝ × ℝ × Vel => boltzPrepared ε ℓ U0 p.1 p.2.1 p.2.2) ∧
      IsMildSolOn ε 0 T (boltzPrepared ε ℓ U0) ∧
      (∀ x v, boltzPrepared ε ℓ U0 0 x v = localMaxwellian (eulerConv1D φ ℓ U0 x) v) ∧
      (∀ t ≥ 0, ∀ x, IsTransverselyEven (boltzPrepared ε ℓ U0 t x)) ∧
      (∀ t ≥ 0, ∀ᵐ p : ℝ × Vel,
        Real.exp (β1 * ‖p.2‖ ^ 2) / Real.sqrt (localMaxwellian Ubar p.2) *
          |boltzPrepared ε ℓ U0 t p.1 p.2 - localMaxwellian Ubar p.2| ≤
          Cβ1_prepared β1 * smallBVNorm Ubar U0) ∧
      (∀ t ∈ Set.Icc 0 T,
        (∀ᵐ x : ℝ, Integrable (fun v : Vel =>
          (boltzPrepared ε ℓ U0 t x v -
            localMaxwellian (eulerSemigroup U0 t x) v) ^ 2 / localMaxwellian Ubar v)) ∧
        Integrable (fun x : ℝ => normH (localMaxwellian Ubar)
          (fun v => boltzPrepared ε ℓ U0 t x v -
            localMaxwellian (eulerSemigroup U0 t x) v)) ∧
        normL1XH Set.univ (localMaxwellian Ubar)
          (fun x v => boltzPrepared ε ℓ U0 t x v -
            localMaxwellian (eulerSemigroup U0 t x) v) ≤
          C0 * (omegaRate T ε + ℓ) * (eulerTV U0 Set.univ).toReal)

/-- Truncation of an Euler state field to $\bar U$ outside the half-open interval $[a, b)$. -/
noncomputable def truncInterval (a b : ℝ) (Ubar : EulerState) (U0 : ℝ → EulerState) (x : ℝ) :
    EulerState :=
  if a ≤ x ∧ x < b then U0 x else Ubar

/-- Periodic local small-BV Euler semigroup solution class on $[0, T] \times \mathbb{T}^1$
(v2 Theorem 4.4(ii)): $1$-periodic in $x$, uniform periodic small-BV bound $\le \delta_0 / 4$,
$L^1(\mathbb{T}^1)$-continuous in time, matching initial trace $U_0$ a.e., and agreeing on every
length-$1$ dependence cone $[a + \Lambda_\delta (t - t_k),\, b - \Lambda_\delta (t - t_k)]$ with
$K_{t - t_k}$ applied to its truncated trace on $[a, b)$ (CK2026 Theorem 2.2(ii)). -/
def IsPeriodicLocalEulerSol {Ubar : EulerState} {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ}
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) (T δ0 : ℝ) (U0 : ℝ → EulerState)
    (Uper : ℝ → ℝ → EulerState) : Prop :=
  (∀ t ∈ Set.Icc 0 T, IsPeriodic1D 1 (Uper t)) ∧
  (∀ t ∈ Set.Icc 0 T, HasSmallPeriodicBV Ubar (Uper t) 1 (δ0 / 4)) ∧
  (∀ t0 ∈ Set.Icc 0 T,
    Tendsto (fun t => ∫ x in Set.Icc (0 : ℝ) 1, (Uper t x - Uper t0 x).norm)
      (𝓝[Set.Icc 0 T] t0) (𝓝 0)) ∧
  (∀ᵐ x : ℝ, Uper 0 x = U0 x) ∧
  (∀ tk ∈ Set.Icc 0 T, ∀ t ∈ Set.Icc tk T, ∀ a : ℝ,
    let b := a + 1
    let Λδ := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
    ∀ᵐ x : ℝ, x ∈ Set.Icc (a + Λδ * (t - tk)) (b - Λδ * (t - tk)) →
      Uper t x = ck.eulerSemigroup (truncInterval a b Ubar (Uper tk)) (t - tk) x)

/-- External input structure from Chen–Kim (`arXiv:2612.37304v1`, Lemma 13.2, Theorem 2.3,
Theorems 17.4, 18.2, 21.1, Corollary 19.7) for whole-line Boltzmann entropy identities, Euler
shock entropy production $\mathcal{P}$, and Lagrangian mass paths. -/
structure CK2026EntropyTheory (Ubar : EulerState) (φ : ℝ → ℝ) (ℓ0 ϱ : ℝ)
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ) where
  /-- Euler shock entropy production measure $\mathcal{P}[U_0]$ on $\mathbb{R} \times \mathbb{R}$
      (supported on $(0, \infty) \times \mathbb{R}$, extended to $t = 0$ by zero). -/
  eulerProdMeasure : (ℝ → EulerState) → Measure (ℝ × ℝ)
  /-- CK2026 Lemma 13.2: Weak relative-entropy balance on $[0, T] \times \mathbb{R}$ for any
      jointly measurable nonnegative mild solution in
      $L^\infty([0, T] \times \mathbb{R}; H) \cap C([0, T]; L^2_{\mathrm{loc}}(\mathbb{R}; H))$
      against compactly supported $\varphi \in C_c^1([0, T] \times \mathbb{R})$. -/
  lem13_2_weak_rel_entropy : ∀ {F : ℝ → ℝ → Vel → ℝ} {ε T : ℝ} {ψ : ℝ → ℝ → ℝ},
    0 < ε → ε ≤ 1 → 0 < T →
    Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
    IsMildSolOn ε 0 T F →
    (∃ M > 0, ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ,
      Integrable (fun v : Vel => (F t x v) ^ 2 / localMaxwellian Ubar v) ∧
      normH (localMaxwellian Ubar) (F t x) ≤ M) →
    (∀ K > 0, ∀ t0 ∈ Set.Icc 0 T,
      Tendsto (fun t => ∫ x in Set.Icc (-K) K,
        normHsq (localMaxwellian Ubar) (fun v => F t x v - F t0 x v))
        (𝓝[Set.Icc 0 T] t0) (𝓝 0)) →
    ContDiff ℝ 1 (Function.uncurry ψ) →
    (∃ K > 0, ∀ t x, K < |x| → ψ t x = 0) →
    (∀ K > 0, Integrable (fun p : ℝ × ℝ => (exactCollisionDissipation (F p.1 p.2)).toReal)
      ((volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc (-K) K)))) ∧
    (∫ x : ℝ, ψ T x * relEntDensity (localMaxwellian Ubar) (F T x)) -
    (∫ x : ℝ, ψ 0 x * relEntDensity (localMaxwellian Ubar) (F 0 x)) -
    (∫ t in Set.Icc 0 T, ∫ x : ℝ,
      (deriv (fun s => ψ s x) t * relEntDensity (localMaxwellian Ubar) (F t x) +
       deriv (fun y => ψ t y) x * relEntFlux (localMaxwellian Ubar) (F t x))) +
    (∫ t in Set.Icc 0 T, ∫ x : ℝ,
      ψ t x * (ε⁻¹ * (exactCollisionDissipation (F t x)).toReal)) = 0
  /-- CK2026 Thm 2.3(i), Thm 17.4, Cor 19.7: Whole-line weak convergence of $\varepsilon^{-1} D_H$
      to $H_0(x)\,dx\,\delta_0(dt) + \mathcal{P}[U_0]$ against compactly supported $C^1$ tests. -/
  thm2_3_weak_conv : ∀ {F0 : ℝ → Vel → ℝ} {T R : ℝ} {ψ : ℝ → ℝ → ℝ},
    0 < T → 0 < R →
    Measurable (Function.uncurry F0) →
    (∀ x, IsTransverselyEven (F0 x)) →
    (∀ x v, 0 ≤ F0 x v) →
    (∀ x, R < |x| → ∀ v, F0 x v = localMaxwellian Ubar v) →
    HasSmallKineticData (localMaxwellian Ubar) (3 * ϱ / 2) F0 ck.δCK →
    ContDiff ℝ 1 (Function.uncurry ψ) →
    (∃ K > 0, ∀ t x, K < |x| → ψ t x = 0) →
    let U0 := fun x => moments (F0 x)
    Tendsto
      (fun p : ℝ × ℝ =>
        ∫ t in Set.Icc 0 T, ∫ x : ℝ,
          ψ t x * (p.1⁻¹ * (exactCollisionDissipation
            (ck.boltzNonEq p.1 (if p.2 = 0 then F0 else kineticConv1D φ p.2 F0) t x)).toReal))
      ((𝓝[>] (0 : ℝ)) ×ˢ (𝓝[≥] (0 : ℝ)))
      (𝓝 ((∫ x : ℝ, ψ 0 x * initialRelEntropy F0 U0 x) +
          ∫ p in (Set.Icc 0 T ×ˢ Set.univ), ψ p.1 p.2 ∂(eulerProdMeasure U0)))
  /-- CK2026 Thm 2.3(ii) & Thm 18.2: Distributional identity $\mathcal{P} = -\partial_t \eta(U) - \partial_x q(U)$. -/
  thm18_2_dist_identity : ∀ {U0 : ℝ → EulerState} {T : ℝ} {ψ : ℝ → ℝ → ℝ},
    HasSmallBV Ubar U0 ck.δCK → 0 < T →
    ContDiff ℝ 1 (Function.uncurry ψ) →
    (∃ K > 0, ∀ t x, K < |x| → ψ t x = 0) →
    let U := ck.eulerSemigroup U0
    (∫ x : ℝ, ψ 0 x * eulerEntropy (U 0 x)) -
    (∫ x : ℝ, ψ T x * eulerEntropy (U T x)) +
    (∫ t in Set.Icc 0 T, ∫ x : ℝ,
      (deriv (fun s => ψ s x) t * eulerEntropy (U t x) +
       deriv (fun y => ψ t y) x * eulerEntropyFlux (U t x))) =
    ∫ p in (Set.Icc 0 T ×ˢ Set.univ), ψ p.1 p.2 ∂(eulerProdMeasure U0)
  /-- CK2026 Thm 2.3(iv) & Thm 21.1 eqs. (21.1), (21.4): Whole-line Lagrangian mass-coordinate formula. -/
  thm21_1_lagrangian : ∀ {U0 : ℝ → EulerState} {T : ℝ}
    (Y : ℝ → ℝ → ℝ) (X : ℝ → ℝ → ℝ),
    HasSmallBV Ubar U0 ck.δCK → 0 < T →
    Y 0 0 = 0 →
    (∀ t ∈ Set.Icc 0 T, ∀ x1 x2 : ℝ,
      Y t x2 - Y t x1 = ∫ z in x1..x2, (ck.eulerSemigroup U0 t z).ρ) →
    (∀ t1 ∈ Set.Icc 0 T, ∀ t2 ∈ Set.Icc 0 T, ∀ x : ℝ,
      Y t2 x - Y t1 x = -(∫ s in t1..t2, (ck.eulerSemigroup U0 s x).m)) →
    (∀ t ∈ Set.Icc 0 T, ∀ x, X t (Y t x) = x) →
    ∀ a b : ℝ, a ≤ b →
      (eulerProdMeasure U0
        {p : ℝ × ℝ | p.1 ∈ Set.Icc 0 T ∧ Y p.1 p.2 ∈ Set.Icc a b}).toReal =
      ∫ y in Set.Icc a b,
        (specificEntropy (ck.eulerSemigroup U0 T (X T y)) -
         specificEntropy (ck.eulerSemigroup U0 0 (X 0 y)))

/-! ### 2. Deng–Hani–Ma (`arXiv:2503.01800v1`) Long-Time Hard-Sphere Boltzmann–Grad Theory -/

/-- External input structure from Deng–Hani–Ma (`arXiv:2503.01800v1`, Definition 1.3 eqs. 1.8–1.13,
Proposition 1.2, and Theorem 1 eq. 1.18) on the unit three-torus $\mathbb{T}^3$.
The hard-sphere flow is not defined in Lean: `DHM2025Input D n0 tFin` assumes, for the given `D`,
the grand-canonical initial law, the $s = 1, 2$ expectation identities, almost-sure conservation
of particle number and kinetic energy, and the conclusion of DHM2025 Theorem 1, and is intended
to be instantiated only for the true hard-sphere system. -/
structure DHM2025Input {Ω : Type*} [MeasurableSpace Ω] (D : HardSphereData Ω)
    (n0 : Vel → Vel → ℝ) (tFin : ℝ) where
  /-- Probability measure condition on the grand-canonical hard-sphere ensemble. -/
  isProb : IsProbabilityMeasure D.P
  /-- Dimension-dependent universal exponent $\theta \in (0, 1]$ of DHM2025 Thm 1 ($d = 3$). -/
  θ : ℝ
  hθ_pos : 0 < θ
  hθ_le : θ ≤ 1
  /-- Scaling-window constant $c_{\mathrm{DHM}}(\beta_{\mathrm{DHM}}) > 0$ of DHM2025 eq. (1.16). -/
  cDHM : ℝ → ℝ
  hcDHM : ∀ βDHM > 0, 0 < cDHM βDHM
  /-- DHM2025 Def. 1.3 (eqs. 1.9–1.10): Strict positivity and finiteness of the grand-canonical partition function $Z$. -/
  gc_Z_pos : 0 < gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0
  gc_Z_ne_top : gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0 ≠ ⊤
  /-- DHM2025 Def. 1.3 (eqs. 1.9–1.10, 1.13): Exact grand-canonical initial factorial correlation
      density written as the ratio of hard-core configuration integral series. -/
  gc_init_series : ∀ (s : ℕ) (z : Fin s → Vel × Vel),
    ENNReal.ofReal (D.corrFn s 0 z) =
      (∏ j : Fin s, ENNReal.ofReal (n0 (z j).1 (z j).2)) *
        (gcConfigWeight n0 D.εHS D.Nbar s z / gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0)
  /-- DHM2025 Def. 1.3 (eqs. 1.11, 1.13): First-order Tonelli combinatorial expectation identity
      for every nonnegative measurable test function $\varphi : \mathbb{T}^3 \times \mathbb{R}^3 \to [0, \infty]$. -/
  emp_expect_1 : ∀ (tTilde : ℝ) (φ : Vel × Vel → ℝ≥0∞),
    tTilde ∈ Set.Icc 0 tFin → Measurable φ →
    (∫⁻ samp, (ENNReal.ofReal D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
        φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) ∂D.P) =
      ∫⁻ x in unitCube3, ∫⁻ v : Vel,
        φ (x, v) * ENNReal.ofReal (D.corrFn 1 tTilde (fun _ => (x, v)))
  /-- DHM2025 Def. 1.3 (eqs. 1.11, 1.13): Second-order off-diagonal Tonelli combinatorial expectation
      identity for every nonnegative measurable test function $\varphi : \mathbb{T}^3 \times \mathbb{R}^3 \to [0, \infty]$. -/
  emp_expect_2 : ∀ (tTilde : ℝ) (φ : Vel × Vel → ℝ≥0∞),
    tTilde ∈ Set.Icc 0 tFin → Measurable φ →
    (∫⁻ samp, (ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
        ∑ i ∈ Finset.range (D.Npart samp),
          ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
            φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) *
            φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) ∂D.P) =
      ∫⁻ x1 in unitCube3, ∫⁻ v1 : Vel, ∫⁻ x2 in unitCube3, ∫⁻ v2 : Vel,
        φ (x1, v1) * φ (x2, v2) *
          ENNReal.ofReal (D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2)))
  /-- DHM2025 Prop. 1.2: Almost-sure conservation of particle number $N$ and kinetic Hamiltonian $H_N(\tilde t) = H_N(0)$. -/
  prop1_2_conservation : ∀ tTilde ∈ Set.Icc 0 tFin,
    (∀ᵐ samp ∂D.P, D.hamiltonian tTilde samp = D.hamiltonian 0 samp) ∧
    (∀ᵐ samp ∂D.P, D.augHamiltonian tTilde samp = D.augHamiltonian 0 samp)
  /-- Nonnegativity and measurability of rescaled correlation functions $\tilde f_s(\tilde t) \ge 0$,
      and measurability of the grand-canonical particle count and trajectories (DHM2025 Def. 1.3). -/
  corrFn_nonneg : ∀ (s : ℕ) (tTilde : ℝ), tTilde ∈ Set.Icc 0 tFin →
    ∀ z, 0 ≤ D.corrFn s tTilde z
  corrFn_measurable : ∀ (s : ℕ) (tTilde : ℝ), tTilde ∈ Set.Icc 0 tFin →
    Measurable (D.corrFn s tTilde)
  Npart_measurable : Measurable D.Npart
  posTilde_measurable : ∀ tTilde ∈ Set.Icc 0 tFin, ∀ j : ℕ,
    Measurable (fun samp => D.posTilde tTilde samp j)
  velTilde_measurable : ∀ tTilde ∈ Set.Icc 0 tFin, ∀ j : ℕ,
    Measurable (fun samp => D.velTilde tTilde samp j)
  /-- DHM2025 Thm 1 (eq. 1.18): Long-time Boltzmann–Grad $L^1$ convergence on $\mathbb{T}^3$
      for any jointly measurable nonnegative $1$-periodic a.e. mild solution $n$ with unit mass,
      spatially differentiable $n_0$, uniform Gaussian bound $\le A$, initial gradient bound $\le A$,
      and window (1.1) (matching §5.1 Remark of the paper). -/
  thm1_boltzmann_grad : ∀ (n : ℝ → Vel → Vel → ℝ) (βDHM A : ℝ),
    0 < βDHM → 0 < A →
    Measurable (fun p : ℝ × Vel × Vel => n p.1 p.2.1 p.2.2) →
    (∀ tTilde ∈ Set.Icc 0 tFin, IsPeriodic3D (n tTilde)) →
    (∀ tTilde ∈ Set.Icc 0 tFin, ∀ x v, 0 ≤ n tTilde x v) →
    (∀ x v, n 0 x v = n0 x v) →
    (∀ tTilde ∈ Set.Icc 0 tFin, ∀ᵐ p : Vel × Vel,
      n tTilde p.1 p.2 = n0 (p.1 - tTilde • p.2) p.2 +
        D.α * ∫ s in (0 : ℝ)..tTilde,
          boltzmannQ_DHM (n s (p.1 - (tTilde - s) • p.2)) p.2) →
    (∫ x in unitCube3, ∫ v : Vel, n0 x v) = 1 →
    (∀ x v, DifferentiableAt ℝ (fun y => n0 y v) x) →
    (∀ tTilde ∈ Set.Icc 0 tFin, ∀ x v,
      Real.exp (2 * βDHM * ‖v‖ ^ 2) * n tTilde x v ≤ A) →
    (∀ x v, Real.exp (2 * βDHM * ‖v‖ ^ 2) * ‖fderiv ℝ (fun y => n0 y v) x‖ ≤ A) →
    max 1 D.α * max 1 A * max 1 tFin ≤ cDHM βDHM * Real.sqrt (Real.log |Real.log D.εHS|) →
    ∀ tTilde ∈ Set.Icc 0 tFin, ∀ s : ℕ, 1 ≤ s → (s : ℝ) ≤ |Real.log D.εHS| →
      Integrable (fun z : Fin s → Vel × Vel =>
        if ∀ i, (z i).1 ∈ unitCube3 then
          |D.corrFn s tTilde z -
            (if z ∈ hardSphereDomain s D.εHS then ∏ i : Fin s, n tTilde (z i).1 (z i).2 else 0)|
        else 0) ∧
      (∫ z : Fin s → Vel × Vel,
        (if ∀ i, (z i).1 ∈ unitCube3 then
          |D.corrFn s tTilde z -
            (if z ∈ hardSphereDomain s D.εHS then ∏ i : Fin s, n tTilde (z i).1 (z i).2 else 0)|
         else 0)) ≤ D.εHS ^ θ

end HardSphereEuler
