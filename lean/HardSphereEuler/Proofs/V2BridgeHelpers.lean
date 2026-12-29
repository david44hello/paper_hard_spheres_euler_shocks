-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.MaxwellianEntropy
public import HardSphereEuler.Proofs.MildEquivAndVUnique
import Mathlib

/-!
# Version 2 Bridge Helpers: BV Measurability, Exact Local Maxwellian Smallness,
$L^\infty_{t,x} L^1_v$ Restart (Lemma 2.5), and Periodic Local Small-BV Euler Class (Theorem 4.4(ii))

All proofs in this module are self-contained (without open placeholders or custom axioms):
- `bv_measurable`, `smallBV_pointwise_bound`, `smallPeriodicBV_pointwise_bound`: every finite-TV
  function on $\mathbb{R}$ is Borel measurable, and `HasSmallBV` / `HasSmallPeriodicBV` yield
  everywhere pointwise state bounds.
- `lem_mild_restart_LinfL1` (v2 Lemma 2.5): derives a.e. characteristic `IntervalIntegrable`
  and subinterval restart from $Q(F, F) \in L^\infty([0, T] \times \mathbb{R}; L^1_v)$.
- `maxwellian_small_bounds`, `maxwellian_smallBV_to_kinetic`,
  `maxwellian_smallPeriodicBV_to_kinetic`: derives $L^\infty_x H_{3\varrho/2}$, $\mathrm{TV}_x(H_{3\varrho/2})$,
  $L^\infty_{x,v}(w_{q,\bar u})$, and smooth spatial gradient bounds for exact unmollified
  local Maxwellians $M_{U_0}$ directly from $D_0(U_0) \le \delta_0$ (Case (a) at $\ell = 0$
  in Theorems 1.5, 4.4, 1.1, and 1.3).
- `periodic_local_euler_exists`, `periodic_local_euler_unique`,
  `periodic_local_euler_prod_measure`: Theorem 4.4(ii) periodic local small-BV Euler semigroup
  class (existence, uniqueness across all length-1 dependence cones, and a local test-function
  distributional identity on $(0, T] \times (-1, 2)$).
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology ContDiff Classical

namespace HardSphereEuler

/-! ### 1. BV Measurability and Everywhere Pointwise Bounds -/

private lemma periodic1D_int {α : Type*} {f : ℝ → α} (hper : IsPeriodic1D 1 f) :
    ∀ (k : ℤ) (x : ℝ), f (x + k) = f x := by
  have hp : Function.Periodic f 1 := hper
  intro k x
  simpa only [zsmul_eq_mul, mul_one] using hp.int_mul k x

private lemma eVariationOn_sum_fin_le (f : ℝ → ℝ) {s : Set ℝ} {n : ℕ}
    {p : Fin (n + 1) → ℝ} (hp : Monotone p) (hmem : ∀ i, p i ∈ s) :
    (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) ≤ eVariationOn f s := by
  let q : ℕ → Fin (n + 1) := fun i => ⟨min i n, by omega⟩
  have hq : Monotone q := fun _ _ h => min_le_min h le_rfl
  have ht := eVariationOn.sum_le_of_monotoneOn_Iic (f := f) (s := s) (n := n)
    ((hp.comp hq).monotoneOn _) (fun i _ => hmem (q i))
  rw [← Fin.sum_univ_eq_sum_range] at ht
  refine le_trans (le_of_eq ?_) ht
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : q (i.val + 1) = i.succ := Fin.ext (by simp [q])
  have h2 : q i.val = i.castSucc := Fin.ext (by simp [q])
  simp only [Function.comp_apply, h1, h2]

private lemma eVariationOn_le_of_fin (f : ℝ → ℝ) {s : Set ℝ} {B : ℝ≥0∞}
    (h : ∀ (n : ℕ) (p : Fin (n + 1) → ℝ), Monotone p → (∀ i, p i ∈ s) →
      (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) ≤ B) :
    eVariationOn f s ≤ B := by
  apply iSup_le
  rintro ⟨n, ⟨u, hu, hmem⟩⟩
  change (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) ≤ B
  rw [← Fin.sum_univ_eq_sum_range]
  exact h n (fun i => u i.val) (fun _ _ hij => hu hij) (fun i => hmem i.val)

private lemma eVariationOn_Iic_add_edist_le (f : ℝ → ℝ) {s : Set ℝ} {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    eVariationOn f (s ∩ Set.Iic x) + edist (f x) (f y) ≤ eVariationOn f (s ∩ Set.Iic y) := by
  have hle : ∀ (n : ℕ) (p : Fin (n + 1) → ℝ), Monotone p → (∀ i, p i ∈ s ∩ Set.Iic x) →
      (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) + edist (f x) (f y) ≤
      eVariationOn f (s ∩ Set.Iic y) := by
    intro n p hp hmem
    let q : Fin (n + 3) → ℝ := fun r =>
      if h1 : r.val ≤ n then p ⟨r.val, by omega⟩
      else if r.val = n + 1 then x else y
    have hq_mono : Monotone q := by
      intro a b hab
      dsimp only [q]
      split_ifs with h1 h2 h3 h4 h5 h6
      · exact hp (show (⟨a.val, _⟩ : Fin (n + 1)) ≤ ⟨b.val, _⟩ from hab)
      · exact (hmem ⟨a.val, by omega⟩).2
      · exact le_trans (hmem ⟨a.val, by omega⟩).2 hxy
      · omega
      · exact le_rfl
      · exact hxy
      · omega
      · omega
      · exact le_rfl
    have hq_mem : ∀ r, q r ∈ s ∩ Set.Iic y := by
      intro r; dsimp only [q]; split_ifs with h1 h2
      · exact ⟨(hmem _).1, le_trans (hmem _).2 hxy⟩
      · exact ⟨hx, hxy⟩
      · exact ⟨hy, le_rfl⟩
    have hsum := eVariationOn_sum_fin_le f hq_mono hq_mem
    have hsplit : (∑ r : Fin (n + 2), edist (f (q r.succ)) (f (q r.castSucc))) =
        (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) +
        edist (f x) (f (p (Fin.last n))) + edist (f y) (f x) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun i _ => ?_
          have h1 : q i.castSucc.castSucc.succ = p i.succ := by
            dsimp only [q]; rw [dif_pos (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]; rfl
          have h2 : q i.castSucc.castSucc.castSucc = p i.castSucc := by
            dsimp only [q]; rw [dif_pos (by simp only [Fin.val_castSucc]; omega)]; rfl
          rw [h1, h2]
        · have h1 : q (Fin.last n).castSucc.succ = x := by
            dsimp [q]; rw [dif_neg (by simp), if_pos (by simp)]
          have h2 : q (Fin.last n).castSucc.castSucc = p (Fin.last n) := by
            dsimp [q]; rw [dif_pos (by simp)]; rfl
          rw [h1, h2]
      · have h1 : q (Fin.last (n + 1)).succ = y := by
          dsimp [q]; rw [dif_neg (by simp), if_neg (by simp)]
        have h2 : q (Fin.last (n + 1)).castSucc = x := by
          dsimp [q]; rw [dif_neg (by simp), if_pos (by simp)]
        rw [h1, h2]
    rw [hsplit, edist_comm (f y) (f x)] at hsum
    calc (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) + edist (f x) (f y)
        ≤ (∑ i : Fin n, edist (f (p i.succ)) (f (p i.castSucc))) +
          edist (f x) (f (p (Fin.last n))) + edist (f x) (f y) := by
            exact add_le_add (le_self_add) le_rfl
      _ ≤ eVariationOn f (s ∩ Set.Iic y) := hsum
  haveI : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ s ∩ Set.Iic x }) :=
    ⟨⟨0, ⟨fun _ => x, monotone_const, fun _ => ⟨hx, le_rfl⟩⟩⟩⟩
  unfold eVariationOn
  rw [ENNReal.iSup_add]
  refine iSup_le fun ⟨n, ⟨u, hu, hmem⟩⟩ => ?_
  change (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) + edist (f x) (f y) ≤ _
  rw [← Fin.sum_univ_eq_sum_range]
  exact hle n (fun i => u i.val) (fun _ _ hij => hu hij) (fun i => hmem i.val)

private lemma exists_monotoneOn_sub_of_eVariationOn {f : ℝ → ℝ} {s : Set ℝ}
    (hf : eVariationOn f s ≠ ⊤) :
    ∃ p q : ℝ → ℝ, MonotoneOn p s ∧ MonotoneOn q s ∧ ∀ x ∈ s, f x = p x - q x := by
  let V : ℝ → ℝ := fun x => (eVariationOn f (s ∩ Set.Iic x)).toReal
  let W : ℝ → ℝ := fun x => V x - f x
  have hfin : ∀ x, eVariationOn f (s ∩ Set.Iic x) ≠ ⊤ := fun x =>
    ne_top_of_le_ne_top hf (eVariationOn.mono f Set.inter_subset_left)
  have hV_mono : MonotoneOn V s := fun x _ y _ hxy =>
    ENNReal.toReal_mono (hfin y) (eVariationOn.mono f
      (Set.inter_subset_inter_right s (Set.Iic_subset_Iic.mpr hxy)))
  have hW_mono : MonotoneOn W s := fun x hx y hy hxy => by
    have h1 := eVariationOn_Iic_add_edist_le f hx hy hxy
    have h2 := ENNReal.toReal_mono (hfin y) h1
    rw [ENNReal.toReal_add (hfin x) (edist_ne_top (f x) (f y)), edist_dist,
      ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at h2
    have h3 : f y - f x ≤ |f x - f y| := by
      rw [abs_sub_comm]; exact le_abs_self _
    dsimp [W, V] at h2 ⊢; linarith
  exact ⟨V, W, hV_mono, hW_mono, fun x _ => by dsimp [W]; ring⟩

/-- Any real function of finite total variation on $\mathbb{R}$ is Borel measurable. -/
lemma bv_measurable {f : ℝ → ℝ} (hf : eVariationOn f Set.univ ≠ ⊤) : Measurable f := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_monotoneOn_sub_of_eVariationOn hf
  have hp' : Monotone p := monotoneOn_univ.mp hp
  have hq' : Monotone q := monotoneOn_univ.mp hq
  have heq : f = fun x => p x - q x := funext fun x => hpq x (Set.mem_univ x)
  rw [heq]
  exact hp'.measurable.sub hq'.measurable

/-- Any 1-periodic real function of finite total variation on $[0, 1]$ is Borel measurable. -/
lemma periodic_bv_measurable {f : ℝ → ℝ} (hper : IsPeriodic1D 1 f)
    (hf : eVariationOn f (Set.Icc 0 1) ≠ ⊤) : Measurable f := by
  obtain ⟨p, q, hp, hq, hpq⟩ := exists_monotoneOn_sub_of_eVariationOn hf
  let pExt : ℝ → ℝ := fun x =>
    if x < 0 then p 0 else if x ≤ 1 then p x else p 1
  let qExt : ℝ → ℝ := fun x =>
    if x < 0 then q 0 else if x ≤ 1 then q x else q 1
  have hpExt : Monotone pExt := by
    intro a b hab
    dsimp only [pExt]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact le_rfl
    · exact hp ⟨le_rfl, zero_le_one⟩ ⟨not_lt.mp h2, h3⟩ (not_lt.mp h2)
    · exact hp ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    · linarith
    · exact hp ⟨not_lt.mp h1, h4⟩ ⟨not_lt.mp h5, h6⟩ hab
    · exact hp ⟨not_lt.mp h1, h4⟩ ⟨zero_le_one, le_rfl⟩ h4
    · linarith
    · linarith
    · exact le_rfl
  have hqExt : Monotone qExt := by
    intro a b hab
    dsimp only [qExt]
    split_ifs with h1 h2 h3 h4 h5 h6
    · exact le_rfl
    · exact hq ⟨le_rfl, zero_le_one⟩ ⟨not_lt.mp h2, h3⟩ (not_lt.mp h2)
    · exact hq ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    · linarith
    · exact hq ⟨not_lt.mp h1, h4⟩ ⟨not_lt.mp h5, h6⟩ hab
    · exact hq ⟨not_lt.mp h1, h4⟩ ⟨zero_le_one, le_rfl⟩ h4
    · linarith
    · linarith
    · exact le_rfl
  have heq : f = fun x => pExt (Int.fract x) - qExt (Int.fract x) := by
    ext x
    have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hfr1 : Int.fract x ≤ 1 := (Int.fract_lt_one x).le
    have hfx : f x = f (Int.fract x) := by
      have := periodic1D_int hper ⌊x⌋ (Int.fract x)
      rwa [Int.fract_add_floor] at this
    rw [hfx, hpq (Int.fract x) ⟨hfr0, hfr1⟩]
    dsimp only [pExt, qExt]
    rw [if_neg (not_lt.mpr hfr0), if_pos hfr1, if_neg (not_lt.mpr hfr0), if_pos hfr1]
  rw [heq]
  exact (hpExt.measurable.comp measurable_fract).sub (hqExt.measurable.comp measurable_fract)

lemma eulerState_norm_nonneg (U : EulerState) : 0 ≤ U.norm := by
  unfold EulerState.norm; positivity

lemma eulerState_norm_triangle (U V W : EulerState) :
    (U - W).norm ≤ (U - V).norm + (V - W).norm := by
  change |U.ρ - W.ρ| + |U.m - W.m| + |U.E - W.E| ≤
    (|U.ρ - V.ρ| + |U.m - V.m| + |U.E - V.E|) + (|V.ρ - W.ρ| + |V.m - W.m| + |V.E - W.E|)
  have h1 : |U.ρ - W.ρ| ≤ |U.ρ - V.ρ| + |V.ρ - W.ρ| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (U.ρ - V.ρ) (V.ρ - W.ρ)
  have h2 : |U.m - W.m| ≤ |U.m - V.m| + |V.m - W.m| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (U.m - V.m) (V.m - W.m)
  have h3 : |U.E - W.E| ≤ |U.E - V.E| + |V.E - W.E| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (U.E - V.E) (V.E - W.E)
  linarith

lemma euler_diff_le_eulerTV {U : ℝ → EulerState} {S : Set ℝ}
    (hfin : eulerTV U S ≠ ⊤) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    (U x - U y).norm ≤ (eulerTV U S).toReal := by
  have hρ_nt : eVariationOn (fun z => (U z).ρ) S ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_self_add le_self_add)
  have hm_nt : eVariationOn (fun z => (U z).m) S ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (le_trans le_add_self le_self_add)
  have hE_nt : eVariationOn (fun z => (U z).E) S ≠ ⊤ :=
    ne_top_of_le_ne_top hfin le_add_self
  have hcomp : ∀ (g : ℝ → ℝ), eVariationOn g S ≠ ⊤ →
      |g x - g y| ≤ (eVariationOn g S).toReal := fun g hg => by
    have hle : edist (g x) (g y) ≤ eVariationOn g S := eVariationOn.edist_le g hx hy
    have hto := ENNReal.toReal_mono hg hle
    rwa [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at hto
  have h1 := hcomp (fun z => (U z).ρ) hρ_nt
  have h2 := hcomp (fun z => (U z).m) hm_nt
  have h3 := hcomp (fun z => (U z).E) hE_nt
  unfold eulerTV
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hρ_nt, hm_nt⟩) hE_nt,
    ENNReal.toReal_add hρ_nt hm_nt]
  change |(U x).ρ - (U y).ρ| + |(U x).m - (U y).m| + |(U x).E - (U y).E| ≤ _
  linarith

lemma euler_bv_measurable {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (h : HasSmallBV Ubar U0 δ) :
    Measurable (fun x => (U0 x).ρ) ∧
    Measurable (fun x => (U0 x).m) ∧
    Measurable (fun x => (U0 x).E) := by
  have hfin := h.2.1
  exact ⟨bv_measurable (ne_top_of_le_ne_top hfin (le_trans le_self_add le_self_add)),
    bv_measurable (ne_top_of_le_ne_top hfin (le_trans le_add_self le_self_add)),
    bv_measurable (ne_top_of_le_ne_top hfin le_add_self)⟩

lemma euler_periodic_bv_measurable {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (hper : IsPeriodic1D 1 U0) (h : HasSmallPeriodicBV Ubar U0 1 δ) :
    Measurable (fun x => (U0 x).ρ) ∧
    Measurable (fun x => (U0 x).m) ∧
    Measurable (fun x => (U0 x).E) := by
  have hfin := h.2.1
  exact ⟨periodic_bv_measurable (fun x => congrArg EulerState.ρ (hper x))
      (ne_top_of_le_ne_top hfin (le_trans le_self_add le_self_add)),
    periodic_bv_measurable (fun x => congrArg EulerState.m (hper x))
      (ne_top_of_le_ne_top hfin (le_trans le_add_self le_self_add)),
    periodic_bv_measurable (fun x => congrArg EulerState.E (hper x))
      (ne_top_of_le_ne_top hfin le_add_self)⟩

lemma euler_bv_norm_measurable {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (h : HasSmallBV Ubar U0 δ) :
    Measurable (fun x => (U0 x - Ubar).norm) := by
  obtain ⟨hρ, hm, hE⟩ := euler_bv_measurable h
  change Measurable (fun x => |(U0 x).ρ - Ubar.ρ| + |(U0 x).m - Ubar.m| + |(U0 x).E - Ubar.E|)
  fun_prop

lemma euler_periodic_bv_norm_measurable {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (hper : IsPeriodic1D 1 U0) (h : HasSmallPeriodicBV Ubar U0 1 δ) :
    Measurable (fun x => (U0 x - Ubar).norm) := by
  obtain ⟨hρ, hm, hE⟩ := euler_periodic_bv_measurable hper h
  change Measurable (fun x => |(U0 x).ρ - Ubar.ρ| + |(U0 x).m - Ubar.m| + |(U0 x).E - Ubar.E|)
  fun_prop

/-- `HasSmallBV Ubar U0 δ` implies `(U0 x - Ubar).norm ≤ δ` for EVERY `x : ℝ`. -/
lemma smallBV_pointwise_bound {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (h : HasSmallBV Ubar U0 δ) (x : ℝ) :
    (U0 x - Ubar).norm ≤ δ := by
  have hm : AEStronglyMeasurable (fun z : ℝ => (U0 z - Ubar).norm) volume :=
    (euler_bv_norm_measurable h).aestronglyMeasurable
  obtain ⟨hLinf_nt, hTV_nt, hsum⟩ := h
  have hae : ∀ᵐ y : ℝ, (U0 y - Ubar).norm ≤
      (eLpNorm (fun z : ℝ => (U0 z - Ubar).norm) ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : ℝ => (U0 z - Ubar).norm) (μ := volume)] with y hy
    rw [← eLpNorm_exponent_top hm] at hy
    have h1 := ENNReal.toReal_mono hLinf_nt hy
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (eulerState_norm_nonneg _)] at h1
    exact h1
  obtain ⟨y, hy⟩ := hae.exists
  have hdiff := euler_diff_le_eulerTV hTV_nt (Set.mem_univ x) (Set.mem_univ y)
  have htri := eulerState_norm_triangle (U0 x) (U0 y) Ubar
  unfold smallBVNorm at hsum
  linarith

/-- `HasSmallPeriodicBV Ubar U0 1 δ` for a 1-periodic `U0` implies `(U0 x - Ubar).norm ≤ δ` EVERYWHERE. -/
lemma smallPeriodicBV_pointwise_bound {Ubar : EulerState} {U0 : ℝ → EulerState} {δ : ℝ}
    (hper : IsPeriodic1D 1 U0) (h : HasSmallPeriodicBV Ubar U0 1 δ) (x : ℝ) :
    (U0 x - Ubar).norm ≤ δ := by
  have hm : AEStronglyMeasurable (fun z : ℝ => (U0 z - Ubar).norm) volume :=
    (euler_periodic_bv_norm_measurable hper h).aestronglyMeasurable
  obtain ⟨hLinf_nt, hTV_nt, hsum⟩ := h
  have hae : ∀ᵐ y : ℝ, (U0 y - Ubar).norm ≤
      (eLpNorm (fun z : ℝ => (U0 z - Ubar).norm) ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : ℝ => (U0 z - Ubar).norm) (μ := volume)] with y hy
    rw [← eLpNorm_exponent_top hm] at hy
    have h1 := ENNReal.toReal_mono hLinf_nt hy
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (eulerState_norm_nonneg _)] at h1
    exact h1
  have hvol : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
  have hne : ∃ y ∈ Set.Icc (0 : ℝ) 1, (U0 y - Ubar).norm ≤
      (eLpNorm (fun z : ℝ => (U0 z - Ubar).norm) ⊤ volume).toReal := by
    by_contra hnone; push Not at hnone
    have hnull : volume (Set.Icc (0 : ℝ) 1) = 0 :=
      measure_mono_null (fun y hy => not_le.mpr (hnone y hy)) (ae_iff.mp hae)
    exact hvol hnull
  obtain ⟨y, hyI, hy⟩ := hne
  have hfx : U0 x = U0 (Int.fract x) := by
    have := periodic1D_int hper ⌊x⌋ (Int.fract x); rwa [Int.fract_add_floor] at this
  rw [hfx]
  have hdiff := euler_diff_le_eulerTV hTV_nt ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ hyI
  have htri := eulerState_norm_triangle (U0 (Int.fract x)) (U0 y) Ubar
  linarith

/-! ### 2. Lemma 2.5: Restart from $Q(F, F) \in L^\infty([0, T] \times \mathbb{R}; L^1_v)$ -/

/-- **Lemma 2.5 (Restart on subintervals from $Q(F, F) \in L^\infty([0, T] \times \mathbb{R}; L^1_v)$).**
Derives a.e. characteristic `IntervalIntegrable` on $[0, T]$ from the printed $L^\infty_{t,x} L^1_v$
condition and invokes `lem_mild_restart`. -/
theorem lem_mild_restart_LinfL1 {ε t0 t1 T : ℝ} (hε : 0 < ε) (h0 : 0 ≤ t0) (ht : t0 < t1) (hT : t1 ≤ T)
    {F : ℝ → ℝ → Vel → ℝ}
    (hQm : Measurable (fun p : ℝ × ℝ × Vel => boltzmannQ (F p.1 p.2.1) (F p.1 p.2.1) p.2.2))
    (hQbdd : ∃ B ≥ 0, ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ,
      (∫⁻ v : Vel, ENNReal.ofReal |boltzmannQ (F t x) (F t x) v|) ≤ ENNReal.ofReal B)
    (hsol : IsSignedIntegralSolOn ε 0 T F) :
    IsSignedIntegralSolOn ε t0 t1 F := by
  obtain ⟨B, hB0, hQB⟩ := hQbdd
  have hT0 : 0 ≤ T := le_trans h0 (le_trans ht.le hT)
  let G : ℝ × ℝ × Vel → ℝ := fun p => boltzmannQ (F p.1 (p.2.1 + p.1 * p.2.2 0))
    (F p.1 (p.2.1 + p.1 * p.2.2 0)) p.2.2
  have hGm : Measurable G :=
    hQm.comp (measurable_fst.prodMk
      (((measurable_fst.comp measurable_snd).add
        (measurable_fst.mul ((EuclideanSpace.proj 0).continuous.measurable.comp
          (measurable_snd.comp measurable_snd)))).prodMk
        (measurable_snd.comp measurable_snd)))
  have hbox : ∀ (K R : ℕ), ∀ᵐ p : ℝ × Vel, |p.1| ≤ (K : ℝ) ∧ ‖p.2‖ ≤ (R : ℝ) →
      IntervalIntegrable (fun s => G (s, p)) volume 0 T := by
    intro K R
    let SX : Set ℝ := Set.Icc (-(K : ℝ)) (K : ℝ)
    let SV : Set Vel := Metric.closedBall (0 : Vel) (R : ℝ)
    let μBox : Measure (ℝ × Vel) := (volume.restrict SX).prod (volume.restrict SV)
    have hM : (0 : ℝ) ≤ (K : ℝ) + T * (R : ℝ) := by positivity
    let M : ℝ := (K : ℝ) + T * (R : ℝ)
    have hfin : (∫⁻ p : ℝ × Vel, (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal |G (s, p)|) ∂μBox) < ⊤ := by
      have hswap : (∫⁻ p : ℝ × Vel, (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal |G (s, p)|) ∂μBox) =
          ∫⁻ s in Set.Icc 0 T, (∫⁻ p : ℝ × Vel, ENNReal.ofReal |G (s, p)| ∂μBox) :=
        lintegral_lintegral_swap
          ((ENNReal.measurable_ofReal.comp hGm.abs).comp
            (measurable_snd.prodMk measurable_fst)).aemeasurable
      rw [hswap]
      have hinner : ∀ s ∈ Set.Icc 0 T,
          (∫⁻ p : ℝ × Vel, ENNReal.ofReal |G (s, p)| ∂μBox) ≤ ENNReal.ofReal (2 * M * B) := by
        intro s hs
        have hGs_m : Measurable (fun p : ℝ × Vel => ENNReal.ofReal |G (s, p)|) :=
          ENNReal.measurable_ofReal.comp (hGm.comp (measurable_const.prodMk measurable_id)).abs
        rw [lintegral_prod _ hGs_m.aemeasurable, lintegral_lintegral_swap hGs_m.aemeasurable]
        have hshift : ∀ v ∈ SV,
            (∫⁻ x in SX, ENNReal.ofReal |boltzmannQ (F s (x + s * v 0)) (F s (x + s * v 0)) v|) ≤
            ∫⁻ y in Set.Icc (-M) M, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| := by
          intro v hv
          have hv0 : |v 0| ≤ (R : ℝ) := by
            have h1 : |v 0| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
            have h2 : ‖v‖ ≤ (R : ℝ) := by simpa [SV, Metric.mem_closedBall, dist_zero_right] using hv
            exact h1.trans h2
          have hsv : |s * v 0| ≤ T * (R : ℝ) := by
            rw [abs_mul, abs_of_nonneg hs.1]
            exact mul_le_mul hs.2 hv0 (abs_nonneg _) hT0
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
          rw [← lintegral_add_right_eq_self
            (fun y : ℝ => (Set.Icc (-M) M).indicator
              (fun z => ENNReal.ofReal |boltzmannQ (F s z) (F s z) v|) y) (s * v 0)]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ SX
          · rw [Set.indicator_of_mem hx]
            have hxM : x + s * v 0 ∈ Set.Icc (-M) M := by
              have habs := abs_le.mp hsv
              exact ⟨by dsimp only [M]; linarith [hx.1, habs.1],
                by dsimp only [M]; linarith [hx.2, habs.2]⟩
            rw [Set.indicator_of_mem hxM]
          · rw [Set.indicator_of_notMem hx]; exact zero_le
        have hstep1 : (∫⁻ v in SV, ∫⁻ x in SX, ENNReal.ofReal |G (s, x, v)|) ≤
            ∫⁻ v : Vel, ∫⁻ y in Set.Icc (-M) M, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| := by
          calc (∫⁻ v in SV, ∫⁻ x in SX, ENNReal.ofReal |G (s, x, v)|)
              ≤ ∫⁻ v in SV, ∫⁻ y in Set.Icc (-M) M, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| :=
                setLIntegral_mono' measurableSet_closedBall hshift
            _ ≤ ∫⁻ v : Vel, ∫⁻ y in Set.Icc (-M) M, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| :=
                setLIntegral_le_lintegral SV _
        have hQs_m : Measurable (fun p : ℝ × Vel => ENNReal.ofReal |boltzmannQ (F s p.1) (F s p.1) p.2|) :=
          ENNReal.measurable_ofReal.comp (hQm.comp (measurable_const.prodMk measurable_id)).abs
        have hswap2 : (∫⁻ v : Vel, ∫⁻ y in Set.Icc (-M) M, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v|) =
            ∫⁻ y in Set.Icc (-M) M, ∫⁻ v : Vel, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| :=
          (lintegral_lintegral_swap hQs_m.aemeasurable).symm
        calc (∫⁻ v in SV, ∫⁻ x in SX, ENNReal.ofReal |G (s, x, v)|)
            ≤ ∫⁻ y in Set.Icc (-M) M, ∫⁻ v : Vel, ENNReal.ofReal |boltzmannQ (F s y) (F s y) v| := by
              rw [← hswap2]; exact hstep1
          _ ≤ ∫⁻ _y in Set.Icc (-M) M, ENNReal.ofReal B :=
              lintegral_mono_ae (ae_restrict_of_ae (hQB s hs))
          _ = ENNReal.ofReal B * volume (Set.Icc (-M) M) := by rw [setLIntegral_const]
          _ = ENNReal.ofReal (2 * M * B) := by
              rw [Real.volume_Icc, show M - -M = 2 * M by ring,
                ← ENNReal.ofReal_mul hB0]; ring_nf
      calc (∫⁻ s in Set.Icc 0 T, ∫⁻ p : ℝ × Vel, ENNReal.ofReal |G (s, p)| ∂μBox)
          ≤ ∫⁻ _s in Set.Icc 0 T, ENNReal.ofReal (2 * M * B) :=
            setLIntegral_mono' measurableSet_Icc hinner
        _ = ENNReal.ofReal (2 * M * B) * volume (Set.Icc 0 T) := by rw [setLIntegral_const]
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
    have hae_fin : ∀ᵐ p : ℝ × Vel ∂μBox,
        (∫⁻ s in Set.Icc 0 T, ENNReal.ofReal |G (s, p)|) < ⊤ :=
      ae_lt_top (Measurable.lintegral_prod_right'
        ((ENNReal.measurable_ofReal.comp hGm.abs).comp
          (measurable_snd.prodMk measurable_fst))) hfin.ne
    have hprod_res : μBox = (volume : Measure (ℝ × Vel)).restrict (SX ×ˢ SV) := by
      dsimp [μBox]; exact Measure.prod_restrict SX SV
    rw [hprod_res, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_closedBall)] at hae_fin
    filter_upwards [hae_fin] with p hp hbox_p
    have hmem : p ∈ SX ×ˢ SV :=
      ⟨abs_le.mp hbox_p.1, by simpa [SV, Metric.mem_closedBall, dist_zero_right] using hbox_p.2⟩
    have hlt := hp hmem
    have hmeas_s : Measurable (fun s : ℝ => G (s, p)) :=
      hGm.comp (measurable_id.prodMk measurable_const)
    have hint_Ioc : IntegrableOn (fun s : ℝ => G (s, p)) (Set.Ioc 0 T) volume := by
      refine ⟨hmeas_s.aestronglyMeasurable, ?_⟩
      unfold HasFiniteIntegral
      have hle : (∫⁻ s in Set.Ioc 0 T, ‖G (s, p)‖ₑ) ≤ ∫⁻ s in Set.Icc 0 T, ENNReal.ofReal |G (s, p)| := by
        refine (lintegral_mono_set Set.Ioc_subset_Icc_self).trans_eq ?_
        refine lintegral_congr fun s => ?_
        rw [Real.eNorm_eq_ofReal_abs]
      exact lt_of_le_of_lt hle hlt
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT0).mpr hint_Ioc
  have hint : ∀ᵐ p : ℝ × Vel, IntervalIntegrable (fun s => G (s, p)) volume 0 T := by
    have hall : ∀ᵐ p : ℝ × Vel, ∀ K : ℕ, ∀ R : ℕ, |p.1| ≤ (K : ℝ) ∧ ‖p.2‖ ≤ (R : ℝ) →
        IntervalIntegrable (fun s => G (s, p)) volume 0 T := by
      rw [ae_all_iff]; intro K; rw [ae_all_iff]; intro R; exact hbox K R
    filter_upwards [hall] with p hp
    exact hp (Nat.ceil |p.1|) (Nat.ceil ‖p.2‖) ⟨Nat.le_ceil _, Nat.le_ceil _⟩
  exact lem_mild_restart hε h0 ht hT hint hsol

/-! ### 3. Exact Local Maxwellian Smallness, Lipschitz, $H_{3\varrho/2}$, and Derivative Bounds -/

private lemma e1_apply : e1 0 = 1 ∧ e1 1 = 0 ∧ e1 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [e1, EuclideanSpace.single, Pi.single_apply]

private lemma e1_norm_eq_one : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have ⟨h0, h1, h2⟩ := e1_apply
    simp [h0, h1, h2]
  nlinarith [norm_nonneg e1]

private lemma vel_sub_smul_e1_norm_sq (v : Vel) (u : ℝ) :
    ‖v - u • e1‖ ^ 2 = (v 0 - u) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have ⟨h0, h1, h2⟩ := e1_apply
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, h0, h1, h2,
    mul_one, mul_zero, sub_zero, Real.norm_eq_abs, sq_abs]

private lemma euler_ball_controls {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {r_exp : ℝ} (hr_pos : 0 < r_exp) (hr_lt : r_exp < 1 / (2 * Ubar.temp)) :
    let r_mid := (r_exp + 1 / (2 * Ubar.temp)) / 2
    ∃ δM > 0, ∃ θmin > 0, ∃ θmax > 0,
      θmin < Ubar.temp ∧ Ubar.temp < θmax ∧ 1 / (2 * θmax) = r_mid ∧
      ∀ W : EulerState, (W - Ubar).norm ≤ δM →
        W.IsPhysical ∧ Ubar.ρ / 2 ≤ W.ρ ∧ W.ρ ≤ 2 * Ubar.ρ ∧
        θmin ≤ W.temp ∧ W.temp ≤ θmax ∧ |W.bulkVel - Ubar.bulkVel| ≤ 1 := by
  intro r_mid
  have hθ0 : 0 < Ubar.temp := EulerState.temp_pos hU
  have hrmid_pos : 0 < r_mid := by dsimp [r_mid]; linarith
  have hrmid_lt : r_mid < 1 / (2 * Ubar.temp) := by dsimp [r_mid]; linarith
  let θmin : ℝ := Ubar.temp / 2
  let θmax : ℝ := 1 / (2 * r_mid)
  have hθmin_pos : 0 < θmin := by positivity
  have hθmax_pos : 0 < θmax := by positivity
  have hθmin_lt : θmin < Ubar.temp := by dsimp [θmin]; linarith
  have hθmax_gt : Ubar.temp < θmax := by
    dsimp [θmax]
    rw [lt_div_iff₀ (by positivity)]
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * Ubar.temp)).mp hrmid_lt
    linarith
  have hθmax_inv : 1 / (2 * θmax) = r_mid := by
    dsimp [θmax]; field_simp [hrmid_pos.ne']
  -- Continuity of (ρ, m, E) ↦ (temp, bulkVel) at (Ubar.ρ, Ubar.m, Ubar.E)
  let fTemp : ℝ × ℝ × ℝ → ℝ := fun p => (2 * p.1 * p.2.2 - p.2.1 ^ 2) / (3 * p.1 ^ 2)
  let fVel : ℝ × ℝ × ℝ → ℝ := fun p => p.2.1 / p.1
  let p0 : ℝ × ℝ × ℝ := (Ubar.ρ, Ubar.m, Ubar.E)
  have hfTemp_c : ContinuousAt fTemp p0 := by
    have hden : 3 * p0.1 ^ 2 ≠ 0 := by
      dsimp [p0]; exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hU.1.ne')
    fun_prop (disch := exact hden)
  have hfVel_c : ContinuousAt fVel p0 := by
    have hden : p0.1 ≠ 0 := hU.1.ne'
    fun_prop (disch := exact hden)
  let εθ : ℝ := min (Ubar.temp - θmin) (θmax - Ubar.temp)
  have hεθ : 0 < εθ := lt_min (by linarith) (by linarith)
  obtain ⟨δ1, hδ1, h1⟩ := Metric.continuousAt_iff.mp hfTemp_c εθ hεθ
  obtain ⟨δ2, hδ2, h2⟩ := Metric.continuousAt_iff.mp hfVel_c 1 zero_lt_one
  let δM : ℝ := min (Ubar.ρ / 2) (min (δ1 / 2) (δ2 / 2))
  have hδM : 0 < δM := lt_min (by linarith [hU.1]) (lt_min (by positivity) (by positivity))
  refine ⟨δM, hδM, θmin, hθmin_pos, θmax, hθmax_pos, hθmin_lt, hθmax_gt, hθmax_inv, ?_⟩
  intro W hW
  have hW' : |W.ρ - Ubar.ρ| + |W.m - Ubar.m| + |W.E - Ubar.E| ≤ δM := hW
  have hρ_le : |W.ρ - Ubar.ρ| ≤ δM := by linarith [abs_nonneg (W.m - Ubar.m), abs_nonneg (W.E - Ubar.E)]
  have hm_le : |W.m - Ubar.m| ≤ δM := by linarith [abs_nonneg (W.ρ - Ubar.ρ), abs_nonneg (W.E - Ubar.E)]
  have hE_le : |W.E - Ubar.E| ≤ δM := by linarith [abs_nonneg (W.ρ - Ubar.ρ), abs_nonneg (W.m - Ubar.m)]
  have hδM_ρ : δM ≤ Ubar.ρ / 2 := min_le_left _ _
  have hδM_1 : δM < δ1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have hδM_2 : δM < δ2 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by linarith)
  have hdist : ∀ {r : ℝ}, δM < r → dist (W.ρ, W.m, W.E) p0 < r := fun hr => by
    rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    exact ⟨lt_of_le_of_lt (by simpa [Real.dist_eq] using hρ_le) hr,
      lt_of_le_of_lt (by simpa [Real.dist_eq] using hm_le) hr,
      lt_of_le_of_lt (by simpa [Real.dist_eq] using hE_le) hr⟩
  have htemp_d : |W.temp - Ubar.temp| < εθ := by
    simpa [fTemp, p0, EulerState.temp, Real.dist_eq] using h1 (hdist hδM_1)
  have hvel_d : |W.bulkVel - Ubar.bulkVel| < 1 := by
    simpa [fVel, p0, EulerState.bulkVel, Real.dist_eq] using h2 (hdist hδM_2)
  have hρ_lo : Ubar.ρ / 2 ≤ W.ρ := by linarith [(abs_le.mp hρ_le).1]
  have hρ_hi : W.ρ ≤ 2 * Ubar.ρ := by linarith [(abs_le.mp hρ_le).2, hU.1]
  have htemp_lo : θmin ≤ W.temp := by
    linarith [(abs_lt.mp htemp_d).1, min_le_left (Ubar.temp - θmin) (θmax - Ubar.temp)]
  have htemp_hi : W.temp ≤ θmax := by
    linarith [(abs_lt.mp htemp_d).2, min_le_right (Ubar.temp - θmin) (θmax - Ubar.temp)]
  have hWphys : W.IsPhysical := by
    have hWρ_pos : 0 < W.ρ := by linarith [hU.1]
    refine ⟨hWρ_pos, ?_⟩
    have hpos : 0 < W.temp := lt_of_lt_of_le hθmin_pos htemp_lo
    unfold EulerState.temp at hpos
    have hden : 0 < 3 * W.ρ ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hWρ_pos)
    have hnum := (div_pos_iff_of_pos_right hden).mp hpos
    linarith
  exact ⟨hWphys, hρ_lo, hρ_hi, htemp_lo, htemp_hi, hvel_d.le⟩

private lemma gaussian_poly_shift_absorb {r_exp θmax θ0 u0 ubar : ℝ}
    (hr_pos : 0 < r_exp) (hθ0 : 0 < θ0) (hθhi : θ0 ≤ θmax)
    (hrmid_gt : r_exp < 1 / (2 * θmax)) (hvel : |u0 - ubar| ≤ 1) (v : Vel) :
    let η := (1 / (2 * θmax) - r_exp) / 2
    let s := r_exp / (r_exp + η)
    (1 + ‖v - u0 • e1‖ ^ 2) * Real.exp (-(‖v - u0 • e1‖ ^ 2) / (2 * θ0)) ≤
      (2 + 2 / η) * Real.exp ((r_exp + η) * (s / (1 - s))) *
        Real.exp (-(r_exp * ‖v - ubar • e1‖ ^ 2)) := by
  intro η s
  have hη : 0 < η := by dsimp [η]; linarith
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_lt : s < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h1ms : 0 < 1 - s := sub_pos.mpr hs_lt
  let sq0 := ‖v - u0 • e1‖ ^ 2
  have hpoly : 1 + sq0 ≤ (2 + 2 / η) * Real.exp (η * sq0) := by
    have hexp := Real.add_one_le_exp (η * sq0)
    have hsq_le : sq0 ≤ (1 / η) * Real.exp (η * sq0) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη]; linarith
    have h1_le : (1 : ℝ) ≤ Real.exp (η * sq0) := Real.one_le_exp (mul_nonneg hη.le (sq_nonneg _))
    have hinv_nn : (0 : ℝ) ≤ 1 / η := by positivity
    calc 1 + sq0 ≤ 1 * Real.exp (η * sq0) + (1 / η) * Real.exp (η * sq0) := add_le_add (by linarith) hsq_le
      _ = (1 + 1 / η) * Real.exp (η * sq0) := by ring
      _ ≤ (2 + 2 / η) * Real.exp (η * sq0) :=
          mul_le_mul_of_nonneg_right
            (by have h2 : 2 / η = 2 * (1 / η) := by ring
                linarith [hinv_nn, h2])
            (Real.exp_pos _).le
  have hrate : r_exp + η ≤ 1 / (2 * θ0) - η := by
    have h1 : 1 / (2 * θmax) ≤ 1 / (2 * θ0) :=
      div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
    dsimp [η]; linarith
  have hexp1 : (1 + sq0) * Real.exp (-sq0 / (2 * θ0)) ≤
      (2 + 2 / η) * Real.exp (-((r_exp + η) * sq0)) := by
    calc (1 + sq0) * Real.exp (-sq0 / (2 * θ0))
        ≤ ((2 + 2 / η) * Real.exp (η * sq0)) * Real.exp (-sq0 / (2 * θ0)) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = (2 + 2 / η) * Real.exp (-((1 / (2 * θ0) - η) * sq0)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ (2 + 2 / η) * Real.exp (-((r_exp + η) * sq0)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖v - u0 • e1‖])) (by positivity)
  have htri : ‖v - ubar • e1‖ ≤ ‖v - u0 • e1‖ + |u0 - ubar| := by
    have heq : v - ubar • e1 = (v - u0 • e1) + (u0 - ubar) • e1 := by rw [sub_smul]; abel
    rw [heq]; refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, e1_norm_eq_one, mul_one]
  have hcs : s * ‖v - ubar • e1‖ ^ 2 ≤ sq0 + (s / (1 - s)) * (u0 - ubar) ^ 2 := by
    have h1 : ‖v - ubar • e1‖ ^ 2 ≤ (‖v - u0 • e1‖ + |u0 - ubar|) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hquad : 0 ≤ ((1 - s) * ‖v - u0 • e1‖ - s * |u0 - ubar|) ^ 2 := sq_nonneg _
    have h2 : s * (1 - s) * (‖v - u0 • e1‖ + |u0 - ubar|) ^ 2 ≤
        (1 - s) * ‖v - u0 • e1‖ ^ 2 + s * |u0 - ubar| ^ 2 := by nlinarith
    have h3 : s * ‖v - ubar • e1‖ ^ 2 * (1 - s) ≤ (1 - s) * sq0 + s * (u0 - ubar) ^ 2 := by
      have ha : s * (1 - s) * ‖v - ubar • e1‖ ^ 2 ≤ s * (1 - s) * (‖v - u0 • e1‖ + |u0 - ubar|) ^ 2 :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg hs_pos.le h1ms.le)
      rw [sq_abs] at h2
      dsimp [sq0]; linarith
    have h4 := (le_div_iff₀ h1ms).mpr h3
    have h5 : ((1 - s) * sq0 + s * (u0 - ubar) ^ 2) / (1 - s) =
        sq0 + (s / (1 - s)) * (u0 - ubar) ^ 2 := by field_simp [h1ms.ne']
    linarith
  have hu2 : (u0 - ubar) ^ 2 ≤ 1 := by
    have := pow_le_pow_left₀ (abs_nonneg _) hvel 2; rwa [sq_abs, one_pow] at this
  have hshift : r_exp * ‖v - ubar • e1‖ ^ 2 - (r_exp + η) * (s / (1 - s)) ≤ (r_exp + η) * sq0 := by
    have hmul := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ r_exp + η)
    have hs_eq : (r_exp + η) * s = r_exp := by
      dsimp [s]; field_simp [(by positivity : (0 : ℝ) < r_exp + η).ne']
    have hnonneg : 0 ≤ (r_exp + η) * (s / (1 - s)) := by positivity
    nlinarith
  have hexp2 : Real.exp (-((r_exp + η) * sq0)) ≤
      Real.exp ((r_exp + η) * (s / (1 - s))) * Real.exp (-(r_exp * ‖v - ubar • e1‖ ^ 2)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (1 + sq0) * Real.exp (-sq0 / (2 * θ0))
      ≤ (2 + 2 / η) * Real.exp (-((r_exp + η) * sq0)) := hexp1
    _ ≤ (2 + 2 / η) * (Real.exp ((r_exp + η) * (s / (1 - s))) *
          Real.exp (-(r_exp * ‖v - ubar • e1‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hexp2 (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 600000 in
private lemma maxwellian_chain_deriv {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {r_exp δM θmin θmax : ℝ} (hr_pos : 0 < r_exp) (hθmin : 0 < θmin) (hθmax : 0 < θmax)
    (hrmid_gt : r_exp < 1 / (2 * θmax))
    (hball : ∀ W : EulerState, (W - Ubar).norm ≤ δM →
      W.IsPhysical ∧ Ubar.ρ / 2 ≤ W.ρ ∧ W.ρ ≤ 2 * Ubar.ρ ∧
      θmin ≤ W.temp ∧ W.temp ≤ θmax ∧ |W.bulkVel - Ubar.bulkVel| ≤ 1) :
    ∃ CM > 0, ∀ {W : ℝ → EulerState} {t0 dρ dm dE : ℝ},
      (W t0 - Ubar).norm ≤ δM →
      HasDerivAt (fun t => (W t).ρ) dρ t0 →
      HasDerivAt (fun t => (W t).m) dm t0 →
      HasDerivAt (fun t => (W t).E) dE t0 →
      ∀ v : Vel,
        ∃ D : ℝ,
          HasDerivAt (fun t => localMaxwellian (W t) v) D t0 ∧
          |D| ≤ CM * (|dρ| + |dm| + |dE|) *
            Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
  have hρ0 : 0 < Ubar.ρ := hU.1
  let η : ℝ := (1 / (2 * θmax) - r_exp) / 2
  have hη : 0 < η := by dsimp [η]; linarith
  let s : ℝ := r_exp / (r_exp + η)
  let C_shift : ℝ := Real.exp ((r_exp + η) * (s / (1 - s)))
  let C_poly : ℝ := 2 + 2 / η
  have hCpoly_pos : 0 < C_poly := by dsimp [C_poly]; positivity
  have hCshift_pos : 0 < C_shift := Real.exp_pos _
  let ρmin := Ubar.ρ / 2
  have hρmin_pos : 0 < ρmin := by dsimp [ρmin]; positivity
  let ρmax := 2 * Ubar.ρ
  have hρmax_pos : 0 < ρmax := by dsimp [ρmax]; positivity
  let mmax := ρmax * (|Ubar.bulkVel| + 1)
  have hmmax_nn : 0 ≤ mmax := mul_nonneg hρmax_pos.le (by positivity)
  let Emax := (3 * ρmax ^ 2 * θmax + mmax ^ 2) / (2 * ρmin)
  have hEmax_nn : 0 ≤ Emax := div_nonneg (by positivity) (by positivity)
  let Cu : ℝ := 1 / ρmin + mmax / ρmin ^ 2
  have hCu_nn : 0 ≤ Cu := add_nonneg (by positivity) (div_nonneg hmmax_nn (sq_nonneg _))
  let Cθ : ℝ := (2 * Emax + 2 * ρmax + 2 * mmax) / (3 * ρmin ^ 2) +
    6 * ρmax * (2 * ρmax * Emax + mmax ^ 2) / (3 * ρmin ^ 2) ^ 2
  have hCθ_nn : 0 ≤ Cθ := add_nonneg
    (div_nonneg (by linarith [hEmax_nn, hρmax_pos, hmmax_nn]) (by positivity))
    (div_nonneg (mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) hEmax_nn) (sq_nonneg _))) (sq_nonneg _))
  let Amax : ℝ := ρmax / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2)
  have hAmax_nn : 0 ≤ Amax := div_nonneg hρmax_pos.le (Real.rpow_nonneg (by positivity) _)
  let CA : ℝ := 1 / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2) +
    (3 / 2 : ℝ) * ρmax * (2 * Real.pi) / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2) * Cθ
  have hCA_nn : 0 ≤ CA := add_nonneg (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
    (mul_nonneg (div_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)) hCθ_nn)
  let CM : ℝ := (CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) + 1) * C_poly * C_shift
  have hCM : 0 < CM := by
    have h1 : 0 < CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) + 1 := by
      have : 0 ≤ Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) :=
        mul_nonneg hAmax_nn (add_nonneg (div_nonneg hCu_nn hθmin.le) (div_nonneg hCθ_nn (by positivity)))
      linarith
    exact mul_pos (mul_pos h1 hCpoly_pos) hCshift_pos
  refine ⟨CM, hCM, ?_⟩
  intro W t0 dρ dm dE hW hρd hmd hEd v
  obtain ⟨hWphys, hWρlo, hWρhi, hWθlo, hWθhi, hWvel⟩ := hball (W t0) hW
  have hρt0 : 0 < (W t0).ρ := hWphys.1
  have hθt0 : 0 < (W t0).temp := EulerState.temp_pos hWphys
  have h2πθ : 0 < 2 * Real.pi * (W t0).temp := by positivity
  let u0 := (W t0).bulkVel
  let θ0 := (W t0).temp
  let du := (dm * (W t0).ρ - (W t0).m * dρ) / (W t0).ρ ^ 2
  have hud : HasDerivAt (fun t => (W t).bulkVel) du t0 := by
    unfold EulerState.bulkVel; exact hmd.div hρd hρt0.ne'
  let num0 := 2 * (W t0).ρ * (W t0).E - (W t0).m ^ 2
  let dnum := (2 * dρ * (W t0).E + 2 * (W t0).ρ * dE) - 2 * (W t0).m * dm
  let den0 := 3 * (W t0).ρ ^ 2
  let dden := 6 * (W t0).ρ * dρ
  have hnumd : HasDerivAt (fun t => 2 * (W t).ρ * (W t).E - (W t).m ^ 2) dnum t0 := by
    have h2 : HasDerivAt (fun t => 2 * (W t).ρ * (W t).E) (2 * dρ * (W t0).E + 2 * (W t0).ρ * dE) t0 :=
      (hρd.const_mul 2).mul hEd
    have h3 : HasDerivAt (fun t => (W t).m ^ 2) (2 * (W t0).m * dm) t0 := by
      convert hmd.pow 2 using 1; ring
    exact h2.sub h3
  have hdend : HasDerivAt (fun t => 3 * (W t).ρ ^ 2) dden t0 := by
    have h1 : HasDerivAt (fun t => (W t).ρ ^ 2) (2 * (W t0).ρ * dρ) t0 := by
      convert hρd.pow 2 using 1; ring
    convert h1.const_mul 3 using 1; dsimp [dden]; ring
  let dθ := (dnum * den0 - num0 * dden) / den0 ^ 2
  have hθd : HasDerivAt (fun t => (W t).temp) dθ t0 := by
    unfold EulerState.temp; exact hnumd.div hdend (by dsimp [den0]; positivity)
  have h2πθd : HasDerivAt (fun t => 2 * Real.pi * (W t).temp) (2 * Real.pi * dθ) t0 :=
    hθd.const_mul (2 * Real.pi)
  have hpowd : HasDerivAt (fun t => (2 * Real.pi * (W t).temp) ^ (-(3 : ℝ) / 2))
      ((-(3 : ℝ) / 2) * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * dθ)) t0 := by
    convert h2πθd.rpow_const (Or.inl h2πθ.ne') using 1; ring
  let A0 := (W t0).ρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2)
  let dA := dρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2) +
    (W t0).ρ * ((-(3 : ℝ) / 2) * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * dθ))
  have hAd : HasDerivAt (fun t => (W t).ρ * (2 * Real.pi * (W t).temp) ^ (-(3 : ℝ) / 2)) dA t0 :=
    hρd.mul hpowd
  let sq0 := ‖v - u0 • e1‖ ^ 2
  have hsqd : HasDerivAt (fun t => ‖v - (W t).bulkVel • e1‖ ^ 2) (2 * (u0 - v 0) * du) t0 := by
    have heq : (fun t => ‖v - (W t).bulkVel • e1‖ ^ 2) =
        fun t => (v 0 - (W t).bulkVel) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 :=
      funext fun t => vel_sub_smul_e1_norm_sq v ((W t).bulkVel)
    rw [heq]
    have h1 : HasDerivAt (fun t => v 0 - (W t).bulkVel) (-du) t0 := by
      convert (hasDerivAt_const t0 (v 0)).sub hud using 1; ring
    have h2 : HasDerivAt (fun t => (v 0 - (W t).bulkVel) ^ 2) (2 * (v 0 - u0) * (-du)) t0 := by
      convert h1.pow 2 using 1; ring
    convert ((h2.add_const ((v 1) ^ 2)).add_const ((v 2) ^ 2)) using 1; ring
  let dφ := (-(2 * (u0 - v 0) * du) * (2 * θ0) - (-sq0) * (2 * dθ)) / (2 * θ0) ^ 2
  have hφd : HasDerivAt (fun t => -(‖v - (W t).bulkVel • e1‖ ^ 2) / (2 * (W t).temp)) dφ t0 :=
    hsqd.neg.div (hθd.const_mul 2) (by positivity)
  have hexpd : HasDerivAt (fun t => Real.exp (-(‖v - (W t).bulkVel • e1‖ ^ 2) / (2 * (W t).temp)))
      (Real.exp (-sq0 / (2 * θ0)) * dφ) t0 := hφd.exp
  let D := dA * Real.exp (-sq0 / (2 * θ0)) + A0 * (Real.exp (-sq0 / (2 * θ0)) * dφ)
  have hMd : HasDerivAt (fun t => localMaxwellian (W t) v) D t0 := by
    have hev : ∀ᶠ t in 𝓝 t0, 0 < 2 * Real.pi * (W t).temp :=
      h2πθd.continuousAt.eventually (Ioi_mem_nhds h2πθ)
    have hcongr : (fun t => localMaxwellian (W t) v) =ᶠ[𝓝 t0] fun t =>
        ((W t).ρ * (2 * Real.pi * (W t).temp) ^ (-(3 : ℝ) / 2)) *
        Real.exp (-(‖v - (W t).bulkVel • e1‖ ^ 2) / (2 * (W t).temp)) :=
      hev.mono fun t ht => by
        dsimp only
        unfold localMaxwellian
        have hr : (2 * Real.pi * (W t).temp) ^ (-(3 : ℝ) / 2) =
            ((2 * Real.pi * (W t).temp) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg ht.le]
        rw [div_eq_mul_inv, hr]
    exact (hAd.mul hexpd).congr_of_eventuallyEq hcongr
  refine ⟨D, hMd, ?_⟩
  have hm_abs : |(W t0).m| ≤ mmax := by
    have hu_abs : |u0| ≤ |Ubar.bulkVel| + 1 := by
      have := abs_sub_abs_le_abs_sub u0 Ubar.bulkVel; linarith
    have hm_eq : (W t0).m = (W t0).ρ * u0 := by
      dsimp [u0, EulerState.bulkVel]; field_simp [hρt0.ne']
    rw [hm_eq, abs_mul, abs_of_pos hρt0]
    exact mul_le_mul hWρhi hu_abs (abs_nonneg _) hρmax_pos.le
  have hE_abs : |(W t0).E| ≤ Emax := by
    have hE_nn : 0 ≤ (W t0).E := by have h1 := hWphys.2; nlinarith [sq_nonneg (W t0).m]
    rw [abs_of_nonneg hE_nn]
    have hE_eq : (W t0).E = (3 * (W t0).ρ ^ 2 * θ0 + (W t0).m ^ 2) / (2 * (W t0).ρ) := by
      dsimp [θ0, EulerState.temp]; field_simp [hρt0.ne']; ring
    rw [hE_eq]
    have hnum_le : 3 * (W t0).ρ ^ 2 * θ0 + (W t0).m ^ 2 ≤ 3 * ρmax ^ 2 * θmax + mmax ^ 2 := by
      have h1 : (W t0).ρ ^ 2 ≤ ρmax ^ 2 := pow_le_pow_left₀ hρt0.le hWρhi 2
      have h2 : (W t0).m ^ 2 ≤ mmax ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
      have h3 : (W t0).ρ ^ 2 * θ0 ≤ ρmax ^ 2 * θmax :=
        mul_le_mul h1 hWθhi hθt0.le (sq_nonneg _)
      linarith
    have hden_ge : 2 * ρmin ≤ 2 * (W t0).ρ := by dsimp [ρmin]; linarith
    exact (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
  have hdu_bd : |du| ≤ Cu * (|dρ| + |dm| + |dE|) := by
    dsimp [du]
    rw [abs_div, abs_of_pos (sq_pos_of_pos hρt0)]
    have h1 : |dm * (W t0).ρ - (W t0).m * dρ| ≤ |dm| * (W t0).ρ + |(W t0).m| * |dρ| := by
      calc |dm * (W t0).ρ - (W t0).m * dρ|
          ≤ |dm * (W t0).ρ| + |(W t0).m * dρ| := abs_sub _ _
        _ = |dm| * (W t0).ρ + |(W t0).m| * |dρ| := by rw [abs_mul, abs_mul, abs_of_pos hρt0]
    have hdiv : (|dm| * (W t0).ρ + |(W t0).m| * |dρ|) / (W t0).ρ ^ 2 =
        |dm| / (W t0).ρ + |(W t0).m| / (W t0).ρ ^ 2 * |dρ| := by field_simp [hρt0.ne']
    have h2 : |dm| / (W t0).ρ ≤ (1 / ρmin) * |dm| := by
      rw [one_div, ← div_eq_inv_mul]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hρmin_pos hWρlo
    have h3 : |(W t0).m| / (W t0).ρ ^ 2 ≤ mmax / ρmin ^ 2 :=
      (div_le_div_of_nonneg_right hm_abs (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hmmax_nn (sq_pos_of_pos hρmin_pos)
          (pow_le_pow_left₀ hρmin_pos.le hWρlo 2))
    have h4 := div_le_div_of_nonneg_right h1 (sq_nonneg (W t0).ρ)
    rw [hdiv] at h4
    have h5 : |(W t0).m| / (W t0).ρ ^ 2 * |dρ| ≤ mmax / ρmin ^ 2 * |dρ| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    have hCu1 : (0 : ℝ) ≤ 1 / ρmin := by positivity
    have hCu2 : (0 : ℝ) ≤ mmax / ρmin ^ 2 := div_nonneg hmmax_nn (sq_nonneg _)
    change _ ≤ (1 / ρmin + mmax / ρmin ^ 2) * (|dρ| + |dm| + |dE|)
    nlinarith [abs_nonneg dρ, abs_nonneg dm, abs_nonneg dE]
  have hdθ_bd : |dθ| ≤ Cθ * (|dρ| + |dm| + |dE|) := by
    have hden_ge : 3 * ρmin ^ 2 ≤ den0 := by
      change 3 * ρmin ^ 2 ≤ 3 * (W t0).ρ ^ 2
      have := pow_le_pow_left₀ hρmin_pos.le hWρlo 2; linarith
    have hden_pos : 0 < 3 * ρmin ^ 2 := by positivity
    have hden0_pos : 0 < den0 := lt_of_lt_of_le hden_pos hden_ge
    have hdnum_bd : |dnum| ≤ (2 * Emax + 2 * ρmax + 2 * mmax) * (|dρ| + |dm| + |dE|) := by
      have h1 : |2 * dρ * (W t0).E + 2 * (W t0).ρ * dE - 2 * (W t0).m * dm| ≤
          2 * |dρ| * |(W t0).E| + 2 * (W t0).ρ * |dE| + 2 * |(W t0).m| * |dm| := by
        calc |2 * dρ * (W t0).E + 2 * (W t0).ρ * dE - 2 * (W t0).m * dm|
            ≤ |2 * dρ * (W t0).E + 2 * (W t0).ρ * dE| + |2 * (W t0).m * dm| := abs_sub _ _
          _ ≤ (|2 * dρ * (W t0).E| + |2 * (W t0).ρ * dE|) + |2 * (W t0).m * dm| :=
              add_le_add (abs_add_le _ _) le_rfl
          _ = 2 * |dρ| * |(W t0).E| + 2 * (W t0).ρ * |dE| + 2 * |(W t0).m| * |dm| := by
              simp [abs_mul, abs_of_pos hρt0]
      change |2 * dρ * (W t0).E + 2 * (W t0).ρ * dE - 2 * (W t0).m * dm| ≤ _
      have ha : 2 * |dρ| * |(W t0).E| ≤ 2 * Emax * |dρ| := by
        have := mul_le_mul_of_nonneg_left hE_abs (mul_nonneg zero_le_two (abs_nonneg dρ)); linarith
      have hb : 2 * (W t0).ρ * |dE| ≤ 2 * ρmax * |dE| := by
        have := mul_le_mul_of_nonneg_right (show 2 * (W t0).ρ ≤ 2 * ρmax by linarith) (abs_nonneg dE); linarith
      have hc : 2 * |(W t0).m| * |dm| ≤ 2 * mmax * |dm| := by
        have := mul_le_mul_of_nonneg_right (show 2 * |(W t0).m| ≤ 2 * mmax by linarith) (abs_nonneg dm); linarith
      have ha1 : 2 * Emax * |dρ| ≤ (2 * Emax + 2 * ρmax + 2 * mmax) * |dρ| :=
        mul_le_mul_of_nonneg_right (by linarith [hρmax_pos, hmmax_nn]) (abs_nonneg _)
      have hb1 : 2 * ρmax * |dE| ≤ (2 * Emax + 2 * ρmax + 2 * mmax) * |dE| :=
        mul_le_mul_of_nonneg_right (by linarith [hEmax_nn, hmmax_nn]) (abs_nonneg _)
      have hc1 : 2 * mmax * |dm| ≤ (2 * Emax + 2 * ρmax + 2 * mmax) * |dm| :=
        mul_le_mul_of_nonneg_right (by linarith [hEmax_nn, hρmax_pos]) (abs_nonneg _)
      linarith
    have hnum0_bd : |num0| ≤ 2 * ρmax * Emax + mmax ^ 2 := by
      change |2 * (W t0).ρ * (W t0).E - (W t0).m ^ 2| ≤ _
      calc |2 * (W t0).ρ * (W t0).E - (W t0).m ^ 2|
          ≤ |2 * (W t0).ρ * (W t0).E| + |(W t0).m ^ 2| := abs_sub _ _
        _ = 2 * (W t0).ρ * |(W t0).E| + |(W t0).m| ^ 2 := by simp [abs_mul, abs_of_pos hρt0]
        _ ≤ 2 * ρmax * Emax + mmax ^ 2 := by
            have h1 := mul_le_mul hWρhi hE_abs (abs_nonneg _) hρmax_pos.le
            have h2 := pow_le_pow_left₀ (abs_nonneg _) hm_abs 2
            linarith
    have hdden_bd : |dden| ≤ 6 * ρmax * (|dρ| + |dm| + |dE|) := by
      change |6 * (W t0).ρ * dρ| ≤ _
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hρt0]
      nlinarith [hWρhi, abs_nonneg dρ, abs_nonneg dm, abs_nonneg dE]
    change |(dnum * den0 - num0 * dden) / den0 ^ 2| ≤ _
    rw [abs_div, abs_of_pos (sq_pos_of_pos hden0_pos)]
    have hsplit : |dnum * den0 - num0 * dden| / den0 ^ 2 ≤
        |dnum| / den0 + |num0| * |dden| / den0 ^ 2 := by
      have h1 : |dnum * den0 - num0 * dden| ≤ |dnum| * den0 + |num0| * |dden| := by
        calc |dnum * den0 - num0 * dden|
            ≤ |dnum * den0| + |num0 * dden| := abs_sub _ _
          _ = |dnum| * den0 + |num0| * |dden| := by
              rw [abs_mul dnum den0, abs_mul num0 dden, abs_of_pos hden0_pos]
      have h2 := div_le_div_of_nonneg_right h1 (sq_nonneg den0)
      have h3 : (|dnum| * den0 + |num0| * |dden|) / den0 ^ 2 =
          |dnum| / den0 + |num0| * |dden| / den0 ^ 2 := by field_simp [hden0_pos.ne']
      linarith
    have hterm1 : |dnum| / den0 ≤
        ((2 * Emax + 2 * ρmax + 2 * mmax) / (3 * ρmin ^ 2)) * (|dρ| + |dm| + |dE|) := by
      calc |dnum| / den0 ≤ |dnum| / (3 * ρmin ^ 2) :=
            div_le_div_of_nonneg_left (abs_nonneg _) hden_pos hden_ge
        _ ≤ _ := by rw [← mul_div_right_comm]; exact div_le_div_of_nonneg_right hdnum_bd hden_pos.le
    have hterm2 : |num0| * |dden| / den0 ^ 2 ≤
        (6 * ρmax * (2 * ρmax * Emax + mmax ^ 2) / (3 * ρmin ^ 2) ^ 2) * (|dρ| + |dm| + |dE|) := by
      have hprod : |num0| * |dden| ≤
          (2 * ρmax * Emax + mmax ^ 2) * (6 * ρmax * (|dρ| + |dm| + |dE|)) :=
        mul_le_mul hnum0_bd hdden_bd (abs_nonneg _) (by positivity)
      calc |num0| * |dden| / den0 ^ 2
          ≤ |num0| * |dden| / (3 * ρmin ^ 2) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
              (sq_pos_of_pos hden_pos) (pow_le_pow_left₀ hden_pos.le hden_ge 2)
        _ ≤ _ := by
            have := div_le_div_of_nonneg_right hprod (sq_nonneg (3 * ρmin ^ 2))
            linarith [show (2 * ρmax * Emax + mmax ^ 2) * (6 * ρmax * (|dρ| + |dm| + |dE|)) / (3 * ρmin ^ 2) ^ 2 =
              6 * ρmax * (2 * ρmax * Emax + mmax ^ 2) / (3 * ρmin ^ 2) ^ 2 * (|dρ| + |dm| + |dE|) by ring]
    change _ ≤ ((2 * Emax + 2 * ρmax + 2 * mmax) / (3 * ρmin ^ 2) +
      6 * ρmax * (2 * ρmax * Emax + mmax ^ 2) / (3 * ρmin ^ 2) ^ 2) * (|dρ| + |dm| + |dE|)
    linarith
  have hA0_le : 0 ≤ A0 ∧ A0 ≤ Amax := by
    refine ⟨mul_nonneg hρt0.le (Real.rpow_nonneg h2πθ.le _), ?_⟩
    change (W t0).ρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2) ≤ ρmax / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2)
    rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h2πθ.le, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hWρhi (Real.rpow_nonneg h2πθ.le _)).trans
      (div_le_div_of_nonneg_left hρmax_pos.le
        (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hWθlo (by positivity)) (by norm_num)))
  have hdA_bd : |dA| ≤ CA * (|dρ| + |dm| + |dE|) := by
    have hp1 : (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2) ≤ 1 / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2) := by
      rw [show (-(3 : ℝ) / 2) = -((3 : ℝ) / 2) by ring, Real.rpow_neg h2πθ.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hWθlo (by positivity)) (by norm_num))
    have hp2 : (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) ≤ 1 / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2) := by
      rw [show (-(3 : ℝ) / 2 - 1 : ℝ) = -((5 : ℝ) / 2) by ring, Real.rpow_neg h2πθ.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
        (Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hWθlo (by positivity)) (by norm_num))
    have htri := abs_add_le (dρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2))
      ((W t0).ρ * (-(3 : ℝ) / 2 * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * dθ)))
    have h1 : |dρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2)| ≤
        (1 / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2)) * (|dρ| + |dm| + |dE|) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h2πθ _)]
      have ha := mul_le_mul_of_nonneg_left hp1 (abs_nonneg dρ)
      have hb : (0 : ℝ) ≤ 1 / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2) :=
        div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)
      nlinarith [abs_nonneg dm, abs_nonneg dE]
    have h2 : |(W t0).ρ * (-(3 : ℝ) / 2 * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * dθ))| ≤
        ((3 / 2 : ℝ) * ρmax * (2 * Real.pi) / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2) * Cθ) *
          (|dρ| + |dm| + |dE|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hρt0,
        show |-(3 : ℝ) / 2| = 3 / 2 by norm_num,
        abs_of_pos (Real.rpow_pos_of_pos h2πθ _), abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      have hstep1 : 2 * Real.pi * |dθ| ≤ 2 * Real.pi * (Cθ * (|dρ| + |dm| + |dE|)) :=
        mul_le_mul_of_nonneg_left hdθ_bd (by positivity)
      have hstep2 : (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * |dθ|) ≤
          (1 / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2)) * (2 * Real.pi * (Cθ * (|dρ| + |dm| + |dE|))) :=
        mul_le_mul hp2 hstep1 (by positivity) (div_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _))
      have hstep3 : (W t0).ρ * (3 / 2 * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * |dθ|)) ≤
          ρmax * (3 / 2 * (1 / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2)) *
            (2 * Real.pi * (Cθ * (|dρ| + |dm| + |dE|)))) := by
        have hmul := mul_le_mul hWρhi (mul_le_mul_of_nonneg_left hstep2 (by norm_num : (0 : ℝ) ≤ 3 / 2))
          (mul_nonneg (by norm_num) (mul_nonneg (Real.rpow_nonneg h2πθ.le _) (by positivity))) hρmax_pos.le
        linarith
      linarith [show ρmax * (3 / 2 * (1 / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2)) *
          (2 * Real.pi * (Cθ * (|dρ| + |dm| + |dE|)))) =
        (3 / 2 : ℝ) * ρmax * (2 * Real.pi) / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2) * Cθ *
          (|dρ| + |dm| + |dE|) by ring]
    change |dρ * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2) +
      (W t0).ρ * (-(3 : ℝ) / 2 * (2 * Real.pi * θ0) ^ (-(3 : ℝ) / 2 - 1) * (2 * Real.pi * dθ))| ≤
      (1 / (2 * Real.pi * θmin) ^ ((3 : ℝ) / 2) +
        (3 / 2 : ℝ) * ρmax * (2 * Real.pi) / (2 * Real.pi * θmin) ^ ((5 : ℝ) / 2) * Cθ) *
        (|dρ| + |dm| + |dE|)
    linarith
  have hφ_bd : |dφ| ≤ (Cu / θmin + Cθ / (2 * θmin ^ 2)) * (|dρ| + |dm| + |dE|) * (1 + sq0) := by
    have hφ_eq : dφ = (v 0 - u0) * du / θ0 + sq0 * dθ / (2 * θ0 ^ 2) := by
      dsimp [dφ]; field_simp [hθt0.ne']; ring
    rw [hφ_eq]
    have hv0_le : |v 0 - u0| ≤ 1 + sq0 := by
      have h1 : (v 0 - u0) ^ 2 ≤ sq0 := by
        dsimp [sq0]; rw [vel_sub_smul_e1_norm_sq]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
      nlinarith [sq_nonneg (|v 0 - u0| - 1), sq_abs (v 0 - u0)]
    have h1 : |(v 0 - u0) * du / θ0| ≤ (Cu / θmin) * (|dρ| + |dm| + |dE|) * (1 + sq0) := by
      rw [abs_div, abs_mul, abs_of_pos hθt0]
      have ha : |v 0 - u0| * |du| ≤ (1 + sq0) * (Cu * (|dρ| + |dm| + |dE|)) :=
        mul_le_mul hv0_le hdu_bd (abs_nonneg _) (add_nonneg zero_le_one (sq_nonneg _))
      calc |v 0 - u0| * |du| / θ0
          ≤ (1 + sq0) * (Cu * (|dρ| + |dm| + |dE|)) / θmin :=
            (div_le_div_of_nonneg_right ha hθt0.le).trans
              (div_le_div_of_nonneg_left
                (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (mul_nonneg hCu_nn (by positivity)))
                hθmin hWθlo)
        _ = _ := by ring
    have h2 : |sq0 * dθ / (2 * θ0 ^ 2)| ≤ (Cθ / (2 * θmin ^ 2)) * (|dρ| + |dm| + |dE|) * (1 + sq0) := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (by positivity : 0 < 2 * θ0 ^ 2)]
      have ha : sq0 * |dθ| ≤ (1 + sq0) * (Cθ * (|dρ| + |dm| + |dE|)) :=
        mul_le_mul (by linarith : sq0 ≤ 1 + sq0) hdθ_bd (abs_nonneg _) (add_nonneg zero_le_one (sq_nonneg _))
      have hden : 2 * θmin ^ 2 ≤ 2 * θ0 ^ 2 := by nlinarith [pow_le_pow_left₀ hθmin.le hWθlo 2]
      calc sq0 * |dθ| / (2 * θ0 ^ 2)
          ≤ (1 + sq0) * (Cθ * (|dρ| + |dm| + |dE|)) / (2 * θmin ^ 2) :=
            (div_le_div_of_nonneg_right ha (by positivity)).trans
              (div_le_div_of_nonneg_left
                (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (mul_nonneg hCθ_nn (by positivity)))
                (by positivity) hden)
        _ = _ := by ring
    calc |(v 0 - u0) * du / θ0 + sq0 * dθ / (2 * θ0 ^ 2)|
        ≤ |(v 0 - u0) * du / θ0| + |sq0 * dθ / (2 * θ0 ^ 2)| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hgauss : (1 + sq0) * Real.exp (-sq0 / (2 * θ0)) ≤
      C_poly * C_shift * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) :=
    gaussian_poly_shift_absorb hr_pos hθt0 hWθhi hrmid_gt hWvel v
  have hD_le : |D| ≤ (CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2))) *
      (|dρ| + |dm| + |dE|) * ((1 + sq0) * Real.exp (-sq0 / (2 * θ0))) := by
    dsimp [D]
    have htri := abs_add_le (dA * Real.exp (-sq0 / (2 * θ0)))
      (A0 * (Real.exp (-sq0 / (2 * θ0)) * dφ))
    rw [abs_mul dA, abs_mul A0, abs_mul (Real.exp _), abs_of_pos (Real.exp_pos _),
      abs_of_nonneg hA0_le.1] at htri
    have h1 : |dA| * Real.exp (-sq0 / (2 * θ0)) ≤
        CA * (|dρ| + |dm| + |dE|) * ((1 + sq0) * Real.exp (-sq0 / (2 * θ0))) := by
      have hle1 : |dA| ≤ CA * (|dρ| + |dm| + |dE|) * (1 + sq0) :=
        hdA_bd.trans (le_mul_of_one_le_right (mul_nonneg hCA_nn (by positivity)) (by linarith [sq_nonneg ‖v - u0 • e1‖]))
      calc |dA| * Real.exp (-sq0 / (2 * θ0))
          ≤ (CA * (|dρ| + |dm| + |dE|) * (1 + sq0)) * Real.exp (-sq0 / (2 * θ0)) :=
            mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
        _ = _ := by ring
    have h2 : A0 * (Real.exp (-sq0 / (2 * θ0)) * |dφ|) ≤
        Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) * (|dρ| + |dm| + |dE|) *
          ((1 + sq0) * Real.exp (-sq0 / (2 * θ0))) := by
      have ha := mul_le_mul hA0_le.2 hφ_bd (abs_nonneg _) hAmax_nn
      have hb := mul_le_mul_of_nonneg_right ha (Real.exp_pos (-sq0 / (2 * θ0))).le
      linarith
    linarith
  have hD_le2 : |D| ≤ (CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) + 1) *
      (|dρ| + |dm| + |dE|) * ((1 + sq0) * Real.exp (-sq0 / (2 * θ0))) := by
    have hnn : 0 ≤ (|dρ| + |dm| + |dE|) * ((1 + sq0) * Real.exp (-sq0 / (2 * θ0))) :=
      mul_nonneg (by positivity) (mul_nonneg (add_nonneg zero_le_one (sq_nonneg _)) (Real.exp_pos _).le)
    linarith
  have hcoeff_nn : 0 ≤ (CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) + 1) * (|dρ| + |dm| + |dE|) :=
    mul_nonneg (by
      have : 0 ≤ Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) :=
        mul_nonneg hAmax_nn (add_nonneg (div_nonneg hCu_nn hθmin.le) (div_nonneg hCθ_nn (by positivity)))
      linarith) (by positivity)
  calc |D|
      ≤ (CA + Amax * (Cu / θmin + Cθ / (2 * θmin ^ 2)) + 1) * (|dρ| + |dm| + |dE|) *
          (C_poly * C_shift * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))) :=
        hD_le2.trans (mul_le_mul_of_nonneg_left hgauss hcoeff_nn)
    _ = CM * (|dρ| + |dm| + |dE|) * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
        dsimp [CM]; ring

/-- Uniform pointwise exponential Lipschitz, `weightQ`, `H_{3ϱ/2}`, and derivative bounds for
`localMaxwellian` on a small convex ball around `Ubar`. -/
theorem maxwellian_small_bounds {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {ϱ β : ℝ} (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp))) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    ∃ δM > 0, ∃ CM > 0,
      (∀ U V : EulerState, (U - Ubar).norm ≤ δM → (V - Ubar).norm ≤ δM →
        U.IsPhysical ∧
        (∀ v : Vel, 0 ≤ localMaxwellian U v) ∧
        IsTransverselyEven (localMaxwellian U) ∧
        (∀ v : Vel, weightQ q Ubar.bulkVel v * |localMaxwellian U v - localMaxwellian V v| ≤
          CM * (U - V).norm) ∧
        Integrable (fun v : Vel => Real.exp (3 * ϱ * ‖v‖ ^ 2) *
          (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v) ∧
        normHbeta μ (3 * ϱ / 2) (fun v => localMaxwellian U v - localMaxwellian V v) ≤
          CM * (U - V).norm) ∧
      (∀ (U0 : ℝ → EulerState) (x dρ dm dE : ℝ),
        (U0 x - Ubar).norm ≤ δM →
        HasDerivAt (fun y => (U0 y).ρ) dρ x →
        HasDerivAt (fun y => (U0 y).m) dm x →
        HasDerivAt (fun y => (U0 y).E) dE x →
        ∀ v : Vel,
          DifferentiableAt ℝ (fun y => localMaxwellian (U0 y) v) x ∧
          weightQ q Ubar.bulkVel v * |deriv (fun y => localMaxwellian (U0 y) v) x| ≤
            CM * (|dρ| + |dm| + |dE|)) := by
  intro μ q
  have hθ0 : 0 < Ubar.temp := EulerState.temp_pos hU
  let r0 : ℝ := max q (1 / (4 * Ubar.temp) + 3 * ϱ / 2)
  have hr0_lt : r0 < 1 / (2 * Ubar.temp) := by
    have hq_lt : q < 1 / (2 * Ubar.temp) := by
      have h1 : β < 1 / (4 * Ubar.temp) := lt_of_lt_of_le hβ2 (min_le_right _ _)
      have h2 : 1 / (4 * Ubar.temp) + 1 / (4 * Ubar.temp) = 1 / (2 * Ubar.temp) := by
        field_simp [hθ0.ne']; ring
      dsimp [q]; linarith
    have h3_lt : 1 / (4 * Ubar.temp) + 3 * ϱ / 2 < 1 / (2 * Ubar.temp) := by
      have h2 : 1 / (4 * Ubar.temp) + 1 / (4 * Ubar.temp) = 1 / (2 * Ubar.temp) := by
        field_simp [hθ0.ne']; ring
      linarith
    exact max_lt hq_lt h3_lt
  let r_exp : ℝ := (r0 + 1 / (2 * Ubar.temp)) / 2
  have hr_pos : 0 < r_exp := by
    have h1 : 0 < q := by dsimp [q]; positivity
    have h2 : q ≤ r0 := le_max_left _ _
    dsimp [r_exp]; linarith
  have hr_gt_q : q ≤ r_exp := by
    have : q ≤ r0 := le_max_left _ _
    dsimp [r_exp]; linarith
  have hr_gt_H : 1 / (4 * Ubar.temp) + 3 * ϱ / 2 < r_exp := by
    have : 1 / (4 * Ubar.temp) + 3 * ϱ / 2 ≤ r0 := le_max_right _ _
    dsimp [r_exp]; linarith
  have hr_lt : r_exp < 1 / (2 * Ubar.temp) := by dsimp [r_exp]; linarith
  obtain ⟨δM, hδM, θmin, hθmin, θmax, hθmax, _, _, hθmax_inv, hball⟩ :=
    euler_ball_controls hU hr_pos hr_lt
  have hrmid_gt : r_exp < 1 / (2 * θmax) := by rw [hθmax_inv]; linarith
  obtain ⟨C1, hC1, hchain⟩ := maxwellian_chain_deriv hU hr_pos hθmin hθmax hrmid_gt hball
  -- Gaussian integral constant for H_{3ϱ/2} norm
  let αH : ℝ := 2 * r_exp - 1 / (2 * Ubar.temp) - 3 * ϱ
  have hαH_pos : 0 < αH := by
    have h2 : 2 * (1 / (4 * Ubar.temp)) = 1 / (2 * Ubar.temp) := by field_simp [hθ0.ne']; ring
    dsimp [αH]; linarith
  -- Split 2 r_exp |v - ubar e1|^2 - (1/(2 θbar)) |v - ubar e1|^2 - 3 ϱ |v|^2:
  -- Wait: 2 r_exp - 1/(2 θbar) = 3 ϱ + αH > 3 ϱ.
  -- Using |v|^2 ≤ (1 + ε1) |v - ubar e1|^2 + (1 + 1/ε1) ubar^2 with ε1 = αH / (6 ϱ):
  let ε1 : ℝ := αH / (6 * ϱ)
  have hε1_pos : 0 < ε1 := by positivity
  let αG : ℝ := αH / 2
  have hαG_pos : 0 < αG := by positivity
  let C_uH : ℝ := Real.exp (3 * ϱ * (1 + 1 / ε1) * Ubar.bulkVel ^ 2)
  have hgauss_int : Integrable (fun v : Vel => Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2))) := by
    have h0 : Integrable (fun w : Vel => Real.exp (-αG * ‖w‖ ^ 2)) := by
      by_contra hn
      have hval := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := Vel) hαG_pos
      rw [integral_undef hn] at hval
      have hpos : 0 < (Real.pi / αG) ^ ((Module.finrank ℝ Vel : ℕ) / 2 : ℝ) :=
        Real.rpow_pos_of_pos (div_pos Real.pi_pos hαG_pos) _
      linarith
    have h1 := h0.comp_sub_right (Ubar.bulkVel • e1)
    exact h1.congr (Filter.Eventually.of_forall fun v => by congr 1; ring)
  let A_μ : ℝ := Ubar.ρ / (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2)
  have hAμ_pos : 0 < A_μ := div_pos hU.1 (Real.rpow_pos_of_pos (by positivity) _)
  let IG : ℝ := ∫ v : Vel, Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2))
  have hIG_nn : 0 ≤ IG := integral_nonneg fun _ => (Real.exp_pos _).le
  let CH : ℝ := C1 * Real.sqrt (C_uH / A_μ * IG)
  let CM : ℝ := max C1 (CH + 1)
  have hCM : 0 < CM := lt_of_lt_of_le hC1 (le_max_left _ _)
  refine ⟨δM, hδM, CM, hCM, ?_, ?_⟩
  · intro U V hUball hVball
    have hUphys : U.IsPhysical := (hball U hUball).1
    have hUnn : ∀ v : Vel, 0 ≤ localMaxwellian U v := fun v => by
      unfold localMaxwellian
      have hρU : 0 < U.ρ := hUphys.1
      have hθU : 0 < U.temp := EulerState.temp_pos hUphys
      positivity
    -- Straight-line MVT from U to V
    have hpt : ∀ v : Vel, |localMaxwellian U v - localMaxwellian V v| ≤
        C1 * (U - V).norm * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
      intro v
      let W : ℝ → EulerState := fun t =>
        ⟨(1 - t) * V.ρ + t * U.ρ, (1 - t) * V.m + t * U.m, (1 - t) * V.E + t * U.E⟩
      let f : ℝ → ℝ := fun t => localMaxwellian (W t) v
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, (W t - Ubar).norm ≤ δM := by
        intro t ht
        have ht0 : 0 ≤ t := ht.1
        have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have hcomp : ∀ (a b c : ℝ), |((1 - t) * a + t * b) - c| ≤
            (1 - t) * |a - c| + t * |b - c| := fun a b c => by
          have heq : (1 - t) * a + t * b - c = (1 - t) * (a - c) + t * (b - c) := by ring
          rw [heq]
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0])
        have hUb : |U.ρ - Ubar.ρ| + |U.m - Ubar.m| + |U.E - Ubar.E| ≤ δM := hUball
        have hVb : |V.ρ - Ubar.ρ| + |V.m - Ubar.m| + |V.E - Ubar.E| ≤ δM := hVball
        change |(1 - t) * V.ρ + t * U.ρ - Ubar.ρ| +
          |(1 - t) * V.m + t * U.m - Ubar.m| + |(1 - t) * V.E + t * U.E - Ubar.E| ≤ δM
        have h1 := hcomp V.ρ U.ρ Ubar.ρ
        have h2 := hcomp V.m U.m Ubar.m
        have h3 := hcomp V.E U.E Ubar.E
        nlinarith
      have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ∃ D : ℝ, HasDerivAt f D t ∧
            |D| ≤ C1 * (U - V).norm * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
        intro t ht
        have hρd : HasDerivAt (fun s => (W s).ρ) (U.ρ - V.ρ) t := by
          dsimp [W]
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * V.ρ + s * U.ρ)
              ((0 - 1) * V.ρ + 1 * U.ρ) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const V.ρ).add
              ((hasDerivAt_id t).mul_const U.ρ)
          convert h1 using 1; ring
        have hmd : HasDerivAt (fun s => (W s).m) (U.m - V.m) t := by
          dsimp [W]
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * V.m + s * U.m)
              ((0 - 1) * V.m + 1 * U.m) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const V.m).add
              ((hasDerivAt_id t).mul_const U.m)
          convert h1 using 1; ring
        have hEd : HasDerivAt (fun s => (W s).E) (U.E - V.E) t := by
          dsimp [W]
          have h1 : HasDerivAt (fun s : ℝ => (1 - s) * V.E + s * U.E)
              ((0 - 1) * V.E + 1 * U.E) t :=
            (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).mul_const V.E).add
              ((hasDerivAt_id t).mul_const U.E)
          convert h1 using 1; ring
        exact hchain (hseg t ht) hρd hmd hEd v
      let Mv : ℝ := C1 * (U - V).norm * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))
      have hmvt : ‖f 1 - f 0‖ ≤ Mv * ‖(1 : ℝ) - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f)
          (f' := fun t => deriv f t) (s := Set.Icc 0 1) (C := Mv) ?_ ?_ (convex_Icc 0 1)
          ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        · intro t ht
          obtain ⟨D, hD, _⟩ := hderiv t ht
          rw [hD.deriv]; exact hD.hasDerivWithinAt
        · intro t ht
          obtain ⟨D, hD, hDb⟩ := hderiv t ht
          rw [hD.deriv, Real.norm_eq_abs]; exact hDb
      have hf1 : f 1 = localMaxwellian U v := by
        dsimp [f, W]; congr 1; ext <;> simp
      have hf0 : f 0 = localMaxwellian V v := by
        dsimp [f, W]; congr 1; ext <;> simp
      rw [hf1, hf0, Real.norm_eq_abs, sub_zero, Real.norm_eq_abs, abs_one, mul_one] at hmvt
      exact hmvt
    have hq_bd : ∀ v : Vel, weightQ q Ubar.bulkVel v * |localMaxwellian U v - localMaxwellian V v| ≤
        CM * (U - V).norm := fun v => by
      have h1 := mul_le_mul_of_nonneg_left (hpt v) (Real.exp_pos (q * ‖v - Ubar.bulkVel • e1‖ ^ 2)).le
      unfold weightQ
      have hexp : Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
          Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) ≤ 1 := by
        rw [← Real.exp_add]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v - Ubar.bulkVel • e1‖])
      have h2 : Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
          (C1 * (U - V).norm * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))) ≤
          C1 * (U - V).norm := by
        calc Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
              (C1 * (U - V).norm * Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)))
            = C1 * (U - V).norm * (Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
                Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))) := by ring
          _ ≤ C1 * (U - V).norm * 1 :=
              mul_le_mul_of_nonneg_left hexp (mul_nonneg hC1.le (eulerState_norm_nonneg _))
          _ = C1 * (U - V).norm := mul_one _
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (eulerState_norm_nonneg _))
    have hdom : ∀ v : Vel,
        Real.exp (3 * ϱ * ‖v‖ ^ 2) * (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v ≤
        (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) *
          Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := fun v => by
      have hμ_pos : 0 < μ v := localMaxwellian_pos hU v
      have hsq : (localMaxwellian U v - localMaxwellian V v) ^ 2 ≤
          C1 ^ 2 * (U - V).norm ^ 2 * Real.exp (-(2 * r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (hpt v) 2
        rw [sq_abs, mul_pow, mul_pow, ← Real.exp_natCast_mul] at h1
        have he : ((2 : ℕ) : ℝ) * -(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2) =
            -(2 * r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2) := by push_cast; ring
        rwa [he] at h1
      have hv_split : ‖v‖ ^ 2 ≤ (1 + ε1) * ‖v - Ubar.bulkVel • e1‖ ^ 2 +
          (1 + 1 / ε1) * Ubar.bulkVel ^ 2 := by
        have htri : ‖v‖ ≤ ‖v - Ubar.bulkVel • e1‖ + |Ubar.bulkVel| := by
          have heq : v = (v - Ubar.bulkVel • e1) + Ubar.bulkVel • e1 := by abel
          conv_lhs => rw [heq]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_eq_abs, e1_norm_eq_one, mul_one]
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hcs : 2 * ‖v - Ubar.bulkVel • e1‖ * |Ubar.bulkVel| ≤
            ε1 * ‖v - Ubar.bulkVel • e1‖ ^ 2 + (1 / ε1) * Ubar.bulkVel ^ 2 := by
          have h0 : 0 ≤ (Real.sqrt ε1 * ‖v - Ubar.bulkVel • e1‖ -
              (Real.sqrt ε1)⁻¹ * |Ubar.bulkVel|) ^ 2 := sq_nonneg _
          have hs2 : Real.sqrt ε1 ^ 2 = ε1 := Real.sq_sqrt hε1_pos.le
          have hsi : (Real.sqrt ε1)⁻¹ ^ 2 = 1 / ε1 := by rw [inv_pow, hs2, one_div]
          have hmul : Real.sqrt ε1 * (Real.sqrt ε1)⁻¹ = 1 :=
            mul_inv_cancel₀ (Real.sqrt_pos.mpr hε1_pos).ne'
          nlinarith [sq_abs Ubar.bulkVel]
        nlinarith [sq_abs Ubar.bulkVel]
      have hexp_comb : Real.exp (3 * ϱ * ‖v‖ ^ 2) *
          Real.exp (-(2 * r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) /
          Real.exp (-(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp)) ≤
          C_uH * Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2)) := by
        dsimp [C_uH]
        rw [← Real.exp_add, ← Real.exp_sub, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have h3ϱε : 3 * ϱ * ε1 = αG := by dsimp [ε1, αG]; field_simp [hϱ.ne']; ring
        have hmul := mul_le_mul_of_nonneg_left hv_split (show 0 ≤ 3 * ϱ by positivity)
        have hdiff : 3 * ϱ * (1 + ε1) - 2 * r_exp + 1 / (2 * Ubar.temp) = -αG := by
          dsimp [αH, αG] at h3ϱε ⊢; linarith
        have hdiv : -(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp) =
            -(1 / (2 * Ubar.temp)) * ‖v - Ubar.bulkVel • e1‖ ^ 2 := by ring
        rw [hdiv]
        nlinarith [sq_nonneg ‖v - Ubar.bulkVel • e1‖]
      have hμ_eq : μ v = A_μ * Real.exp (-(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp)) := rfl
      rw [hμ_eq]
      calc Real.exp (3 * ϱ * ‖v‖ ^ 2) * (localMaxwellian U v - localMaxwellian V v) ^ 2 /
            (A_μ * Real.exp (-(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp)))
          ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) *
              (C1 ^ 2 * (U - V).norm ^ 2 * Real.exp (-(2 * r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))) /
            (A_μ * Real.exp (-(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp))) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le)
              (mul_nonneg hAμ_pos.le (Real.exp_pos _).le)
        _ = (C1 ^ 2 * (U - V).norm ^ 2 / A_μ) *
              (Real.exp (3 * ϱ * ‖v‖ ^ 2) * Real.exp (-(2 * r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) /
                Real.exp (-(‖v - Ubar.bulkVel • e1‖ ^ 2) / (2 * Ubar.temp))) := by ring
        _ ≤ (C1 ^ 2 * (U - V).norm ^ 2 / A_μ) *
              (C_uH * Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hexp_comb (by positivity)
        _ = _ := by ring
    have hH_meas : Measurable (fun v : Vel => Real.exp (3 * ϱ * ‖v‖ ^ 2) *
        (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v) := by
      unfold μ localMaxwellian; fun_prop
    have hH_int : Integrable (fun v : Vel => Real.exp (3 * ϱ * ‖v‖ ^ 2) *
        (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v) :=
      (hgauss_int.const_mul (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ))).mono'
        hH_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
            (localMaxwellian_pos hU v).le)]
          exact hdom v)
    have hH_bd : normHbeta μ (3 * ϱ / 2) (fun v => localMaxwellian U v - localMaxwellian V v) ≤
        CM * (U - V).norm := by
      unfold normHbeta
      have h2eq : 2 * (3 * ϱ / 2) = 3 * ϱ := by ring
      simp_rw [h2eq]
      have hint_le : (∫ v : Vel, Real.exp (3 * ϱ * ‖v‖ ^ 2) *
          (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v) ≤
          (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) * IG := by
        calc (∫ v : Vel, Real.exp (3 * ϱ * ‖v‖ ^ 2) *
              (localMaxwellian U v - localMaxwellian V v) ^ 2 / μ v)
            ≤ ∫ v : Vel, (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) *
                Real.exp (-(αG * ‖v - Ubar.bulkVel • e1‖ ^ 2)) :=
              integral_mono hH_int (hgauss_int.const_mul _) hdom
          _ = (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) * IG := integral_const_mul _ _
      have hsq_le := Real.sqrt_le_sqrt hint_le
      have hsqrt_rhs : Real.sqrt ((C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) * IG) =
          CH * (U - V).norm := by
        rw [show (C1 ^ 2 * (U - V).norm ^ 2 * (C_uH / A_μ)) * IG =
          (C1 * (U - V).norm) ^ 2 * (C_uH / A_μ * IG) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC1.le (eulerState_norm_nonneg _))]
        dsimp [CH]; ring
      rw [hsqrt_rhs] at hsq_le
      exact hsq_le.trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)) (eulerState_norm_nonneg _))
    exact ⟨hUphys, hUnn, localMaxwellian_isTransverselyEven U, hq_bd, hH_int, hH_bd⟩
  · intro U0 x dρ dm dE hUx hρd hmd hEd v
    obtain ⟨D, hD, hDb⟩ := hchain hUx hρd hmd hEd v
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.deriv]
    have h1 := mul_le_mul_of_nonneg_left hDb (Real.exp_pos (q * ‖v - Ubar.bulkVel • e1‖ ^ 2)).le
    unfold weightQ at h1 ⊢
    have hexp : Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
        Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2)) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖v - Ubar.bulkVel • e1‖])
    calc Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) * |D|
        ≤ C1 * (|dρ| + |dm| + |dE|) * (Real.exp (q * ‖v - Ubar.bulkVel • e1‖ ^ 2) *
            Real.exp (-(r_exp * ‖v - Ubar.bulkVel • e1‖ ^ 2))) := by linarith
      _ ≤ C1 * (|dρ| + |dm| + |dE|) * 1 :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ CM * (|dρ| + |dm| + |dE|) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private lemma kineticTV_le_mul_eulerTV {μ : Vel → ℝ} {β C : ℝ} (hC : 0 ≤ C)
    {U0 : ℝ → EulerState} {S : Set ℝ}
    (hlip : ∀ x ∈ S, ∀ y ∈ S,
      normHbeta μ β (fun v => localMaxwellian (U0 x) v - localMaxwellian (U0 y) v) ≤
        C * (U0 x - U0 y).norm) :
    kineticTV μ β (fun x v => localMaxwellian (U0 x) v) S ≤ ENNReal.ofReal C * eulerTV U0 S := by
  unfold kineticTV
  refine iSup_le fun n => iSup_le fun p => iSup_le fun hp => iSup_le fun hpS => ?_
  have hstep : ∀ i : Fin n,
      ENNReal.ofReal (normHbeta μ β (fun v =>
        localMaxwellian (U0 (p i.succ)) v - localMaxwellian (U0 (p i.castSucc)) v)) ≤
      ENNReal.ofReal C *
        (edist ((U0 (p i.succ)).ρ) ((U0 (p i.castSucc)).ρ) +
         edist ((U0 (p i.succ)).m) ((U0 (p i.castSucc)).m) +
         edist ((U0 (p i.succ)).E) ((U0 (p i.castSucc)).E)) := fun i => by
    have h1 := hlip (p i.succ) (hpS _) (p i.castSucc) (hpS _)
    have h2 : ENNReal.ofReal (normHbeta μ β (fun v =>
        localMaxwellian (U0 (p i.succ)) v - localMaxwellian (U0 (p i.castSucc)) v)) ≤
        ENNReal.ofReal (C * (U0 (p i.succ) - U0 (p i.castSucc)).norm) :=
      ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_mul hC] at h2
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ zero_le)
    unfold EulerState.norm
    rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
      ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
    simp only [edist_dist, Real.dist_eq]
    exact le_rfl
  calc (∑ i : Fin n, ENNReal.ofReal (normHbeta μ β (fun v =>
          localMaxwellian (U0 (p i.succ)) v - localMaxwellian (U0 (p i.castSucc)) v)))
      ≤ ∑ i : Fin n, ENNReal.ofReal C *
          (edist ((U0 (p i.succ)).ρ) ((U0 (p i.castSucc)).ρ) +
           edist ((U0 (p i.succ)).m) ((U0 (p i.castSucc)).m) +
           edist ((U0 (p i.succ)).E) ((U0 (p i.castSucc)).E)) :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ENNReal.ofReal C *
          ((∑ i : Fin n, edist ((U0 (p i.succ)).ρ) ((U0 (p i.castSucc)).ρ)) +
           (∑ i : Fin n, edist ((U0 (p i.succ)).m) ((U0 (p i.castSucc)).m)) +
           (∑ i : Fin n, edist ((U0 (p i.succ)).E) ((U0 (p i.castSucc)).E))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ ENNReal.ofReal C * eulerTV U0 S := by
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        unfold eulerTV
        refine add_le_add (add_le_add ?_ ?_) ?_
        · exact eVariationOn_sum_fin_le (fun x => (U0 x).ρ) hp hpS
        · exact eVariationOn_sum_fin_le (fun x => (U0 x).m) hp hpS
        · exact eVariationOn_sum_fin_le (fun x => (U0 x).E) hp hpS

/-- Exact unmollified local Maxwellians $M_{U_0}$ inherit full kinetic smallness (`HasSmallKineticData`,
joint measurability, nonnegativity, transverse evenness, and everywhere Gaussian control) directly
from `HasSmallBV Ubar U0 δ`. -/
theorem maxwellian_smallBV_to_kinetic {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {ϱ β : ℝ} (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp))) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    ∃ δM > 0, ∃ CM > 0, ∀ {U0 : ℝ → EulerState} {δ : ℝ},
      0 ≤ δ → δ ≤ δM → HasSmallBV Ubar U0 δ →
      let F0 := fun x v => localMaxwellian (U0 x) v
      Measurable (Function.uncurry F0) ∧
      (∀ x, IsTransverselyEven (F0 x)) ∧
      (∀ x v, 0 ≤ F0 x v) ∧
      HasSmallKineticData μ (3 * ϱ / 2) F0 (CM * δ) ∧
      (∀ x v, weightQ q Ubar.bulkVel v * |F0 x v - μ v| ≤ CM * δ) := by
  intro μ q
  obtain ⟨δM, hδM, CM, hCM, hlip, _⟩ := maxwellian_small_bounds hU hϱ hϱ4 hβ1 hβ2
  refine ⟨δM, hδM, CM, hCM, ?_⟩
  intro U0 δ hδ0 hδM hBV F0
  have hpt : ∀ x, (U0 x - Ubar).norm ≤ δ := smallBV_pointwise_bound hBV
  have hball : ∀ x, (U0 x - Ubar).norm ≤ δM := fun x => (hpt x).trans hδM
  have h0ball : (Ubar - Ubar).norm ≤ δM := by
    change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| ≤ δM
    simp [hδ0.trans hδM]
  obtain ⟨hρm, hmm, hEm⟩ := euler_bv_measurable hBV
  have hFm : Measurable (Function.uncurry F0) := by
    have hcomp : Function.uncurry F0 = fun p : ℝ × Vel =>
        (U0 p.1).ρ / (2 * Real.pi * ((2 * (U0 p.1).ρ * (U0 p.1).E - (U0 p.1).m ^ 2) /
          (3 * (U0 p.1).ρ ^ 2))) ^ ((3 : ℝ) / 2) *
        Real.exp (-(‖p.2 - ((U0 p.1).m / (U0 p.1).ρ) • e1‖ ^ 2) /
          (2 * ((2 * (U0 p.1).ρ * (U0 p.1).E - (U0 p.1).m ^ 2) / (3 * (U0 p.1).ρ ^ 2)))) := by
      ext ⟨x, v⟩; rfl
    rw [hcomp]
    have hρ1 : Measurable (fun p : ℝ × Vel => (U0 p.1).ρ) := hρm.comp measurable_fst
    have hm1 : Measurable (fun p : ℝ × Vel => (U0 p.1).m) := hmm.comp measurable_fst
    have hE1 : Measurable (fun p : ℝ × Vel => (U0 p.1).E) := hEm.comp measurable_fst
    fun_prop
  have hev : ∀ x, IsTransverselyEven (F0 x) := fun x => localMaxwellian_isTransverselyEven (U0 x)
  have hnn : ∀ x v, 0 ≤ F0 x v := fun x v => (hlip (U0 x) Ubar (hball x) h0ball).2.1 v
  have hgauss : ∀ x v, weightQ q Ubar.bulkVel v * |F0 x v - μ v| ≤ CM * δ := fun x v =>
    ((hlip (U0 x) Ubar (hball x) h0ball).2.2.2.1 v).trans
      (mul_le_mul_of_nonneg_left (hpt x) hCM.le)
  have hTV_le : kineticTV μ (3 * ϱ / 2) F0 Set.univ ≤ ENNReal.ofReal CM * eulerTV U0 Set.univ :=
    kineticTV_le_mul_eulerTV hCM.le fun x _ y _ => (hlip (U0 x) (U0 y) (hball x) (hball y)).2.2.2.2.2
  have hTV_nt : kineticTV μ (3 * ϱ / 2) F0 Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.2.1) hTV_le
  have hH_meas_x : Measurable (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - μ v)) := by
    unfold normHbeta
    have h2 : Measurable (fun p : ℝ × Vel =>
        Real.exp (2 * (3 * ϱ / 2) * ‖p.2‖ ^ 2) * (F0 p.1 p.2 - μ p.2) ^ 2 / μ p.2) := by
      have hμm : Measurable (fun p : ℝ × Vel => μ p.2) := by unfold μ localMaxwellian; fun_prop
      exact (((measurable_const.mul (measurable_snd.norm.pow_const 2)).exp).mul
        ((hFm.sub hμm).pow_const 2)).div hμm
    exact h2.stronglyMeasurable.integral_prod_right'.measurable.sqrt
  have hLinf_le : eLpNorm (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - μ v)) ⊤ volume ≤
      ENNReal.ofReal CM * eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume := by
    rw [eLpNorm_exponent_top hH_meas_x.aestronglyMeasurable,
      eLpNorm_exponent_top (euler_bv_norm_measurable hBV).aestronglyMeasurable]
    have h1 : eLpNormEssSup (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - μ v)) volume ≤
        eLpNormEssSup (fun x : ℝ => CM * (U0 x - Ubar).norm) volume :=
      essSup_mono_ae (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (show 0 ≤ normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - μ v) from Real.sqrt_nonneg _),
          abs_of_nonneg (mul_nonneg hCM.le (eulerState_norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hlip (U0 x) Ubar (hball x) h0ball).2.2.2.2.2)
    refine h1.trans ?_
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_eLpNormEssSup (f := fun x : ℝ => (U0 x - Ubar).norm) (μ := volume)] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hCM.le (eulerState_norm_nonneg _)),
      ENNReal.ofReal_mul hCM.le, ← abs_of_nonneg (eulerState_norm_nonneg (U0 x - Ubar)),
      ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_left hx zero_le
  have hLinf_nt : eLpNorm (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0 x v - μ v)) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.1) hLinf_le
  have hsum_le : normLinfXHbeta μ (3 * ϱ / 2) (fun x v => F0 x v - μ v) +
      (kineticTV μ (3 * ϱ / 2) F0 Set.univ).toReal ≤ CM * δ := by
    have h1 : normLinfXHbeta μ (3 * ϱ / 2) (fun x v => F0 x v - μ v) ≤
        CM * (eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume).toReal := by
      unfold normLinfXHbeta
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.1) hLinf_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM.le] at h
    have h2 : (kineticTV μ (3 * ϱ / 2) F0 Set.univ).toReal ≤ CM * (eulerTV U0 Set.univ).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.2.1) hTV_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM.le] at h
    have h3 : smallBVNorm Ubar U0 ≤ δ := hBV.2.2
    unfold smallBVNorm at h3
    nlinarith
  have hK : HasSmallKineticData μ (3 * ϱ / 2) F0 (CM * δ) := by
    refine ⟨?_, ?_, hLinf_nt, hTV_nt, hsum_le⟩
    · intro x
      simpa only [show 2 * (3 * ϱ / 2) = 3 * ϱ by ring] using
        (hlip (U0 x) Ubar (hball x) h0ball).2.2.2.2.1
    · intro x y
      simpa only [show 2 * (3 * ϱ / 2) = 3 * ϱ by ring] using
        (hlip (U0 x) (U0 y) (hball x) (hball y)).2.2.2.2.1
  exact ⟨hFm, hev, hnn, hK, hgauss⟩

/-- Exact unmollified 1-periodic local Maxwellians $M_{U_0}$ inherit full periodic kinetic smallness
(`HasSmallPeriodicKineticData`, measurability, nonnegativity, transverse evenness, and everywhere
Gaussian control) directly from `HasSmallPeriodicBV Ubar U0 1 δ`. -/
theorem maxwellian_smallPeriodicBV_to_kinetic {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {ϱ β : ℝ} (hϱ : 0 < ϱ) (hϱ4 : 4 * ϱ < 1 / (4 * Ubar.temp))
    (hβ1 : 0 < β) (hβ2 : β < min (3 * ϱ / 2) (1 / (4 * Ubar.temp))) :
    let μ := localMaxwellian Ubar
    let q := 1 / (4 * Ubar.temp) + β
    ∃ δM > 0, ∃ CM > 0, ∀ {U0 : ℝ → EulerState} {δ : ℝ},
      0 ≤ δ → δ ≤ δM → IsPeriodic1D 1 U0 → HasSmallPeriodicBV Ubar U0 1 δ →
      let F0per := fun x v => localMaxwellian (U0 x) v
      Measurable (Function.uncurry F0per) ∧
      IsPeriodic1D 1 F0per ∧
      (∀ x, IsTransverselyEven (F0per x)) ∧
      (∀ x v, 0 ≤ F0per x v) ∧
      HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0per 1 (CM * δ) ∧
      (∀ x v, weightQ q Ubar.bulkVel v * |F0per x v - μ v| ≤ CM * δ) := by
  intro μ q
  obtain ⟨δM, hδM, CM, hCM, hlip, _⟩ := maxwellian_small_bounds hU hϱ hϱ4 hβ1 hβ2
  refine ⟨δM, hδM, CM, hCM, ?_⟩
  intro U0 δ hδ0 hδM hper hBV F0per
  have hpt : ∀ x, (U0 x - Ubar).norm ≤ δ := smallPeriodicBV_pointwise_bound hper hBV
  have hball : ∀ x, (U0 x - Ubar).norm ≤ δM := fun x => (hpt x).trans hδM
  have h0ball : (Ubar - Ubar).norm ≤ δM := by
    change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| ≤ δM
    simp [hδ0.trans hδM]
  obtain ⟨hρm, hmm, hEm⟩ := euler_periodic_bv_measurable hper hBV
  have hFm : Measurable (Function.uncurry F0per) := by
    have hcomp : Function.uncurry F0per = fun p : ℝ × Vel =>
        (U0 p.1).ρ / (2 * Real.pi * ((2 * (U0 p.1).ρ * (U0 p.1).E - (U0 p.1).m ^ 2) /
          (3 * (U0 p.1).ρ ^ 2))) ^ ((3 : ℝ) / 2) *
        Real.exp (-(‖p.2 - ((U0 p.1).m / (U0 p.1).ρ) • e1‖ ^ 2) /
          (2 * ((2 * (U0 p.1).ρ * (U0 p.1).E - (U0 p.1).m ^ 2) / (3 * (U0 p.1).ρ ^ 2)))) := by
      ext ⟨x, v⟩; rfl
    rw [hcomp]
    have hρ1 : Measurable (fun p : ℝ × Vel => (U0 p.1).ρ) := hρm.comp measurable_fst
    have hm1 : Measurable (fun p : ℝ × Vel => (U0 p.1).m) := hmm.comp measurable_fst
    have hE1 : Measurable (fun p : ℝ × Vel => (U0 p.1).E) := hEm.comp measurable_fst
    fun_prop
  have hFper : IsPeriodic1D 1 F0per := fun x => by dsimp [F0per]; rw [hper x]
  have hev : ∀ x, IsTransverselyEven (F0per x) := fun x => localMaxwellian_isTransverselyEven (U0 x)
  have hnn : ∀ x v, 0 ≤ F0per x v := fun x v => (hlip (U0 x) Ubar (hball x) h0ball).2.1 v
  have hgauss : ∀ x v, weightQ q Ubar.bulkVel v * |F0per x v - μ v| ≤ CM * δ := fun x v =>
    ((hlip (U0 x) Ubar (hball x) h0ball).2.2.2.1 v).trans
      (mul_le_mul_of_nonneg_left (hpt x) hCM.le)
  have hTV_le : kineticTV μ (3 * ϱ / 2) F0per (Set.Icc 0 1) ≤
      ENNReal.ofReal CM * eulerTV U0 (Set.Icc 0 1) :=
    kineticTV_le_mul_eulerTV hCM.le fun x _ y _ => (hlip (U0 x) (U0 y) (hball x) (hball y)).2.2.2.2.2
  have hTV_nt : kineticTV μ (3 * ϱ / 2) F0per (Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.2.1) hTV_le
  have hH_meas_x : Measurable (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0per x v - μ v)) := by
    unfold normHbeta
    have h2 : Measurable (fun p : ℝ × Vel =>
        Real.exp (2 * (3 * ϱ / 2) * ‖p.2‖ ^ 2) * (F0per p.1 p.2 - μ p.2) ^ 2 / μ p.2) := by
      have hμm : Measurable (fun p : ℝ × Vel => μ p.2) := by unfold μ localMaxwellian; fun_prop
      exact (((measurable_const.mul (measurable_snd.norm.pow_const 2)).exp).mul
        ((hFm.sub hμm).pow_const 2)).div hμm
    exact h2.stronglyMeasurable.integral_prod_right'.measurable.sqrt
  have hLinf_le : eLpNorm (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0per x v - μ v)) ⊤ volume ≤
      ENNReal.ofReal CM * eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume := by
    rw [eLpNorm_exponent_top hH_meas_x.aestronglyMeasurable,
      eLpNorm_exponent_top (euler_periodic_bv_norm_measurable hper hBV).aestronglyMeasurable]
    have h1 : eLpNormEssSup (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0per x v - μ v)) volume ≤
        eLpNormEssSup (fun x : ℝ => CM * (U0 x - Ubar).norm) volume :=
      essSup_mono_ae (Filter.Eventually.of_forall fun x => by
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          abs_of_nonneg (show 0 ≤ normHbeta μ (3 * ϱ / 2) (fun v => F0per x v - μ v) from Real.sqrt_nonneg _),
          abs_of_nonneg (mul_nonneg hCM.le (eulerState_norm_nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hlip (U0 x) Ubar (hball x) h0ball).2.2.2.2.2)
    refine h1.trans ?_
    refine essSup_le_of_ae_le _ ?_
    filter_upwards [ae_le_eLpNormEssSup (f := fun x : ℝ => (U0 x - Ubar).norm) (μ := volume)] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hCM.le (eulerState_norm_nonneg _)),
      ENNReal.ofReal_mul hCM.le, ← abs_of_nonneg (eulerState_norm_nonneg (U0 x - Ubar)),
      ← Real.eNorm_eq_ofReal_abs]
    exact mul_le_mul_of_nonneg_left hx zero_le
  have hLinf_nt : eLpNorm (fun x : ℝ => normHbeta μ (3 * ϱ / 2) (fun v => F0per x v - μ v)) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.1) hLinf_le
  have hsum_le : normLinfXHbeta μ (3 * ϱ / 2) (fun x v => F0per x v - μ v) +
      (kineticTV μ (3 * ϱ / 2) F0per (Set.Icc 0 1)).toReal ≤ CM * δ := by
    have h1 : normLinfXHbeta μ (3 * ϱ / 2) (fun x v => F0per x v - μ v) ≤
        CM * (eLpNorm (fun x : ℝ => (U0 x - Ubar).norm) ⊤ volume).toReal := by
      unfold normLinfXHbeta
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.1) hLinf_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM.le] at h
    have h2 : (kineticTV μ (3 * ϱ / 2) F0per (Set.Icc 0 1)).toReal ≤
        CM * (eulerTV U0 (Set.Icc 0 1)).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBV.2.1) hTV_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCM.le] at h
    nlinarith [hBV.2.2]
  have hK : HasSmallPeriodicKineticData μ (3 * ϱ / 2) F0per 1 (CM * δ) := by
    refine ⟨?_, ?_, hLinf_nt, hTV_nt, hsum_le⟩
    · intro x
      simpa only [show 2 * (3 * ϱ / 2) = 3 * ϱ by ring] using
        (hlip (U0 x) Ubar (hball x) h0ball).2.2.2.2.1
    · intro x y
      simpa only [show 2 * (3 * ϱ / 2) = 3 * ϱ by ring] using
        (hlip (U0 x) (U0 y) (hball x) (hball y)).2.2.2.2.1
  exact ⟨hFm, hFper, hev, hnn, hK, hgauss⟩

/-! ### 4. Complete v2 Theorem 4.4(ii): Periodic Local Small-BV Euler Semigroup Class -/

private lemma eVariationOn_Icc_add_le (f : ℝ → ℝ) {a c b : ℝ} (hac : a ≤ c) (hcb : c ≤ b) :
    eVariationOn f (Set.Icc a c) + eVariationOn f (Set.Icc c b) ≤ eVariationOn f (Set.Icc a b) := by
  have h1 : ∀ (n1 : ℕ) (p1 : Fin (n1 + 1) → ℝ), Monotone p1 → (∀ i, p1 i ∈ Set.Icc a c) →
      ∀ (n2 : ℕ) (p2 : Fin (n2 + 1) → ℝ), Monotone p2 → (∀ i, p2 i ∈ Set.Icc c b) →
      (∑ i : Fin n1, edist (f (p1 i.succ)) (f (p1 i.castSucc))) +
      (∑ i : Fin n2, edist (f (p2 i.succ)) (f (p2 i.castSucc))) ≤ eVariationOn f (Set.Icc a b) := by
    intro n1 p1 hp1 hm1 n2 p2 hp2 hm2
    let q : Fin (n1 + n2 + 2) → ℝ := fun r =>
      if h : r.val ≤ n1 then p1 ⟨r.val, by omega⟩ else p2 ⟨r.val - (n1 + 1), by omega⟩
    have hq_mono : Monotone q := by
      intro x y hxy; dsimp only [q]; split_ifs with h1 h2 h2
      · exact hp1 (show (⟨x.val, _⟩ : Fin (n1 + 1)) ≤ ⟨y.val, _⟩ from hxy)
      · exact le_trans (hm1 _).2 (hm2 _).1
      · omega
      · exact hp2 (show (⟨x.val - (n1 + 1), _⟩ : Fin (n2 + 1)) ≤ ⟨y.val - (n1 + 1), _⟩ by
          simp [Fin.le_def]; omega)
    have hq_mem : ∀ r, q r ∈ Set.Icc a b := fun r => by
      dsimp only [q]; split_ifs with h
      · exact ⟨(hm1 _).1, le_trans (hm1 _).2 hcb⟩
      · exact ⟨le_trans hac (hm2 _).1, (hm2 _).2⟩
    have htot := eVariationOn_sum_fin_le f hq_mono hq_mem
    have hsplit : (∑ r : Fin (n1 + n2 + 1), edist (f (q r.succ)) (f (q r.castSucc))) =
        (∑ i : Fin n1, edist (f (p1 i.succ)) (f (p1 i.castSucc))) +
        edist (f (p2 0)) (f (p1 (Fin.last n1))) +
        (∑ i : Fin n2, edist (f (p2 i.succ)) (f (p2 i.castSucc))) := by
      let gTerm : ℕ → ENNReal := fun r =>
        if h : r < n1 + n2 + 1 then
          edist (f (q ⟨r + 1, by omega⟩)) (f (q ⟨r, by omega⟩)) else 0
      have h1 : (∑ r : Fin (n1 + n2 + 1), edist (f (q r.succ)) (f (q r.castSucc))) =
          ∑ r ∈ Finset.range (n1 + n2 + 1), gTerm r := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun r _ => by dsimp [gTerm]; rw [dif_pos r.isLt]; rfl
      rw [h1, show n1 + n2 + 1 = (n1 + 1) + n2 by omega, Finset.sum_range_add, Finset.sum_range_add,
        Finset.sum_range_one]
      congr 1
      · congr 1
        · rw [← Fin.sum_univ_eq_sum_range]
          refine Finset.sum_congr rfl fun i _ => ?_
          dsimp [gTerm]; rw [dif_pos (by omega)]
          dsimp [q]; rw [dif_pos (by omega), dif_pos (by omega)]; rfl
        · dsimp [gTerm]; rw [dif_pos (by omega)]
          dsimp [q]; rw [dif_neg (by omega), dif_pos (by omega)]
          have h0 : (⟨n1 + 1 - (n1 + 1), by omega⟩ : Fin (n2 + 1)) = 0 := Fin.ext (by simp)
          have hl : (⟨n1, by omega⟩ : Fin (n1 + 1)) = Fin.last n1 := Fin.ext rfl
          rw [h0, hl]
      · rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [gTerm]; rw [dif_pos (by omega)]
        dsimp [q]; rw [dif_neg (by omega), dif_neg (by omega)]
        congr 3 <;> (ext; dsimp; omega)
    rw [hsplit] at htot
    calc _ ≤ (∑ i : Fin n1, edist (f (p1 i.succ)) (f (p1 i.castSucc))) +
            edist (f (p2 0)) (f (p1 (Fin.last n1))) +
            (∑ i : Fin n2, edist (f (p2 i.succ)) (f (p2 i.castSucc))) :=
          add_le_add le_self_add le_rfl
      _ ≤ eVariationOn f (Set.Icc a b) := htot
  haveI : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Set.Icc c b }) :=
    ⟨⟨0, ⟨fun _ => c, monotone_const, fun _ => ⟨le_rfl, hcb⟩⟩⟩⟩
  haveI : Nonempty (ℕ × { u : ℕ → ℝ // Monotone u ∧ ∀ i, u i ∈ Set.Icc a c }) :=
    ⟨⟨0, ⟨fun _ => c, monotone_const, fun _ => ⟨hac, le_rfl⟩⟩⟩⟩
  have hL : ∀ (n1 : ℕ) (p1 : Fin (n1 + 1) → ℝ), Monotone p1 → (∀ i, p1 i ∈ Set.Icc a c) →
      (∑ i : Fin n1, edist (f (p1 i.succ)) (f (p1 i.castSucc))) + eVariationOn f (Set.Icc c b) ≤
      eVariationOn f (Set.Icc a b) := by
    intro n1 p1 hp1 hm1
    unfold eVariationOn
    rw [ENNReal.add_iSup]
    refine iSup_le fun ⟨n2, ⟨u2, hu2, hm2⟩⟩ => ?_
    change _ + (∑ i ∈ Finset.range n2, edist (f (u2 (i + 1))) (f (u2 i))) ≤ _
    rw [← Fin.sum_univ_eq_sum_range]
    exact h1 n1 p1 hp1 hm1 n2 (fun i => u2 i.val) (fun _ _ h => hu2 h) (fun i => hm2 i.val)
  unfold eVariationOn
  rw [ENNReal.iSup_add]
  refine iSup_le fun ⟨n1, ⟨u1, hu1, hm1⟩⟩ => ?_
  change (∑ i ∈ Finset.range n1, edist (f (u1 (i + 1))) (f (u1 i))) + _ ≤ _
  rw [← Fin.sum_univ_eq_sum_range]
  exact hL n1 (fun i => u1 i.val) (fun _ _ h => hu1 h) (fun i => hm1 i.val)

private lemma eVariationOn_periodic_Ico_le {f : ℝ → ℝ} (hper : IsPeriodic1D 1 f) (a : ℝ) :
    eVariationOn f (Set.Ico a (a + 1)) ≤ eVariationOn f (Set.Icc 0 1) := by
  refine eVariationOn_le_of_fin f fun n u hu_mono hu_mem => ?_
  let k : ℤ := ⌊a⌋
  let m : ℝ := (k : ℝ) + 1
  have hk_le : (k : ℝ) ≤ a := Int.floor_le a
  have ha_lt_m : a < m := Int.lt_floor_add_one a
  have hm_le : m ≤ a + 1 := by linarith
  by_cases hall_lt : ∀ i : Fin (n + 1), u i < m
  · let v : Fin (n + 1) → ℝ := fun i => u i - (k : ℝ)
    have hv_mono : Monotone v := fun i j hij => sub_le_sub_right (hu_mono hij) _
    have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
      ⟨by linarith [(hu_mem i).1], by linarith [hall_lt i]⟩
    have hsum : (∑ i : Fin n, edist (f (u i.succ)) (f (u i.castSucc))) =
        ∑ i : Fin n, edist (f (v i.succ)) (f (v i.castSucc)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : f (u i.succ) = f (v i.succ) := by
        have := periodic1D_int hper k (v i.succ); rwa [sub_add_cancel] at this
      have h2 : f (u i.castSucc) = f (v i.castSucc) := by
        have := periodic1D_int hper k (v i.castSucc); rwa [sub_add_cancel] at this
      rw [h1, h2]
    rw [hsum]
    exact eVariationOn_sum_fin_le f hv_mono hv_mem
  · by_cases hall_ge : ∀ i : Fin (n + 1), m ≤ u i
    · let v : Fin (n + 1) → ℝ := fun i => u i - m
      have hv_mono : Monotone v := fun i j hij => sub_le_sub_right (hu_mono hij) _
      have hv_mem : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1 := fun i =>
        ⟨by linarith [hall_ge i], by linarith [(hu_mem i).2]⟩
      have hsum : (∑ i : Fin n, edist (f (u i.succ)) (f (u i.castSucc))) =
          ∑ i : Fin n, edist (f (v i.succ)) (f (v i.castSucc)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : f (u i.succ) = f (v i.succ) := by
          have := periodic1D_int hper (k + 1) (v i.succ)
          have heq : v i.succ + ((k + 1 : ℤ) : ℝ) = u i.succ := by dsimp [v, m]; push_cast; ring
          rwa [heq] at this
        have h2 : f (u i.castSucc) = f (v i.castSucc) := by
          have := periodic1D_int hper (k + 1) (v i.castSucc)
          have heq : v i.castSucc + ((k + 1 : ℤ) : ℝ) = u i.castSucc := by dsimp [v, m]; push_cast; ring
          rwa [heq] at this
        rw [h1, h2]
      rw [hsum]
      exact eVariationOn_sum_fin_le f hv_mono hv_mem
    · push Not at hall_lt hall_ge
      have hsplit : eVariationOn f (Set.Icc (0 : ℝ) (a - k)) +
          eVariationOn f (Set.Icc (a - k) 1) ≤ eVariationOn f (Set.Icc (0 : ℝ) 1) :=
        eVariationOn_Icc_add_le f (by linarith) (by linarith)
      refine le_trans ?_ hsplit
      -- Find the unique transition index j : Fin n with u j.castSucc < m ∧ m ≤ u j.succ
      have hex_j : ∃ j : Fin n, u j.castSucc < m ∧ m ≤ u j.succ := by
        obtain ⟨i0, hi0⟩ := hall_ge
        obtain ⟨i1, hi1⟩ := hall_lt
        have h0 : u 0 < m := lt_of_le_of_lt (hu_mono (Fin.zero_le i0)) hi0
        have hn : m ≤ u (Fin.last n) := le_trans hi1 (hu_mono (Fin.le_last i1))
        clear i0 hi0 i1 hi1
        induction n with
        | zero => exfalso; exact not_le_of_gt h0 hn
        | succ n ih =>
          by_cases hmid : m ≤ u (Fin.last n).castSucc
          · obtain ⟨j, hj⟩ := ih (fun i => u i.castSucc) (fun a b hab => hu_mono hab)
              (fun i => hu_mem i.castSucc) h0 hmid
            exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last n, not_le.mp hmid, hn⟩
      obtain ⟨j, hj_lt, hj_ge⟩ := hex_j
      have hle_j : ∀ i : Fin n, i < j → u i.succ < m := fun i hi =>
        lt_of_le_of_lt (hu_mono (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt hi)) hj_lt
      have hge_j : ∀ i : Fin n, j < i → m ≤ u i.castSucc := fun i hi =>
        le_trans hj_ge (hu_mono (show j.succ ≤ i.castSucc from Nat.succ_le_of_lt hi))
      -- Split ∑_{i : Fin n} into {i < j}, {i = j}, and {j < i}
      have hpart : (∑ i : Fin n, edist (f (u i.succ)) (f (u i.castSucc))) ≤
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
              edist (f (u i.succ)) (f (u i.castSucc))) +
            edist (f m) (f (u j.castSucc))) +
          (edist (f (u j.succ)) (f m) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
              edist (f (u i.succ)) (f (u i.castSucc)))) := by
        have htri : edist (f (u j.succ)) (f (u j.castSucc)) ≤
            edist (f (u j.succ)) (f m) + edist (f m) (f (u j.castSucc)) := edist_triangle _ _ _
        have hsum_split : (∑ i : Fin n, edist (f (u i.succ)) (f (u i.castSucc))) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
              edist (f (u i.succ)) (f (u i.castSucc))) +
            edist (f (u j.succ)) (f (u j.castSucc)) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
              edist (f (u i.succ)) (f (u i.castSucc))) := by
          have hunion : (Finset.univ : Finset (Fin n)) =
              (Finset.univ.filter (fun i : Fin n => i < j) ∪ {j}) ∪
                Finset.univ.filter (fun i : Fin n => j < i) := by
            ext i; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              Finset.mem_singleton, true_and, true_iff]
            rcases lt_trichotomy i j with h | rfl | h <;> tauto
          have hd1 : Disjoint (Finset.univ.filter (fun i : Fin n => i < j)) {j} := by
            rw [Finset.disjoint_singleton_right]; simp
          have hd2 : Disjoint (Finset.univ.filter (fun i : Fin n => i < j) ∪ {j})
              (Finset.univ.filter (fun i : Fin n => j < i)) := by
            rw [Finset.disjoint_left]; intro i hi1 hi2
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton, Finset.mem_univ, true_and] at hi1 hi2
            rcases hi1 with h | rfl
            · exact lt_asymm h hi2
            · exact lt_irrefl _ hi2
          conv_lhs => rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        rw [hsum_split]
        calc _ ≤ (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j), edist (f (u i.succ)) (f (u i.castSucc))) +
              (edist (f (u j.succ)) (f m) + edist (f m) (f (u j.castSucc))) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i), edist (f (u i.succ)) (f (u i.castSucc))) :=
            add_le_add (add_le_add le_rfl htri) le_rfl
          _ = _ := by ac_rfl
      -- Upper part {i < j} + (u j, m) shifts by -k into [a - k, 1]
      have hleft : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
            edist (f (u i.succ)) (f (u i.castSucc))) + edist (f m) (f (u j.castSucc)) ≤
          eVariationOn f (Set.Icc (a - k) 1) := by
        let q : ℕ := j.val + 1
        let v : Fin (q + 1) → ℝ := fun r =>
          if hr : r.val ≤ j.val then u ⟨r.val, by omega⟩ - (k : ℝ) else 1
        have hv_mono : Monotone v := by
          intro r1 r2 hr12
          dsimp only [v]
          split_ifs with h1 h2 h2
          · exact sub_le_sub_right (hu_mono (show (⟨r1.val, _⟩ : Fin (n + 1)) ≤ ⟨r2.val, _⟩ from hr12)) _
          · have hlt : u ⟨r1.val, by omega⟩ < m :=
              lt_of_le_of_lt (hu_mono (show (⟨r1.val, _⟩ : Fin (n + 1)) ≤ j.castSucc from h1)) hj_lt
            dsimp [m] at hlt; linarith
          · omega
          · exact le_rfl
        have hv_mem : ∀ r, v r ∈ Set.Icc (a - k) 1 := by
          intro r; dsimp only [v]; split_ifs with hr
          · have hlt : u ⟨r.val, by omega⟩ < m :=
              lt_of_le_of_lt (hu_mono (show (⟨r.val, _⟩ : Fin (n + 1)) ≤ j.castSucc from hr)) hj_lt
            exact ⟨sub_le_sub_right (hu_mem _).1 _, by dsimp [m] at hlt; linarith⟩
          · exact ⟨by linarith, le_rfl⟩
        have hsum_v : (∑ r : Fin q, edist (f (v r.succ)) (f (v r.castSucc))) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => i < j),
              edist (f (u i.succ)) (f (u i.castSucc))) + edist (f m) (f (u j.castSucc)) := by
          have hlast : (∑ r : Fin (j.val + 1), edist (f (v r.succ)) (f (v r.castSucc))) =
              (∑ r : Fin j.val, edist (f (v r.castSucc.succ)) (f (v r.castSucc.castSucc))) +
                edist (f (v (Fin.last j.val).succ)) (f (v (Fin.last j.val).castSucc)) :=
            Fin.sum_univ_castSucc _
          rw [hlast]
          congr 1
          · by_cases hj0 : j.val = 0
            · have hemp : Finset.univ.filter (fun i : Fin n => i < j) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, Fin.lt_def]; omega
              rw [hemp, Finset.sum_empty, Finset.sum_eq_zero]
              intro r _; have := r.isLt; omega
            · refine Finset.sum_nbij' (fun (r : Fin j.val) => (⟨r.val, by omega⟩ : Fin n))
                (fun (i : Fin n) => if h : i.val < j.val then ⟨i.val, h⟩ else ⟨0, by omega⟩) ?_ ?_ ?_ ?_ ?_
              · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; exact r.isLt
              · intro i _; exact Finset.mem_univ _
              · intro r _; ext; simp only [dif_pos r.isLt]
              · intro i hi
                have hlt : i.val < j.val := (Finset.mem_filter.mp hi).2
                ext; simp only [dif_pos hlt]
              · intro r _
                have h1 : v r.castSucc.succ = u ⟨r.val + 1, by omega⟩ - (k : ℝ) := by
                  dsimp only [v]; rw [dif_pos (show r.castSucc.succ.val ≤ j.val by dsimp; omega)]; rfl
                have h2 : v r.castSucc.castSucc = u ⟨r.val, by omega⟩ - (k : ℝ) := by
                  dsimp only [v]; rw [dif_pos (show r.castSucc.castSucc.val ≤ j.val by dsimp; omega)]; rfl
                rw [h1, h2]
                have hp1 : f (u ⟨r.val + 1, by omega⟩ - (k : ℝ)) = f (u ⟨r.val + 1, by omega⟩) := by
                  have := periodic1D_int hper k (u ⟨r.val + 1, by omega⟩ - (k : ℝ))
                  rw [sub_add_cancel] at this; exact this.symm
                have hp2 : f (u ⟨r.val, by omega⟩ - (k : ℝ)) = f (u ⟨r.val, by omega⟩) := by
                  have := periodic1D_int hper k (u ⟨r.val, by omega⟩ - (k : ℝ))
                  rw [sub_add_cancel] at this; exact this.symm
                rw [hp1, hp2]; rfl
          · have h1 : v (Fin.last j.val).succ = 1 := by
              dsimp [v]; rw [dif_neg (by simp)]
            have h2 : v (Fin.last j.val).castSucc = u j.castSucc - (k : ℝ) := by
              dsimp [v]; rw [dif_pos (by simp)]; rfl
            rw [h1, h2]
            have hp1 : f 1 = f m := by
              have := periodic1D_int hper k 1
              have heq : (1 : ℝ) + (k : ℝ) = m := by dsimp [m]; ring
              rw [heq] at this; exact this.symm
            have hp2 : f (u j.castSucc - (k : ℝ)) = f (u j.castSucc) := by
              have := periodic1D_int hper k (u j.castSucc - (k : ℝ))
              rw [sub_add_cancel] at this; exact this.symm
            rw [hp1, hp2]
        rw [← hsum_v]
        exact eVariationOn_sum_fin_le f hv_mono hv_mem
      -- Lower part (m, u (j+1)) + {j < i} shifts by -m into [0, a - k]
      have hright : edist (f (u j.succ)) (f m) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
              edist (f (u i.succ)) (f (u i.castSucc))) ≤
          eVariationOn f (Set.Icc (0 : ℝ) (a - k)) := by
        let q' : ℕ := n - j.val - 1
        have hq' : q' + 1 = n - j.val := by omega
        let v : Fin (q' + 2) → ℝ := fun r =>
          if hr : r.val = 0 then 0 else u ⟨j.val + r.val, by omega⟩ - m
        have hv_mono : Monotone v := by
          intro r1 r2 hr12
          dsimp only [v]
          split_ifs with h1 h2 h2
          · exact le_rfl
          · have hge : m ≤ u ⟨j.val + r2.val, by omega⟩ :=
              le_trans hj_ge (hu_mono (show j.succ ≤ ⟨j.val + r2.val, by omega⟩ by
                simp only [Fin.le_def, Fin.val_succ]; omega))
            linarith
          · omega
          · exact sub_le_sub_right (hu_mono (show (⟨j.val + r1.val, _⟩ : Fin (n + 1)) ≤
              ⟨j.val + r2.val, _⟩ by simp only [Fin.le_def]; omega)) _
        have hv_mem : ∀ r, v r ∈ Set.Icc (0 : ℝ) (a - k) := by
          intro r; dsimp only [v]; split_ifs with hr
          · exact ⟨le_rfl, by linarith⟩
          · have hge : m ≤ u ⟨j.val + r.val, by omega⟩ :=
              le_trans hj_ge (hu_mono (show j.succ ≤ ⟨j.val + r.val, by omega⟩ by
                simp only [Fin.le_def, Fin.val_succ]; omega))
            have hlt := (hu_mem ⟨j.val + r.val, by omega⟩).2
            exact ⟨by linarith, by dsimp [m]; linarith⟩
        have hsum_v : (∑ r : Fin (q' + 1), edist (f (v r.succ)) (f (v r.castSucc))) =
            edist (f (u j.succ)) (f m) +
              (∑ i ∈ Finset.univ.filter (fun i : Fin n => j < i),
                edist (f (u i.succ)) (f (u i.castSucc))) := by
          rw [Fin.sum_univ_succ]
          congr 1
          · have h1 : v (0 : Fin (q' + 1)).succ = u j.succ - m := by
              dsimp only [v]; rw [dif_neg (show ((0 : Fin (q' + 1)).succ : Fin (q' + 2)).val ≠ 0 by simp)]
              rfl
            have h2 : v (0 : Fin (q' + 1)).castSucc = 0 := by
              dsimp only [v]; rw [dif_pos (show ((0 : Fin (q' + 1)).castSucc : Fin (q' + 2)).val = 0 by simp)]
            rw [h1, h2]
            have hp1 : f (u j.succ - m) = f (u j.succ) := by
              have := periodic1D_int hper (k + 1) (u j.succ - m)
              have heq : u j.succ - m + ((k + 1 : ℤ) : ℝ) = u j.succ := by
                dsimp [m]; push_cast; ring
              rw [heq] at this; exact this.symm
            have hp2 : f 0 = f m := by
              have := periodic1D_int hper (k + 1) 0
              have heq : (0 : ℝ) + ((k + 1 : ℤ) : ℝ) = m := by dsimp [m]; push_cast; ring
              rw [heq] at this; exact this.symm
            rw [hp1, hp2]
          · by_cases hq0 : q' = 0
            · have hemp : Finset.univ.filter (fun i : Fin n => j < i) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                  iff_false, Fin.lt_def]; omega
              rw [hemp, Finset.sum_empty, Finset.sum_eq_zero]
              intro r _; have := r.isLt; omega
            · refine Finset.sum_nbij' (fun (r : Fin q') => (⟨j.val + 1 + r.val, by omega⟩ : Fin n))
                (fun (i : Fin n) => if h : j.val + 1 ≤ i.val then ⟨i.val - (j.val + 1), by omega⟩ else ⟨0, by omega⟩)
                ?_ ?_ ?_ ?_ ?_
              · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
              · intro i _; exact Finset.mem_univ _
              · intro r _; ext; simp only [dif_pos (show j.val + 1 ≤ j.val + 1 + r.val by omega)]; omega
              · intro i hi
                have hlt : j.val < i.val := (Finset.mem_filter.mp hi).2
                ext; simp only [dif_pos (show j.val + 1 ≤ i.val by omega)]; omega
              · intro r _
                have h1 : v r.succ.succ = u ⟨j.val + 1 + r.val + 1, by omega⟩ - m := by
                  dsimp only [v]; rw [dif_neg (show r.succ.succ.val ≠ 0 by simp)]
                  congr 2; ext; simp; omega
                have h2 : v r.succ.castSucc = u ⟨j.val + 1 + r.val, by omega⟩ - m := by
                  dsimp only [v]; rw [dif_neg (show r.succ.castSucc.val ≠ 0 by simp)]
                  congr 2; ext; simp; omega
                rw [h1, h2]
                have hp1 : f (u ⟨j.val + 1 + r.val + 1, by omega⟩ - m) = f (u ⟨j.val + 1 + r.val + 1, by omega⟩) := by
                  have := periodic1D_int hper (k + 1) (u ⟨j.val + 1 + r.val + 1, by omega⟩ - m)
                  have heq : u ⟨j.val + 1 + r.val + 1, by omega⟩ - m + ((k + 1 : ℤ) : ℝ) =
                      u ⟨j.val + 1 + r.val + 1, by omega⟩ := by dsimp [m]; push_cast; ring
                  rw [heq] at this; exact this.symm
                have hp2 : f (u ⟨j.val + 1 + r.val, by omega⟩ - m) = f (u ⟨j.val + 1 + r.val, by omega⟩) := by
                  have := periodic1D_int hper (k + 1) (u ⟨j.val + 1 + r.val, by omega⟩ - m)
                  have heq : u ⟨j.val + 1 + r.val, by omega⟩ - m + ((k + 1 : ℤ) : ℝ) =
                      u ⟨j.val + 1 + r.val, by omega⟩ := by dsimp [m]; push_cast; ring
                  rw [heq] at this; exact this.symm
                rw [hp1, hp2]; rfl
        rw [← hsum_v]
        exact eVariationOn_sum_fin_le f hv_mono hv_mem
      rw [add_comm]
      exact hpart.trans (add_le_add hleft hright)

private lemma eVariationOn_truncInterval_le {f : ℝ → ℝ} {c M a b : ℝ} (hab : a < b)
    (hM : 0 ≤ M) (hbd : ∀ x ∈ Set.Ico a b, |f x - c| ≤ M) :
    eVariationOn (fun x => if a ≤ x ∧ x < b then f x else c) Set.univ ≤
      eVariationOn f (Set.Ico a b) + ENNReal.ofReal (2 * M) := by
  let g : ℝ → ℝ := fun x => if a ≤ x ∧ x < b then f x else c
  refine eVariationOn_le_of_fin g fun n u hu_mono _ => ?_
  by_cases hex : ∃ i : Fin (n + 1), a ≤ u i ∧ u i < b
  · -- Partition indices into before a, inside [a, b), and ≥ b
    have hfirst : ∃ i0 : Fin (n + 1), (a ≤ u i0 ∧ u i0 < b) ∧
        ∀ i : Fin (n + 1), i < i0 → u i < a := by
      let S := Finset.univ.filter (fun i : Fin (n + 1) => a ≤ u i ∧ u i < b)
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i0 := S.min' hSne
      refine ⟨i0, (Finset.mem_filter.mp (S.min'_mem hSne)).2, fun i hi => ?_⟩
      by_contra hge; push_neg at hge
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge,
        lt_of_le_of_lt (hu_mono hi.le) (Finset.mem_filter.mp (S.min'_mem hSne)).2.2⟩
      exact not_le_of_gt hi (S.min'_le i hi_mem)
    have hlast : ∃ i1 : Fin (n + 1), (a ≤ u i1 ∧ u i1 < b) ∧
        ∀ i : Fin (n + 1), i1 < i → b ≤ u i := by
      let S := Finset.univ.filter (fun i : Fin (n + 1) => a ≤ u i ∧ u i < b)
      have hSne : S.Nonempty := by obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i1 := S.max' hSne
      refine ⟨i1, (Finset.mem_filter.mp (S.max'_mem hSne)).2, fun i hi => ?_⟩
      by_contra hlt; push_neg at hlt
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        le_trans (Finset.mem_filter.mp (S.max'_mem hSne)).2.1 (hu_mono hi.le), hlt⟩
      exact not_le_of_gt hi (S.le_max' i hi_mem)
    obtain ⟨i0, hi0_in, hi0_min⟩ := hfirst
    obtain ⟨i1, hi1_in, hi1_max⟩ := hlast
    have hi01 : i0 ≤ i1 := by
      by_contra hgt; push_neg at hgt
      linarith [hi1_max i0 hgt, hi0_in.2]
    -- Every step i : Fin n with i.succ < i0 or i1 < i.castSucc has edist = 0 (both equal c).
    -- Steps with i0 ≤ i.castSucc ∧ i.succ ≤ i1 stay inside [a, b).
    -- At most one entry step (i.succ = i0) and one exit step (i.castSucc = i1), each ≤ ENNReal.ofReal M!
    have hterm : ∀ i : Fin n,
        edist (g (u i.succ)) (g (u i.castSucc)) ≤
          (if i0 ≤ i.castSucc ∧ i.succ ≤ i1 then edist (f (u i.succ)) (f (u i.castSucc)) else 0) +
          (if i.succ = i0 then ENNReal.ofReal M else 0) +
          (if i.castSucc = i1 then ENNReal.ofReal M else 0) := by
      intro i
      by_cases hin : i0 ≤ i.castSucc ∧ i.succ ≤ i1
      · rw [if_pos hin]
        have h1 : a ≤ u i.succ ∧ u i.succ < b :=
          ⟨le_trans hi0_in.1 (hu_mono (le_trans hin.1 (Fin.castSucc_le_succ i))),
           lt_of_le_of_lt (hu_mono hin.2) hi1_in.2⟩
        have h2 : a ≤ u i.castSucc ∧ u i.castSucc < b :=
          ⟨le_trans hi0_in.1 (hu_mono hin.1),
           lt_of_le_of_lt (hu_mono (le_trans (Fin.castSucc_le_succ i) hin.2)) hi1_in.2⟩
        simp only [g, if_pos h1, if_pos h2]
        exact le_add_of_le_left (le_add_of_nonneg_right zero_le)
      · rw [if_neg hin, zero_add]
        by_cases h_ent : i.succ = i0
        · rw [if_pos h_ent]
          have hlt : i.castSucc < i0 := by rw [← h_ent]; exact Fin.castSucc_lt_succ
          have h1 : g (u i.succ) = f (u i0) := by rw [h_ent]; dsimp [g]; rw [if_pos hi0_in]
          have h2 : g (u i.castSucc) = c := by
            dsimp [g]; rw [if_neg (fun h => not_lt.mpr h.1 (hi0_min i.castSucc hlt))]
          rw [h1, h2, edist_dist, Real.dist_eq]
          exact (ENNReal.ofReal_le_ofReal (hbd (u i0) hi0_in)).trans (le_add_of_nonneg_right zero_le)
        · by_cases h_ex : i.castSucc = i1
          · rw [if_neg h_ent, if_pos h_ex, zero_add]
            have hgt : i1 < i.succ := by rw [← h_ex]; exact Fin.castSucc_lt_succ
            have h1 : g (u i.succ) = c := by
              dsimp [g]; rw [if_neg (fun h => not_lt.mpr (hi1_max i.succ hgt) h.2)]
            have h2 : g (u i.castSucc) = f (u i1) := by rw [h_ex]; dsimp [g]; rw [if_pos hi1_in]
            rw [h1, h2, edist_comm, edist_dist, Real.dist_eq]
            exact ENNReal.ofReal_le_ofReal (hbd (u i1) hi1_in)
          · -- Neither inside nor boundary: both are outside on the same side, so g = c at both!
            have hboth : g (u i.succ) = c ∧ g (u i.castSucc) = c := by
              by_cases hlt0 : i.succ < i0
              · exact ⟨by dsimp [g]; rw [if_neg (fun h => not_lt.mpr h.1 (hi0_min _ hlt0))],
                  by dsimp [g]; rw [if_neg (fun h => not_lt.mpr h.1 (hi0_min _ (lt_trans Fin.castSucc_lt_succ hlt0)))]⟩
              · have hge0 : i0 ≤ i.castSucc := by
                  have : i0 < i.succ := lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h_ent)
                  exact Nat.le_of_lt_succ this
                have hgt1 : i1 < i.succ := not_le.mp (fun h => hin ⟨hge0, h⟩)
                have hgt1' : i1 < i.castSucc := lt_of_le_of_ne (Nat.le_of_lt_succ hgt1) (Ne.symm h_ex)
                exact ⟨by dsimp [g]; rw [if_neg (fun h => not_lt.mpr (hi1_max _ hgt1) h.2)],
                  by dsimp [g]; rw [if_neg (fun h => not_lt.mpr (hi1_max _ hgt1') h.2)]⟩
            rw [hboth.1, hboth.2, edist_self]; exact zero_le
    have hsum1 : (∑ i : Fin n, if i0 ≤ i.castSucc ∧ i.succ ≤ i1 then
        edist (f (u i.succ)) (f (u i.castSucc)) else 0) ≤ eVariationOn f (Set.Ico a b) := by
      let q : ℕ := i1.val - i0.val
      by_cases hq0 : q = 0
      · have hzero : ∀ i : Fin n, ¬ (i0 ≤ i.castSucc ∧ i.succ ≤ i1) := fun i h => by
          have h1 : i0.val ≤ i.val := h.1
          have h2 : i.val + 1 ≤ i1.val := h.2
          omega
        simp [hzero]
      · let v : Fin (q + 1) → ℝ := fun r => u ⟨i0.val + r.val, by omega⟩
        have hv_mono : Monotone v := fun r1 r2 hr =>
          hu_mono (show (⟨i0.val + r1.val, _⟩ : Fin (n + 1)) ≤ ⟨i0.val + r2.val, _⟩ by
            simp only [Fin.le_def]; omega)
        have hv_mem : ∀ r, v r ∈ Set.Ico a b := fun r =>
          ⟨le_trans hi0_in.1 (hu_mono (show i0 ≤ ⟨i0.val + r.val, _⟩ by simp only [Fin.le_def]; omega)),
           lt_of_le_of_lt (hu_mono (show (⟨i0.val + r.val, _⟩ : Fin (n + 1)) ≤ i1 by
             simp only [Fin.le_def]; omega)) hi1_in.2⟩
        have heq : (∑ i : Fin n, if i0 ≤ i.castSucc ∧ i.succ ≤ i1 then
            edist (f (u i.succ)) (f (u i.castSucc)) else 0) =
            ∑ r : Fin q, edist (f (v r.succ)) (f (v r.castSucc)) := by
          rw [← Finset.sum_filter]
          refine Finset.sum_nbij'
            (fun (i : Fin n) => if h : i0.val ≤ i.val ∧ i.val + 1 ≤ i1.val then
              (⟨i.val - i0.val, by omega⟩ : Fin q) else ⟨0, by omega⟩)
            (fun (r : Fin q) => (⟨i0.val + r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
          · intro i _; exact Finset.mem_univ _
          · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def,
              Fin.val_castSucc, Fin.val_succ]; omega
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            have h' : i0.val ≤ i.val ∧ i.val + 1 ≤ i1.val := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h; exact h
            ext; simp only [dif_pos h']; omega
          · intro r _
            have h' : i0.val ≤ i0.val + r.val ∧ (i0.val + r.val) + 1 ≤ i1.val := by omega
            ext; simp only [dif_pos h']; omega
          · intro i hi
            have h := (Finset.mem_filter.mp hi).2
            have h' : i0.val ≤ i.val ∧ i.val + 1 ≤ i1.val := by
              simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h; exact h
            simp only [dif_pos h']
            dsimp [v]; congr 3 <;> (ext; simp; omega)
        rw [heq]
        exact eVariationOn_sum_fin_le f hv_mono hv_mem
    have hsum2 : (∑ i : Fin n, if i.succ = i0 then ENNReal.ofReal M else 0) ≤ ENNReal.ofReal M := by
      by_cases h0 : ∃ j : Fin n, j.succ = i0
      · obtain ⟨j, hj⟩ := h0
        rw [Finset.sum_eq_single j]
        · rw [if_pos hj]
        · intro b _ hb; rw [if_neg (fun h => hb (Fin.succ_injective _ (h.trans hj.symm)))]
        · intro h; exact absurd (Finset.mem_univ j) h
      · push_neg at h0
        simp [h0]
    have hsum3 : (∑ i : Fin n, if i.castSucc = i1 then ENNReal.ofReal M else 0) ≤ ENNReal.ofReal M := by
      by_cases h1 : ∃ j : Fin n, j.castSucc = i1
      · obtain ⟨j, hj⟩ := h1
        rw [Finset.sum_eq_single j]
        · rw [if_pos hj]
        · intro b _ hb; rw [if_neg (fun h => hb (Fin.castSucc_injective _ (h.trans hj.symm)))]
        · intro h; exact absurd (Finset.mem_univ j) h
      · push_neg at h1
        simp [h1]
    calc (∑ i : Fin n, edist (g (u i.succ)) (g (u i.castSucc)))
        ≤ (∑ i : Fin n, if i0 ≤ i.castSucc ∧ i.succ ≤ i1 then
            edist (f (u i.succ)) (f (u i.castSucc)) else 0) +
          (∑ i : Fin n, if i.succ = i0 then ENNReal.ofReal M else 0) +
          (∑ i : Fin n, if i.castSucc = i1 then ENNReal.ofReal M else 0) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_le_sum fun i _ => hterm i
      _ ≤ eVariationOn f (Set.Ico a b) + ENNReal.ofReal M + ENNReal.ofReal M :=
            add_le_add (add_le_add hsum1 hsum2) hsum3
      _ = eVariationOn f (Set.Ico a b) + ENNReal.ofReal (2 * M) := by
            rw [add_assoc, ← ENNReal.ofReal_add hM hM, two_mul]
  · push_neg at hex
    have hall : ∀ i : Fin (n + 1), g (u i) = c := fun i => by
      dsimp [g]; rw [if_neg (fun h => not_lt.mpr (hex i h.1) h.2)]
    simp [hall]

/-- Truncating a 1-periodic small-BV state `U` (size `≤ δ`) to `Ubar` outside any length-1 interval
`[a, a + 1)` yields a whole-line state with `HasSmallBV Ubar (truncInterval a (a + 1) Ubar U) (3 * δ)`. -/
theorem truncInterval_smallBV {Ubar : EulerState} {U : ℝ → EulerState} {δ : ℝ}
    (hper : IsPeriodic1D 1 U) (hBV : HasSmallPeriodicBV Ubar U 1 δ) (a : ℝ) :
    HasSmallBV Ubar (truncInterval a (a + 1) Ubar U) (3 * δ) := by
  let V := truncInterval a (a + 1) Ubar U
  have hLinf_pt : ∀ x, (U x - Ubar).norm ≤ δ := smallPeriodicBV_pointwise_bound hper hBV
  have hUm : Measurable (fun x : ℝ => (U x - Ubar).norm) := euler_periodic_bv_norm_measurable hper hBV
  have hVm : Measurable (fun x : ℝ => (V x - Ubar).norm) := by
    have heq : (fun x : ℝ => (V x - Ubar).norm) =
        (Set.Ico a (a + 1)).indicator (fun x : ℝ => (U x - Ubar).norm) := by
      ext x; simp only [V, truncInterval, Set.indicator, Set.mem_Ico]
      split_ifs
      · rfl
      · change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| = 0; simp
    rw [heq]; exact hUm.indicator measurableSet_Ico
  have hLinf_le : eLpNorm (fun x : ℝ => (V x - Ubar).norm) ⊤ volume ≤
      eLpNorm (fun x : ℝ => (U x - Ubar).norm) ⊤ volume := by
    rw [eLpNorm_exponent_top hVm.aestronglyMeasurable, eLpNorm_exponent_top hUm.aestronglyMeasurable]
    refine essSup_mono_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (eulerState_norm_nonneg _), abs_of_nonneg (eulerState_norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [V, truncInterval]
    split_ifs
    · exact le_rfl
    · change |Ubar.ρ - Ubar.ρ| + |Ubar.m - Ubar.m| + |Ubar.E - Ubar.E| ≤ (U x - Ubar).norm
      simp [eulerState_norm_nonneg]
  have hLinf_nt : eLpNorm (fun x : ℝ => (V x - Ubar).norm) ⊤ volume ≠ ⊤ :=
    ne_top_of_le_ne_top hBV.1 hLinf_le
  have hδ0 : 0 ≤ δ := le_trans (eulerState_norm_nonneg _) (hLinf_pt 0)
  have hae : ∀ᵐ y : ℝ, (U y - Ubar).norm ≤
      (eLpNorm (fun z : ℝ => (U z - Ubar).norm) ⊤ volume).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := fun z : ℝ => (U z - Ubar).norm) (μ := volume)] with y hy
    rw [← eLpNorm_exponent_top hUm.aestronglyMeasurable] at hy
    have h1 := ENNReal.toReal_mono hBV.1 hy
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_nonneg (eulerState_norm_nonneg _)] at h1
    exact h1
  have hne : ∃ y ∈ Set.Icc (0 : ℝ) 1, (U y - Ubar).norm ≤
      (eLpNorm (fun z : ℝ => (U z - Ubar).norm) ⊤ volume).toReal := by
    by_contra hnone; push_neg at hnone
    have hvol : volume (Set.Icc (0 : ℝ) 1) ≠ 0 := by rw [Real.volume_Icc]; norm_num
    exact hvol (measure_mono_null (fun y hy => not_le.mpr (hnone y hy)) (ae_iff.mp hae))
  obtain ⟨y0, hy0I, hy0⟩ := hne
  have hρ_nt : eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hBV.2.1 (le_trans le_self_add le_self_add)
  have hm_nt : eVariationOn (fun z => (U z).m) (Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hBV.2.1 (le_trans le_add_self le_self_add)
  have hE_nt : eVariationOn (fun z => (U z).E) (Set.Icc 0 1) ≠ ⊤ :=
    ne_top_of_le_ne_top hBV.2.1 le_add_self
  have hcomp_bd : ∀ (g : ℝ → ℝ) (c : ℝ), IsPeriodic1D 1 g →
      eVariationOn g (Set.Icc 0 1) ≠ ⊤ →
      ∀ x : ℝ, |g x - c| ≤ |g y0 - c| + (eVariationOn g (Set.Icc 0 1)).toReal := fun g c hg hnt x => by
    have hfx : g x = g (Int.fract x) := by
      have := periodic1D_int hg ⌊x⌋ (Int.fract x); rwa [Int.fract_add_floor] at this
    rw [hfx]
    have hle : edist (g (Int.fract x)) (g y0) ≤ eVariationOn g (Set.Icc 0 1) :=
      eVariationOn.edist_le g ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩ hy0I
    have hto := ENNReal.toReal_mono hnt hle
    rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, Real.dist_eq] at hto
    have htri : |g (Int.fract x) - c| ≤ |g (Int.fract x) - g y0| + |g y0 - c| := by
      simpa only [sub_add_sub_cancel] using abs_add_le (g (Int.fract x) - g y0) (g y0 - c)
    linarith
  let Mρ' := |(U y0).ρ - Ubar.ρ| + (eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1)).toReal
  let Mm' := |(U y0).m - Ubar.m| + (eVariationOn (fun z => (U z).m) (Set.Icc 0 1)).toReal
  let ME' := |(U y0).E - Ubar.E| + (eVariationOn (fun z => (U z).E) (Set.Icc 0 1)).toReal
  have hVρ : eVariationOn (fun z => (V z).ρ) Set.univ ≤
      eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1) + ENNReal.ofReal (2 * Mρ') := by
    have heq : (fun z => (V z).ρ) = fun z => if a ≤ z ∧ z < a + 1 then (U z).ρ else Ubar.ρ := by
      ext z; dsimp [V, truncInterval]; split_ifs <;> rfl
    rw [heq]
    refine (eVariationOn_truncInterval_le (by linarith) (by positivity)
      (fun x _ => hcomp_bd (fun z => (U z).ρ) Ubar.ρ (fun z => congrArg EulerState.ρ (hper z)) hρ_nt x)).trans ?_
    exact add_le_add (eVariationOn_periodic_Ico_le (f := fun z => (U z).ρ) (fun z => congrArg EulerState.ρ (hper z)) a) le_rfl
  have hVm : eVariationOn (fun z => (V z).m) Set.univ ≤
      eVariationOn (fun z => (U z).m) (Set.Icc 0 1) + ENNReal.ofReal (2 * Mm') := by
    have heq : (fun z => (V z).m) = fun z => if a ≤ z ∧ z < a + 1 then (U z).m else Ubar.m := by
      ext z; dsimp [V, truncInterval]; split_ifs <;> rfl
    rw [heq]
    refine (eVariationOn_truncInterval_le (by linarith) (by positivity)
      (fun x _ => hcomp_bd (fun z => (U z).m) Ubar.m (fun z => congrArg EulerState.m (hper z)) hm_nt x)).trans ?_
    exact add_le_add (eVariationOn_periodic_Ico_le (f := fun z => (U z).m) (fun z => congrArg EulerState.m (hper z)) a) le_rfl
  have hVE : eVariationOn (fun z => (V z).E) Set.univ ≤
      eVariationOn (fun z => (U z).E) (Set.Icc 0 1) + ENNReal.ofReal (2 * ME') := by
    have heq : (fun z => (V z).E) = fun z => if a ≤ z ∧ z < a + 1 then (U z).E else Ubar.E := by
      ext z; dsimp [V, truncInterval]; split_ifs <;> rfl
    rw [heq]
    refine (eVariationOn_truncInterval_le (by linarith) (by positivity)
      (fun x _ => hcomp_bd (fun z => (U z).E) Ubar.E (fun z => congrArg EulerState.E (hper z)) hE_nt x)).trans ?_
    exact add_le_add (eVariationOn_periodic_Ico_le (f := fun z => (U z).E) (fun z => congrArg EulerState.E (hper z)) a) le_rfl
  have hMsum : Mρ' + Mm' + ME' ≤ δ := by
    have htv : (eulerTV U (Set.Icc 0 1)).toReal =
        (eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1)).toReal +
        (eVariationOn (fun z => (U z).m) (Set.Icc 0 1)).toReal +
        (eVariationOn (fun z => (U z).E) (Set.Icc 0 1)).toReal := by
      unfold eulerTV
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hρ_nt, hm_nt⟩) hE_nt,
        ENNReal.toReal_add hρ_nt hm_nt]
    have hy0' : |(U y0).ρ - Ubar.ρ| + |(U y0).m - Ubar.m| + |(U y0).E - Ubar.E| ≤
        (eLpNorm (fun z : ℝ => (U z - Ubar).norm) ⊤ volume).toReal := hy0
    dsimp [Mρ', Mm', ME']
    linarith [hBV.2.2]
  have hTV_le : eulerTV V Set.univ ≤ eulerTV U (Set.Icc 0 1) + ENNReal.ofReal (2 * δ) := by
    unfold eulerTV
    calc eVariationOn (fun z => (V z).ρ) Set.univ +
          eVariationOn (fun z => (V z).m) Set.univ +
          eVariationOn (fun z => (V z).E) Set.univ
        ≤ (eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1) + ENNReal.ofReal (2 * Mρ')) +
          (eVariationOn (fun z => (U z).m) (Set.Icc 0 1) + ENNReal.ofReal (2 * Mm')) +
          (eVariationOn (fun z => (U z).E) (Set.Icc 0 1) + ENNReal.ofReal (2 * ME')) :=
          add_le_add (add_le_add hVρ hVm) hVE
      _ = (eVariationOn (fun z => (U z).ρ) (Set.Icc 0 1) +
           eVariationOn (fun z => (U z).m) (Set.Icc 0 1) +
           eVariationOn (fun z => (U z).E) (Set.Icc 0 1)) +
          (ENNReal.ofReal (2 * Mρ') + ENNReal.ofReal (2 * Mm') + ENNReal.ofReal (2 * ME')) := by
          ac_rfl
      _ ≤ _ := by
          refine add_le_add le_rfl ?_
          rw [← ENNReal.ofReal_add (by dsimp [Mρ']; positivity) (by dsimp [Mm']; positivity),
            ← ENNReal.ofReal_add (by dsimp [Mρ', Mm']; positivity) (by dsimp [ME']; positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  have hTV_nt : eulerTV V Set.univ ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBV.2.1, ENNReal.ofReal_ne_top⟩) hTV_le
  refine ⟨hLinf_nt, hTV_nt, ?_⟩
  unfold smallBVNorm
  have h1 : (eLpNorm (fun x : ℝ => (V x - Ubar).norm) ⊤ volume).toReal ≤
      (eLpNorm (fun x : ℝ => (U x - Ubar).norm) ⊤ volume).toReal :=
    ENNReal.toReal_mono hBV.1 hLinf_le
  have h2 : (eulerTV V Set.univ).toReal ≤ (eulerTV U (Set.Icc 0 1)).toReal + 2 * δ := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hBV.2.1, ENNReal.ofReal_ne_top⟩) hTV_le
    rwa [ENNReal.toReal_add hBV.2.1 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h
  linarith [hBV.2.2]

private lemma eVariationOn_fract_Icc_le (g : ℝ → ℝ) :
    eVariationOn (fun x => g (Int.fract x)) (Set.Icc 0 1) ≤ 2 * eVariationOn g Set.univ := by
  refine eVariationOn_le_of_fin (fun x => g (Int.fract x)) fun n u hu_mono hu_mem => ?_
  by_cases hn0 : n = 0
  · subst hn0; simp
  · by_cases hlast : u (Fin.last n) < 1
    · have hall : ∀ i : Fin (n + 1), Int.fract (u i) = u i := fun i => by
        have hlt : u i < 1 := lt_of_le_of_lt (hu_mono (Fin.le_last i)) hlast
        have hfl : ⌊u i⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact (hu_mem i).1, by push_cast; linarith⟩
        unfold Int.fract; rw [hfl]; push_cast; ring
      have heq : (∑ i : Fin n, edist (g (Int.fract (u i.succ))) (g (Int.fract (u i.castSucc)))) =
          ∑ i : Fin n, edist (g (u i.succ)) (g (u i.castSucc)) :=
        Finset.sum_congr rfl fun i _ => by rw [hall, hall]
      rw [heq, two_mul]
      exact (eVariationOn_sum_fin_le g hu_mono (fun _ => Set.mem_univ _)).trans le_self_add
    · have hge1 : u (Fin.last n) = 1 := le_antisymm (hu_mem _).2 (not_lt.mp hlast)
      let S := Finset.univ.filter (fun i : Fin (n + 1) => u i = 1)
      have hSne : S.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge1⟩⟩
      let j0 : Fin (n + 1) := S.min' hSne
      have hj0_eq : u j0 = 1 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
      have hj0_lt : ∀ i : Fin (n + 1), i < j0 → u i < 1 := fun i hi => by
        refine lt_of_le_of_ne (hu_mem i).2 fun heq => ?_
        exact not_le_of_gt hi (S.min'_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))
      have hj0_ge : ∀ i : Fin (n + 1), j0 ≤ i → u i = 1 := fun i hi =>
        le_antisymm (hu_mem i).2 (hj0_eq ▸ hu_mono hi)
      have hterm : ∀ i : Fin n,
          edist (g (Int.fract (u i.succ))) (g (Int.fract (u i.castSucc))) ≤
            (if i.succ < j0 then edist (g (u i.succ)) (g (u i.castSucc)) else 0) +
            (if i.succ = j0 then eVariationOn g Set.univ else 0) := by
        intro i
        by_cases h1 : i.succ < j0
        · rw [if_pos h1]
          have ha : Int.fract (u i.succ) = u i.succ := by
            have hlt := hj0_lt _ h1
            have hfl : ⌊u i.succ⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact (hu_mem _).1, by push_cast; linarith⟩
            unfold Int.fract; rw [hfl]; push_cast; ring
          have hb : Int.fract (u i.castSucc) = u i.castSucc := by
            have hlt := hj0_lt _ (lt_trans Fin.castSucc_lt_succ h1)
            have hfl : ⌊u i.castSucc⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact (hu_mem _).1, by push_cast; linarith⟩
            unfold Int.fract; rw [hfl]; push_cast; ring
          rw [ha, hb]; exact le_self_add
        · rw [if_neg h1, zero_add]
          by_cases h2 : i.succ = j0
          · rw [if_pos h2]
            exact eVariationOn.edist_le g (Set.mem_univ _) (Set.mem_univ _)
          · rw [if_neg h2]
            have hj_le_s : j0 ≤ i.succ := not_lt.mp h1
            have hj_lt_s : j0 < i.succ := lt_of_le_of_ne hj_le_s (Ne.symm h2)
            have hj_le_c : j0 ≤ i.castSucc := Nat.le_of_lt_succ hj_lt_s
            rw [hj0_ge _ hj_le_s, hj0_ge _ hj_le_c, edist_self]
      have hsum1 : (∑ i : Fin n, if i.succ < j0 then edist (g (u i.succ)) (g (u i.castSucc)) else 0) ≤
          eVariationOn g Set.univ := by
        by_cases hj0_pos : j0.val ≤ 1
        · have : ∀ i : Fin n, ¬ i.succ < j0 := fun i h => by simp [Fin.lt_def] at h; omega
          simp [this]
        · let q : ℕ := j0.val - 1
          let v : Fin (q + 1) → ℝ := fun r => u ⟨r.val, by omega⟩
          have hv_mono : Monotone v := fun r1 r2 hr =>
            hu_mono (show (⟨r1.val, _⟩ : Fin (n + 1)) ≤ ⟨r2.val, _⟩ from hr)
          have heq : (∑ i : Fin n, if i.succ < j0 then edist (g (u i.succ)) (g (u i.castSucc)) else 0) =
              ∑ r : Fin q, edist (g (v r.succ)) (g (v r.castSucc)) := by
            rw [← Finset.sum_filter]
            refine Finset.sum_nbij'
              (fun (i : Fin n) => if h : i.val < q then (⟨i.val, h⟩ : Fin q) else ⟨0, by omega⟩)
              (fun (r : Fin q) => (⟨r.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_ ?_
            · intro i _; exact Finset.mem_univ _
            · intro r _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.val_succ]; omega
            · intro i hi
              have h := (Finset.mem_filter.mp hi).2
              have h' : i.val < q := by simp only [Fin.lt_def, Fin.val_succ] at h; omega
              ext; simp only [dif_pos h']
            · intro r _; ext; simp only [dif_pos r.isLt]
            · intro i hi
              have h := (Finset.mem_filter.mp hi).2
              have h' : i.val < q := by simp only [Fin.lt_def, Fin.val_succ] at h; omega
              simp only [dif_pos h']; rfl
          rw [heq]
          exact eVariationOn_sum_fin_le g hv_mono (fun _ => Set.mem_univ _)
      have hsum2 : (∑ i : Fin n, if i.succ = j0 then eVariationOn g Set.univ else 0) ≤
          eVariationOn g Set.univ := by
        by_cases hex : ∃ j : Fin n, j.succ = j0
        · obtain ⟨j, hj⟩ := hex
          rw [Finset.sum_eq_single j]
          · rw [if_pos hj]
          · intro b _ hb; rw [if_neg (fun h => hb (Fin.succ_injective _ (h.trans hj.symm)))]
          · intro h; exact absurd (Finset.mem_univ j) h
        · push Not at hex; simp [hex]
      calc (∑ i : Fin n, edist (g (Int.fract (u i.succ))) (g (Int.fract (u i.castSucc))))
          ≤ (∑ i : Fin n, if i.succ < j0 then edist (g (u i.succ)) (g (u i.castSucc)) else 0) +
            (∑ i : Fin n, if i.succ = j0 then eVariationOn g Set.univ else 0) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_le_sum fun i _ => hterm i
        _ ≤ eVariationOn g Set.univ + eVariationOn g Set.univ := add_le_add hsum1 hsum2
        _ = 2 * eVariationOn g Set.univ := (two_mul _).symm

/-- **v2 Theorem 4.4(ii) Existence:** Given a $(2M+1)$-period truncation `U0M` with
`HasSmallBV Ubar U0M (δ0 / (8 * ck.CCK))` (where `δ0 ≤ ck.δCK`) and `M ≥ Λδ * T + 7/2`,
the periodic extension `Uper t x := ck.eulerSemigroup U0M t (Int.fract x)` lies in the
v2 periodic local small-BV Euler semigroup class `IsPeriodicLocalEulerSol ck T δ0 U0 Uper`
and agrees with `ck.eulerSemigroup U0M t` a.e. on `[-1, 2]` for every `t ∈ [0, T]`. -/
theorem periodic_local_euler_exists {Ubar : EulerState} {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ}
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    {T δ0 : ℝ} {M : ℕ} {U0 : ℝ → EulerState}
    (hT : 0 < T) (hδ0 : 0 < δ0) (hδ0_ck : δ0 ≤ ck.δCK)
    (hper : IsPeriodic1D 1 U0)
    (hM_cone : (|Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK) * T + 7 / 2 ≤ (M : ℝ))
    (hU0M : HasSmallBV Ubar (truncEulerM M Ubar U0) (δ0 / (8 * ck.CCK))) :
    let U0M := truncEulerM M Ubar U0
    let UM := ck.eulerSemigroup U0M
    let Uper : ℝ → ℝ → EulerState := fun t x => UM t (Int.fract x)
    IsPeriodicLocalEulerSol ck T δ0 U0 Uper ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 → UM t (x + 1) = UM t x) ∧
    (∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 → Uper t x = UM t x) := by
  intro U0M UM Uper
  let Λδ := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
  have hCCK1 : 1 ≤ ck.CCK := ck.hCCK
  have hU0M_ck : HasSmallBV Ubar U0M ck.δCK :=
    ⟨hU0M.1, hU0M.2.1, hU0M.2.2.trans (by
      have h1 : δ0 / (8 * ck.CCK) ≤ δ0 := div_le_self hδ0.le (by linarith)
      linarith)⟩
  have hUM_tv : ∀ t ≥ 0, HasSmallBV Ubar (UM t) (δ0 / 8) := fun t ht => by
    have h1 := ck.thm2_2_tv hU0M_ck t ht
    refine ⟨h1.1, h1.2.1, h1.2.2.trans ?_⟩
    have h2 := mul_le_mul_of_nonneg_left hU0M.2.2 (by linarith : 0 ≤ ck.CCK)
    have h3 : ck.CCK * (δ0 / (8 * ck.CCK)) = δ0 / 8 := by
      field_simp [(show 0 < ck.CCK by linarith).ne']
    linarith
  have hUM_ck : ∀ t ≥ 0, HasSmallBV Ubar (UM t) ck.δCK := fun t ht =>
    ⟨(hUM_tv t ht).1, (hUM_tv t ht).2.1, (hUM_tv t ht).2.2.trans (by linarith)⟩
  have hshift : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-2) 2 → UM t (x + 1) = UM t x := by
    intro t ht
    let U0M_sh := fun y => U0M (y + 1)
    have hU0M_sh_ck : HasSmallBV Ubar U0M_sh ck.δCK := by
      have h1 : eLpNorm (fun x : ℝ => (U0M_sh x - Ubar).norm) ⊤ volume =
          eLpNorm (fun x : ℝ => (U0M x - Ubar).norm) ⊤ volume := by
        have hmp := measurePreserving_add_right (volume : Measure ℝ) (1 : ℝ)
        have hm0 : AEStronglyMeasurable (fun x : ℝ => (U0M x - Ubar).norm) volume :=
          (euler_bv_norm_measurable hU0M_ck).aestronglyMeasurable
        have hmsh : AEStronglyMeasurable (fun x : ℝ => (U0M_sh x - Ubar).norm) volume :=
          ((euler_bv_norm_measurable hU0M_ck).comp (measurable_id.add measurable_const)).aestronglyMeasurable
        apply le_antisymm
        · rw [eLpNorm_exponent_top hmsh, eLpNorm_exponent_top hm0]
          refine essSup_le_of_ae_le _ ?_
          exact hmp.quasiMeasurePreserving.ae (ae_le_eLpNormEssSup (f := fun x : ℝ => (U0M x - Ubar).norm))
        · rw [eLpNorm_exponent_top hm0, eLpNorm_exponent_top hmsh]
          refine essSup_le_of_ae_le _ ?_
          have hsub := (measurePreserving_sub_right (volume : Measure ℝ) (1 : ℝ)).quasiMeasurePreserving.ae
            (ae_le_eLpNormEssSup (f := fun x : ℝ => (U0M_sh x - Ubar).norm))
          filter_upwards [hsub] with x hx
          simpa only [U0M_sh, sub_add_cancel] using hx
      have h2 : eulerTV U0M_sh Set.univ = eulerTV U0M Set.univ := by
        have hcomp : ∀ g : ℝ → ℝ, eVariationOn (fun y => g (y + 1)) Set.univ = eVariationOn g Set.univ := fun g => by
          apply le_antisymm
          · refine eVariationOn_le_of_fin (fun y => g (y + 1)) fun n u hum _ => ?_
            exact eVariationOn_sum_fin_le g (p := fun i => u i + 1)
              (fun a b hab => add_le_add (hum hab) le_rfl) (fun _ => Set.mem_univ _)
          · refine eVariationOn_le_of_fin g fun n u hum _ => ?_
            have h := eVariationOn_sum_fin_le (fun y => g (y + 1)) (p := fun i => u i - 1)
              (fun a b hab => sub_le_sub_right (hum hab) 1) (fun _ => Set.mem_univ _)
            simpa only [sub_add_cancel] using h
        unfold eulerTV
        change eVariationOn (fun y => (U0M (y + 1)).ρ) Set.univ +
            eVariationOn (fun y => (U0M (y + 1)).m) Set.univ +
            eVariationOn (fun y => (U0M (y + 1)).E) Set.univ = _
        rw [hcomp (fun x => (U0M x).ρ), hcomp (fun x => (U0M x).m), hcomp (fun x => (U0M x).E)]
      refine ⟨by rw [h1]; exact hU0M_ck.1, by rw [h2]; exact hU0M_ck.2.1, ?_⟩
      unfold smallBVNorm; rw [h1, h2]; exact hU0M_ck.2.2
    have hagree0 : ∀ᵐ x : ℝ, x ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) - 1 / 2) → U0M_sh x = U0M x := by
      filter_upwards [show ∀ᵐ x : ℝ, x ≠ (M : ℝ) - 1 / 2 by rw [ae_iff]; simp] with x hne hx
      have hlt : x < (M : ℝ) - 1 / 2 := lt_of_le_of_ne hx.2 hne
      have hx1 : -(M : ℝ) - 1 / 2 ≤ x ∧ x < (M : ℝ) + 1 / 2 := ⟨hx.1, by linarith⟩
      have hx2 : -(M : ℝ) - 1 / 2 ≤ x + 1 ∧ x + 1 < (M : ℝ) + 1 / 2 := ⟨by linarith [hx.1], by linarith⟩
      simp only [U0M_sh, U0M, truncEulerM, if_pos hx1, if_pos hx2, hper x]
    have hloc := ck.thm2_2_local_unique hU0M_sh_ck hU0M_ck ht.1 hagree0
    have hsh := ck.thm2_2_shift 1 hU0M_ck t ht.1
    filter_upwards [hloc, hsh] with x hx1 hx2 hxI
    have hsub : x ∈ Set.Icc (-(M : ℝ) - 1 / 2 + Λδ * t) ((M : ℝ) - 1 / 2 - Λδ * t) := by
      have hΛδ_nn : 0 ≤ Λδ := by
        dsimp [Λδ]; unfold EulerState.soundSpeed; have := ck.hδCK; have := ck.hCCK; positivity
      have hΛt : Λδ * t ≤ Λδ * T := mul_le_mul_of_nonneg_left ht.2 hΛδ_nn
      exact ⟨by linarith [hxI.1, hM_cone, hΛt], by linarith [hxI.2, hM_cone, hΛt]⟩
    change ck.eulerSemigroup U0M t (x + 1) = ck.eulerSemigroup U0M t x
    rw [← hx2]
    exact hx1 hsub
  have hUper_eq_UM : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 → Uper t x = UM t x := by
    intro t ht
    have hsh0 := hshift t ht
    have hsh_neg : ∀ᵐ x : ℝ, x - 1 ∈ Set.Icc (-2) 2 → UM t x = UM t (x - 1) := by
      have := (measurePreserving_sub_right (volume : Measure ℝ) (1 : ℝ)).quasiMeasurePreserving.ae hsh0
      filter_upwards [this] with x hx hI
      simpa only [sub_add_cancel] using hx hI
    have hne_int : ∀ᵐ x : ℝ, x ≠ 2 := by rw [ae_iff]; simp
    filter_upwards [hsh0, hsh_neg, hne_int] with x h0 hm1 hne2 hxI
    dsimp only [Uper]
    by_cases hx0 : x < 0
    · have hfl : ⌊x⌋ = -1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hxI.1], by push_cast; linarith⟩
      have hfr : Int.fract x = x + 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
      rw [hfr]; exact h0 ⟨by linarith [hxI.1], by linarith⟩
    · push Not at hx0
      by_cases hx1 : x < 1
      · have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract x = x := by unfold Int.fract; rw [hfl]; push_cast; ring
        rw [hfr]
      · push Not at hx1
        have hx2 : x < 2 := lt_of_le_of_ne hxI.2 hne2
        have hfl : ⌊x⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        have hfr : Int.fract x = x - 1 := by unfold Int.fract; rw [hfl]; push_cast; ring
        rw [hfr]; exact (hm1 ⟨by linarith, by linarith⟩).symm
  have hUper_per : ∀ t ∈ Set.Icc 0 T, IsPeriodic1D 1 (Uper t) := fun t _ x => by
    dsimp only [Uper]; rw [Int.fract_add_one]
  have hUper_BV : ∀ t ∈ Set.Icc 0 T, HasSmallPeriodicBV Ubar (Uper t) 1 (δ0 / 4) := by
    intro t ht
    have hUMt := hUM_tv t ht.1
    have hLinf_le : eLpNorm (fun x : ℝ => (Uper t x - Ubar).norm) ⊤ volume ≤
        eLpNorm (fun x : ℝ => (UM t x - Ubar).norm) ⊤ volume := by
      have hmUM : AEStronglyMeasurable (fun x : ℝ => (UM t x - Ubar).norm) volume :=
        (euler_bv_norm_measurable hUMt).aestronglyMeasurable
      have hmUper : AEStronglyMeasurable (fun x : ℝ => (Uper t x - Ubar).norm) volume :=
        ((euler_bv_norm_measurable hUMt).comp measurable_fract).aestronglyMeasurable
      rw [eLpNorm_exponent_top hmUper, eLpNorm_exponent_top hmUM]
      refine essSup_le_of_ae_le _ ?_
      have hae_UM : ∀ᵐ x : ℝ, ‖(UM t x - Ubar).norm‖ₑ ≤
          eLpNormEssSup (fun z : ℝ => (UM t z - Ubar).norm) volume := ae_le_eLpNormEssSup
      have hall : ∀ᵐ x : ℝ, ∀ k : ℤ, ‖(UM t (x - (k : ℝ)) - Ubar).norm‖ₑ ≤
          eLpNormEssSup (fun z : ℝ => (UM t z - Ubar).norm) volume := by
        rw [ae_all_iff]; intro k
        exact (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae hae_UM
      filter_upwards [hall] with x hx
      simpa only [Uper, Int.fract] using hx ⌊x⌋
    have hLinf_nt : eLpNorm (fun x : ℝ => (Uper t x - Ubar).norm) ⊤ volume ≠ ⊤ :=
      ne_top_of_le_ne_top hUMt.1 hLinf_le
    have hTV_le : eulerTV (Uper t) (Set.Icc 0 1) ≤ 2 * eulerTV (UM t) Set.univ := by
      unfold eulerTV
      have h1 := eVariationOn_fract_Icc_le (fun x => (UM t x).ρ)
      have h2 := eVariationOn_fract_Icc_le (fun x => (UM t x).m)
      have h3 := eVariationOn_fract_Icc_le (fun x => (UM t x).E)
      calc eVariationOn (fun x => (Uper t x).ρ) (Set.Icc 0 1) +
            eVariationOn (fun x => (Uper t x).m) (Set.Icc 0 1) +
            eVariationOn (fun x => (Uper t x).E) (Set.Icc 0 1)
          ≤ 2 * eVariationOn (fun x => (UM t x).ρ) Set.univ +
            2 * eVariationOn (fun x => (UM t x).m) Set.univ +
            2 * eVariationOn (fun x => (UM t x).E) Set.univ := add_le_add (add_le_add h1 h2) h3
        _ = 2 * (eVariationOn (fun x => (UM t x).ρ) Set.univ +
            eVariationOn (fun x => (UM t x).m) Set.univ +
            eVariationOn (fun x => (UM t x).E) Set.univ) := by ring
    have hTV_nt : eulerTV (Uper t) (Set.Icc 0 1) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hUMt.2.1) hTV_le
    refine ⟨hLinf_nt, hTV_nt, ?_⟩
    have h1 : (eLpNorm (fun x : ℝ => (Uper t x - Ubar).norm) ⊤ volume).toReal ≤
        (eLpNorm (fun x : ℝ => (UM t x - Ubar).norm) ⊤ volume).toReal :=
      ENNReal.toReal_mono hUMt.1 hLinf_le
    have h2 : (eulerTV (Uper t) (Set.Icc 0 1)).toReal ≤ 2 * (eulerTV (UM t) Set.univ).toReal := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hUMt.2.1) hTV_le
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h
    have h3 : smallBVNorm Ubar (UM t) ≤ δ0 / 8 := hUMt.2.2
    unfold smallBVNorm at h3
    linarith [ENNReal.toReal_nonneg (a := eLpNorm (fun x : ℝ => (UM t x - Ubar).norm) ⊤ volume)]
  refine ⟨⟨hUper_per, hUper_BV, ?_, ?_, ?_⟩, hshift, hUper_eq_UM⟩
  · -- (3) L^1([0, 1]) time continuity
    intro t0 ht0
    have hlip : ∀ t ∈ Set.Icc 0 T,
        (∫ x in Set.Icc (0 : ℝ) 1, (Uper t x - Uper t0 x).norm) ≤
          ck.CCK * |t - t0| * (eulerTV U0M Set.univ).toReal := by
      intro t ht
      have h1 := ck.thm2_2_time_lip hU0M_ck ht0.1 ht.1
      have hae : ∀ᵐ x ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          (Uper t x - Uper t0 x).norm = (UM t x - UM t0 x).norm := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [show ∀ᵐ x : ℝ, x ≠ 1 by rw [ae_iff]; simp] with x hne hxI
        have hlt : x < 1 := lt_of_le_of_ne hxI.2 hne
        have hfl : ⌊x⌋ = 0 := Int.floor_eq_iff.mpr ⟨by push_cast; exact hxI.1, by push_cast; linarith⟩
        have hfr : Int.fract x = x := by unfold Int.fract; rw [hfl]; push_cast; ring
        simp only [Uper, hfr]
      rw [integral_congr_ae hae]
      calc (∫ x in Set.Icc (0 : ℝ) 1, (UM t x - UM t0 x).norm)
          ≤ ∫ x : ℝ, (UM t x - UM t0 x).norm :=
            setIntegral_le_integral h1.1 (Filter.Eventually.of_forall fun _ => eulerState_norm_nonneg _)
        _ ≤ ck.CCK * |t - t0| * (eulerTV U0M Set.univ).toReal := h1.2
    refine squeeze_zero_norm' (a := fun t => ck.CCK * |t - t0| * (eulerTV U0M Set.univ).toReal) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ => eulerState_norm_nonneg _)]
      exact hlip t ht
    · have hcont : Continuous (fun t : ℝ => ck.CCK * |t - t0| * (eulerTV U0M Set.univ).toReal) := by
        fun_prop
      have htend := (hcont.continuousAt (x := t0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Icc 0 T))
      simpa only [sub_self, abs_zero, mul_zero, zero_mul] using htend
  · -- (4) Initial trace Uper 0 =ᵐ U0
    have h0 := ck.thm2_2_init hU0M_ck
    have hall : ∀ᵐ x : ℝ, ∀ k : ℤ, UM 0 (x - (k : ℝ)) = U0M (x - (k : ℝ)) := by
      rw [ae_all_iff]; intro k
      exact (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae h0
    filter_upwards [hall] with x hx
    have h1 : UM 0 (Int.fract x) = U0M (Int.fract x) := hx ⌊x⌋
    dsimp only [Uper]; rw [h1]
    have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
    have hfr1 : Int.fract x < 1 := Int.fract_lt_one x
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by
      have hΛδ_nn : 0 ≤ Λδ := by
        dsimp [Λδ]; unfold EulerState.soundSpeed; have := ck.hδCK; have := ck.hCCK; positivity
      linarith [mul_nonneg hΛδ_nn hT.le]
    have hin : -(M : ℝ) - 1 / 2 ≤ Int.fract x ∧ Int.fract x < (M : ℝ) + 1 / 2 :=
      ⟨by linarith, by linarith⟩
    simp only [U0M, truncEulerM, if_pos hin]
    have := periodic1D_int hper ⌊x⌋ (Int.fract x)
    rw [Int.fract_add_floor] at this
    exact this.symm
  · -- (5) Local semigroup criterion on EVERY length-1 dependence cone [a + Λδ(t - tk), a + 1 - Λδ(t - tk)]
    intro tk htk t ht a
    let b := a + 1
    let k : ℤ := ⌊a⌋
    let a' : ℝ := a - (k : ℝ)
    let b' : ℝ := a' + 1
    have ha'0 : 0 ≤ a' := sub_nonneg.mpr (Int.floor_le a)
    have ha'1 : a' < 1 := by dsimp [a']; linarith [Int.lt_floor_add_one a]
    let Vab := truncInterval a b Ubar (Uper tk)
    let Va'b' := truncInterval a' b' Ubar (Uper tk)
    have hVab_sbv : HasSmallBV Ubar Vab ck.δCK := by
      have h1 := truncInterval_smallBV (hUper_per tk htk) (hUper_BV tk htk) a
      exact ⟨h1.1, h1.2.1, h1.2.2.trans (by linarith)⟩
    have hVa'b'_sbv : HasSmallBV Ubar Va'b' ck.δCK := by
      have h1 := truncInterval_smallBV (hUper_per tk htk) (hUper_BV tk htk) a'
      exact ⟨h1.1, h1.2.1, h1.2.2.trans (by linarith)⟩
    have hV_shift : Va'b' = fun y => Vab (y + (k : ℝ)) := by
      funext y; dsimp [Va'b', Vab, truncInterval, a', b', b]
      have hper_k : Uper tk (y + (k : ℝ)) = Uper tk y := by
        dsimp [Uper]; rw [Int.fract_add_intCast]
      have hcond : (a - (k : ℝ) ≤ y ∧ y < a - (k : ℝ) + 1) ↔ (a ≤ y + (k : ℝ) ∧ y + (k : ℝ) < a + 1) := by
        constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
      by_cases hc : a - (k : ℝ) ≤ y ∧ y < a - (k : ℝ) + 1
      · rw [if_pos hc, if_pos (hcond.mp hc), hper_k]
      · rw [if_neg hc, if_neg (mt hcond.mpr hc)]
    have hagree_a'b' : ∀ᵐ y : ℝ, y ∈ Set.Icc a' b' → Va'b' y = UM tk y := by
      filter_upwards [hUper_eq_UM tk htk, show ∀ᵐ y : ℝ, y ≠ b' by rw [ae_iff]; simp] with y hy hne hyI
      have hlt : y < b' := lt_of_le_of_ne hyI.2 hne
      have hin : y ∈ Set.Icc (-1 : ℝ) 2 := ⟨by linarith [hyI.1, ha'0], by dsimp [b'] at hyI; linarith [hyI.2, ha'1]⟩
      dsimp [Va'b', truncInterval]; rw [if_pos ⟨hyI.1, hlt⟩]; exact hy hin
    have hdt : 0 ≤ t - tk := sub_nonneg.mpr ht.1
    have hloc := ck.thm2_2_local_unique hVa'b'_sbv (hUM_ck tk htk.1) hdt hagree_a'b'
    have hsemi := ck.thm2_2_semigroup hU0M_ck htk.1 hdt (hUM_ck tk htk.1)
    have hsh := ck.thm2_2_shift (k : ℝ) hVab_sbv (t - tk) hdt
    have ht_eq : tk + (t - tk) = t := by ring
    have hUper_t := hUper_eq_UM t ⟨le_trans htk.1 ht.1, ht.2⟩
    have hcomb_y : ∀ᵐ y : ℝ, y ∈ Set.Icc (a' + Λδ * (t - tk)) (b' - Λδ * (t - tk)) →
        Uper t (y + (k : ℝ)) = ck.eulerSemigroup Vab (t - tk) (y + (k : ℝ)) := by
      filter_upwards [hloc, hsemi, hsh, hUper_t] with y hly hsy hshy huy hyI
      have hper_t : Uper t (y + (k : ℝ)) = Uper t y := by dsimp [Uper]; rw [Int.fract_add_intCast]
      have hΛδ_nn : 0 ≤ Λδ := by
        dsimp [Λδ]; unfold EulerState.soundSpeed; have := ck.hδCK; have := ck.hCCK; positivity
      have hy_in : y ∈ Set.Icc (-1 : ℝ) 2 :=
        ⟨by linarith [hyI.1, ha'0, mul_nonneg hΛδ_nn hdt],
         by dsimp [b'] at hyI; linarith [hyI.2, ha'1, mul_nonneg hΛδ_nn hdt]⟩
      have hsy' : ck.eulerSemigroup (UM tk) (t - tk) y = UM t y := by
        simpa only [UM, ht_eq] using hsy
      rw [hper_t, huy hy_in, ← hsy', ← hly hyI, hV_shift, hshy]
    have hshifted := (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae hcomb_y
    filter_upwards [hshifted] with x hx hxI
    have hxI' : x - (k : ℝ) ∈ Set.Icc (a' + Λδ * (t - tk)) (b' - Λδ * (t - tk)) := by
      dsimp [a', b', b] at hxI ⊢; exact ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    simpa only [sub_add_cancel] using hx hxI'

/-- **v2 Theorem 4.4(ii) Uniqueness (and Independence of $M$):** Any two solutions `U1, U2`
in the periodic local small-BV semigroup class `IsPeriodicLocalEulerSol ck T δ0 U0` (with
`δ0 ≤ ck.δCK`) agree a.e. on $\mathbb{R}$ for every $t \in [0, T]$. -/
theorem periodic_local_euler_unique {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ} (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    {T δ0 : ℝ} {U0 : ℝ → EulerState} {U1 U2 : ℝ → ℝ → EulerState}
    (hT : 0 < T) (hδ0 : 0 < δ0) (hδ0_ck : δ0 ≤ ck.δCK)
    (h1 : IsPeriodicLocalEulerSol ck T δ0 U0 U1)
    (h2 : IsPeriodicLocalEulerSol ck T δ0 U0 U2) :
    ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, U1 t x = U2 t x := by
  let Λδ := |Ubar.bulkVel| + Ubar.soundSpeed + ck.CCK * ck.δCK
  have hΛδ_pos : 0 < Λδ := by
    have h1 : 0 < ck.CCK * ck.δCK := mul_pos (by linarith [ck.hCCK]) ck.hδCK
    have h2 : 0 ≤ Ubar.soundSpeed := Real.sqrt_nonneg _
    dsimp [Λδ]; linarith [abs_nonneg Ubar.bulkVel]
  let τ0 : ℝ := (8 * Λδ)⁻¹
  have hτ0_pos : 0 < τ0 := inv_pos.mpr (by positivity)
  -- Single-step propagation: if U1 tk =ᵐ U2 tk, then U1 t =ᵐ U2 t for all t ∈ [tk, min T (tk + τ0)]
  have hstep : ∀ tk ∈ Set.Icc 0 T, (∀ᵐ x : ℝ, U1 tk x = U2 tk x) →
      ∀ t ∈ Set.Icc tk (min T (tk + τ0)), ∀ᵐ x : ℝ, U1 t x = U2 t x := by
    intro tk htk heq_tk t ht
    have htI : t ∈ Set.Icc tk T := ⟨ht.1, le_trans ht.2 (min_le_left _ _)⟩
    have ht_all : t ∈ Set.Icc 0 T := ⟨le_trans htk.1 ht.1, htI.2⟩
    have hdt : 0 ≤ t - tk := sub_nonneg.mpr ht.1
    have hΛdt : Λδ * (t - tk) ≤ 1 / 8 := by
      have hdt_le : t - tk ≤ τ0 := by linarith [le_trans ht.2 (min_le_right _ _)]
      calc Λδ * (t - tk) ≤ Λδ * τ0 := mul_le_mul_of_nonneg_left hdt_le hΛδ_pos.le
        _ = 1 / 8 := by dsimp [τ0]; field_simp [hΛδ_pos.ne']
    have hcone_agree : ∀ a : ℝ, ∀ᵐ x : ℝ, x ∈ Set.Icc (a + 1 / 8) (a + 7 / 8) → U1 t x = U2 t x := by
      intro a
      let V1 := truncInterval a (a + 1) Ubar (U1 tk)
      let V2 := truncInterval a (a + 1) Ubar (U2 tk)
      have hV1 : HasSmallBV Ubar V1 ck.δCK := by
        have hb := truncInterval_smallBV (h1.1 tk htk) (h1.2.1 tk htk) a
        exact ⟨hb.1, hb.2.1, hb.2.2.trans (by linarith)⟩
      have hV2 : HasSmallBV Ubar V2 ck.δCK := by
        have hb := truncInterval_smallBV (h2.1 tk htk) (h2.2.1 tk htk) a
        exact ⟨hb.1, hb.2.1, hb.2.2.trans (by linarith)⟩
      have hV_eq : ∀ᵐ x : ℝ, x ∈ Set.Icc a (a + 1) → V1 x = V2 x := by
        filter_upwards [heq_tk] with x hx _
        dsimp [V1, V2, truncInterval]; split_ifs <;> simp [hx]
      have hloc := ck.thm2_2_local_unique hV1 hV2 hdt hV_eq
      have hc1 := h1.2.2.2.2 tk htk t htI a
      have hc2 := h2.2.2.2.2 tk htk t htI a
      filter_upwards [hloc, hc1, hc2] with x hlx h1x h2x hxI
      have hsub : x ∈ Set.Icc (a + Λδ * (t - tk)) (a + 1 - Λδ * (t - tk)) :=
        ⟨by linarith [hxI.1, hΛdt], by linarith [hxI.2, hΛdt]⟩
      rw [h1x hsub, h2x hsub, hlx hsub]
    -- Cover [0, 1] by [-3/8, 3/8] (a = -1/2), [1/8, 7/8] (a = 0), and [5/8, 11/8] (a = 1/2)!
    have hA := hcone_agree (-(1 / 2 : ℝ))
    have hB := hcone_agree 0
    have hC := hcone_agree (1 / 2 : ℝ)
    have h01 : ∀ᵐ x : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → U1 t x = U2 t x := by
      filter_upwards [hA, hB, hC] with x ha hb hc hx
      by_cases h1x : x ≤ 3 / 8
      · exact ha ⟨by linarith [hx.1], by linarith⟩
      · by_cases h2x : x ≤ 7 / 8
        · exact hb ⟨by linarith, by linarith⟩
        · exact hc ⟨by linarith, by linarith [hx.2]⟩
    have hall : ∀ᵐ x : ℝ, ∀ k : ℤ, x - (k : ℝ) ∈ Set.Icc (0 : ℝ) 1 → U1 t (x - (k : ℝ)) = U2 t (x - (k : ℝ)) := by
      rw [ae_all_iff]; intro k
      exact (measurePreserving_sub_right (volume : Measure ℝ) (k : ℝ)).quasiMeasurePreserving.ae h01
    filter_upwards [hall] with x hx
    have hfr : U1 t (Int.fract x) = U2 t (Int.fract x) :=
      hx ⌊x⌋ ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    have hp1 : U1 t x = U1 t (Int.fract x) := by
      have := periodic1D_int (h1.1 t ht_all) ⌊x⌋ (Int.fract x); rwa [Int.fract_add_floor] at this
    have hp2 : U2 t x = U2 t (Int.fract x) := by
      have := periodic1D_int (h2.1 t ht_all) ⌊x⌋ (Int.fract x); rwa [Int.fract_add_floor] at this
    rw [hp1, hp2, hfr]
  -- Induction on n : ℕ covering [0, min T (n * τ0)]
  have hind : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 (min T ((n : ℝ) * τ0)), ∀ᵐ x : ℝ, U1 t x = U2 t x := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have ht0 : t = 0 := le_antisymm (le_trans ht.2 (by simpa using min_le_right T 0)) ht.1
      subst ht0
      filter_upwards [h1.2.2.2.1, h2.2.2.2.1] with x hx1 hx2
      exact hx1.trans hx2.symm
    | succ n ih =>
      intro t ht
      by_cases hle : t ≤ min T ((n : ℝ) * τ0)
      · exact ih t ⟨ht.1, hle⟩
      · push_neg at hle
        have htk_le_T : (n : ℝ) * τ0 ≤ T := by
          by_contra hgt; push_neg at hgt
          have : min T ((n : ℝ) * τ0) = T := min_eq_left hgt.le
          rw [this] at hle; linarith [le_trans ht.2 (min_le_left _ _)]
        have htk_mem : (n : ℝ) * τ0 ∈ Set.Icc 0 T := ⟨by positivity, htk_le_T⟩
        have htk_eq : ∀ᵐ x : ℝ, U1 ((n : ℝ) * τ0) x = U2 ((n : ℝ) * τ0) x :=
          ih ((n : ℝ) * τ0) ⟨by positivity, le_min htk_le_T le_rfl⟩
        have hmin_eq : min T ((n : ℝ) * τ0) = (n : ℝ) * τ0 := min_eq_right htk_le_T
        rw [hmin_eq] at hle
        have ht_le : t ≤ min T ((n : ℝ) * τ0 + τ0) := by
          have : ((n + 1 : ℕ) : ℝ) * τ0 = (n : ℝ) * τ0 + τ0 := by push_cast; ring
          rw [← this]; exact ht.2
        exact hstep ((n : ℝ) * τ0) htk_mem htk_eq t ⟨hle.le, ht_le⟩
  intro t ht
  let N : ℕ := Nat.ceil (T / τ0)
  have hNT : T ≤ (N : ℝ) * τ0 := by
    have h1 := Nat.le_ceil (T / τ0)
    exact (div_le_iff₀ hτ0_pos).mp h1
  exact hind N t ⟨ht.1, le_min ht.2 (ht.2.trans hNT)⟩

/-- **v2 Theorem 4.4(ii) Production Measure Agreement on $(0, T] \times (-1, 2)$:**
For any $C^1$ test function $\psi$ supported spatially inside $(-1, 2)$, the distributional
Euler entropy balance of `Uper` on $[0, T] \times \mathbb{R}$ equals
$\int_{[0, T] \times \mathbb{R}} \psi \, d\mathcal{P}[U_0^{(M)}]$. -/
theorem periodic_local_euler_prod_measure {Ubar : EulerState} {φ : ℝ → ℝ} {ℓ0 ϱ : ℝ}
    (ck : CK2026WholeLine Ubar φ ℓ0 ϱ)
    (ckEnt : CK2026EntropyTheory Ubar φ ℓ0 ϱ ck)
    {T : ℝ} {M : ℕ} {U0 : ℝ → EulerState} {Uper : ℝ → ℝ → EulerState}
    (hT : 0 < T)
    (hU0M_ck : HasSmallBV Ubar (truncEulerM M Ubar U0) ck.δCK)
    (hagree : ∀ t ∈ Set.Icc 0 T, ∀ᵐ x : ℝ, x ∈ Set.Icc (-1) 2 →
      Uper t x = ck.eulerSemigroup (truncEulerM M Ubar U0) t x)
    {ψ : ℝ → ℝ → ℝ} (hψ : ContDiff ℝ 1 (Function.uncurry ψ))
    (hψsupp : ∀ t x, x ∉ Set.Icc (-1 : ℝ) 2 → ψ t x = 0) :
    let U0M := truncEulerM M Ubar U0
    (∫ x : ℝ, ψ 0 x * eulerEntropy (Uper 0 x)) -
    (∫ x : ℝ, ψ T x * eulerEntropy (Uper T x)) +
    (∫ t in Set.Icc 0 T, ∫ x : ℝ,
      (deriv (fun s => ψ s x) t * eulerEntropy (Uper t x) +
       deriv (fun y => ψ t y) x * eulerEntropyFlux (Uper t x))) =
    ∫ p in (Set.Icc 0 T ×ˢ Set.univ), ψ p.1 p.2 ∂(ckEnt.eulerProdMeasure U0M) := by
  intro U0M
  let UM := ck.eulerSemigroup U0M
  have hK : ∃ K > 0, ∀ t x, K < |x| → ψ t x = 0 :=
    ⟨3, by norm_num, fun t x hx => hψsupp t x fun hI => by
      have : |x| ≤ 2 := abs_le.mpr ⟨by linarith [hI.1], hI.2⟩
      linarith⟩
  have hid := ckEnt.thm18_2_dist_identity hU0M_ck hT hψ hK
  have hzero_dt : ∀ t x, x ∉ Set.Icc (-1 : ℝ) 2 → deriv (fun s => ψ s x) t = 0 := by
    intro t x hx
    have hconst : (fun s => ψ s x) = fun _ => (0 : ℝ) := funext fun s => hψsupp s x hx
    rw [hconst, deriv_const]
  have hzero_dx : ∀ t x, x ∉ Set.Icc (-1 : ℝ) 2 → deriv (fun y => ψ t y) x = 0 := by
    intro t x hx
    have hopen : IsOpen ((Set.Icc (-1 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
    have hev : (fun y => ψ t y) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy => hψsupp t y hy
    rw [hev.deriv_eq, deriv_const]
  have hI0 : (∫ x : ℝ, ψ 0 x * eulerEntropy (Uper 0 x)) =
      ∫ x : ℝ, ψ 0 x * eulerEntropy (UM 0 x) := by
    refine integral_congr_ae ?_
    filter_upwards [hagree 0 ⟨le_rfl, hT.le⟩] with x hx
    by_cases hI : x ∈ Set.Icc (-1 : ℝ) 2
    · rw [hx hI]
    · rw [hψsupp 0 x hI, zero_mul, zero_mul]
  have hIT : (∫ x : ℝ, ψ T x * eulerEntropy (Uper T x)) =
      ∫ x : ℝ, ψ T x * eulerEntropy (UM T x) := by
    refine integral_congr_ae ?_
    filter_upwards [hagree T ⟨hT.le, le_rfl⟩] with x hx
    by_cases hI : x ∈ Set.Icc (-1 : ℝ) 2
    · rw [hx hI]
    · rw [hψsupp T x hI, zero_mul, zero_mul]
  have hIt : (∫ t in Set.Icc 0 T, ∫ x : ℝ,
      (deriv (fun s => ψ s x) t * eulerEntropy (Uper t x) +
       deriv (fun y => ψ t y) x * eulerEntropyFlux (Uper t x))) =
      ∫ t in Set.Icc 0 T, ∫ x : ℝ,
      (deriv (fun s => ψ s x) t * eulerEntropy (UM t x) +
       deriv (fun y => ψ t y) x * eulerEntropyFlux (UM t x)) := by
    refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
    refine integral_congr_ae ?_
    filter_upwards [hagree t ht] with x hx
    by_cases hI : x ∈ Set.Icc (-1 : ℝ) 2
    · rw [hx hI]
    · rw [hzero_dt t x hI, hzero_dx t x hI]; ring
  rw [hI0, hIT, hIt]
  exact hid

end HardSphereEuler

