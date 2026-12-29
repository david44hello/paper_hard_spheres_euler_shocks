-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.GaussLowerAndGluing
public import HardSphereEuler.Proofs.KernelAndBoost
import Mathlib

/-!
# Section 5.1–5.2: Boltzmann–Grad Rescaling (Prop. 5.1), Moment Upgrade (Prop. 5.2), and Empirical Fluid Fields (Prop. 5.3(i))

- `prop_gc_initial_dominance`: Grand-canonical initial dominance $\tilde f_s(0, z_s) \le \prod_{j=1}^s n_0(z_j)$
  genuinely proved from DHM Def. 1.3's explicit hard-core configuration integral series `gcConfigWeight`
  by proving `Fin.append z w ∈ hardSphereDomain (s + n) εHS → w ∈ hardSphereDomain n εHS` (eq. 5.8).
- `prop_dhm_exclusion_bound`: Hard-core exclusion integral bound $\le 5 s^2 \varepsilon_{\mathrm{HS}}^3$
  (Prop. 5.1, eq. 5.3).
- `prop_moment_upgrade` (Proposition 5.2, eqs. 5.5–5.7): Quantitative $(1 + |v|^2)$,
  diagonal $(1 + |v|^4)/\bar N$, and $(1 + |v_1|^2)(1 + |v_2|^2)$ moment upgrades from exact
  conservation of $H_N$ and $\widetilde H_N^2 = (N + H_N)^2$ via Scheffé tail splitting at
  $V_{\mathrm{cut}} = \sqrt{(\theta/\beta_{\mathrm{DHM}})|\log \varepsilon_{\mathrm{HS}}|}$,
  for arbitrary positive $\alpha \ge \alpha_0 > 0$.
- `prop_emp_fields_L2` & `prop_emp_fields_chebyshev` (Proposition 5.3(i), eq. 5.10): Genuine
  `Measurable` + `Integrable` $L^2$ empirical variance bound for untruncated empirical fluid
  fields and Chebyshev probability bound; Proposition 5.3(ii) (expected spacetime $L^1$
  convergence of coarse-grained empirical fields and projected empirical entropy balance,
  eq. 5.11) is omitted.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

/-- **Proposition 5.2, Step 1 (Grand-canonical initial dominance, eq. 5.8).**
Genuinely proved from DHM Definition 1.3's explicit hard-core configuration integral series
`gcConfigWeight` by monotonicity of the non-overlap indicator
$\mathbf{1}_{\mathcal{D}_{s+n}}(z, w) \le \mathbf{1}_{\mathcal{D}_n}(w)$. -/
theorem prop_gc_initial_dominance {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (hn0 : ∀ x v, 0 ≤ n0 x v) (s : ℕ) (z : Fin s → Vel × Vel) :
    0 ≤ D.corrFn s 0 z ∧ D.corrFn s 0 z ≤ ∏ j : Fin s, n0 (z j).1 (z j).2 := by
  have hnn : 0 ≤ D.corrFn s 0 z := dhm.corrFn_nonneg s 0 ⟨le_rfl, htFin⟩ z
  refine ⟨hnn, ?_⟩
  have hprod_nn : 0 ≤ ∏ j : Fin s, n0 (z j).1 (z j).2 :=
    Finset.prod_nonneg (fun j _ => hn0 _ _)
  -- Step 1: Show gcConfigWeight ... s z ≤ gcConfigWeight ... 0 Fin.elim0 via D_{s+n} ⊆ D_n.
  have hdom : gcConfigWeight n0 D.εHS D.Nbar s z ≤
      gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0 := by
    unfold gcConfigWeight
    refine tsum_le_tsum fun n => ?_
    gcongr with w
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso
      apply h2
      refine ⟨h1.1, ?_⟩
      intro i j hij
      have hcast : ∀ k : Fin (0 + n),
          Fin.append Fin.elim0 w k = w (k.cast (Nat.zero_add n)) := by
        intro k
        have hk : k = Fin.natAdd 0 (k.cast (Nat.zero_add n)) := by
          ext; simp
        conv_lhs => rw [hk]
        exact Fin.append_right Fin.elim0 w (k.cast (Nat.zero_add n))
      rw [hcast i, hcast j]
      let i' : Fin (s + n) := Fin.natAdd s (i.cast (Nat.zero_add n))
      let j' : Fin (s + n) := Fin.natAdd s (j.cast (Nat.zero_add n))
      have hij' : i' ≠ j' := by
        intro heq
        apply hij
        have hval := congrArg Fin.val heq
        simp only [i', j', Fin.val_natAdd, Fin.val_cast] at hval
        ext; omega
      have hspec := h1.2 i' j' hij'
      rwa [Fin.append_right z w, Fin.append_right z w] at hspec
    · exact zero_le
    · exact le_rfl
  -- Step 2: Divide by Z = gcConfigWeight ... 0 Fin.elim0 (0 < Z < ⊤) to get ratio ≤ 1.
  have hratio : gcConfigWeight n0 D.εHS D.Nbar s z /
      gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0 ≤ 1 := by
    calc gcConfigWeight n0 D.εHS D.Nbar s z /
          gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0
        ≤ gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0 /
          gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0 :=
          ENNReal.div_le_div_right hdom _
      _ = 1 := ENNReal.div_self dhm.gc_Z_pos.ne' dhm.gc_Z_ne_top
  -- Step 3: Conclude ENNReal.ofReal (D.corrFn s 0 z) ≤ ENNReal.ofReal (∏ n0).
  have hofReal : ENNReal.ofReal (D.corrFn s 0 z) ≤
      ENNReal.ofReal (∏ j : Fin s, n0 (z j).1 (z j).2) := by
    rw [dhm.gc_init_series s z,
        ENNReal.ofReal_prod_of_nonneg (fun j _ => hn0 _ _)]
    calc (∏ j : Fin s, ENNReal.ofReal (n0 (z j).1 (z j).2)) *
          (gcConfigWeight n0 D.εHS D.Nbar s z /
            gcConfigWeight n0 D.εHS D.Nbar 0 Fin.elim0)
        ≤ (∏ j : Fin s, ENNReal.ofReal (n0 (z j).1 (z j).2)) * 1 := by gcongr
      _ = ∏ j : Fin s, ENNReal.ofReal (n0 (z j).1 (z j).2) := mul_one _
  exact (ENNReal.ofReal_le_ofReal_iff hprod_nn).mp hofReal

private lemma torusDist_symm (x y : Vel) : torusDist x y = torusDist y x := by
  unfold torusDist
  let e : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := Equiv.neg (Fin 3 → ℤ)
  rw [← e.iInf_comp]
  refine iInf_congr fun k => ?_
  have h : x - y - WithLp.toLp 2 (fun i : Fin 3 => ((e k i : ℤ) : ℝ)) =
      -(y - x - WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))) := by
    ext i
    simp only [e, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, PiLp.sub_apply, PiLp.neg_apply,
      PiLp.toLp_apply]
    ring
  rw [h, norm_neg]

private lemma measurable_torusDist : Measurable (fun p : Vel × Vel => torusDist p.1 p.2) := by
  unfold torusDist
  refine Measurable.iInf fun k => ?_
  have hc : Continuous (fun p : Vel × Vel =>
      ‖p.1 - p.2 - WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖) := by
    fun_prop
  exact hc.measurable

private lemma torusDist_lt_iff (x y : Vel) (r : ℝ) :
    torusDist x y < r ↔ ∃ k : Fin 3 → ℤ, ‖x - y - WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖ < r := by
  unfold torusDist
  have hbdd : BddBelow (Set.range (fun k : Fin 3 → ℤ =>
      ‖x - y - WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))‖)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact norm_nonneg _⟩
  exact ciInf_lt_iff hbdd

private lemma measurableSet_unitCube3 : MeasurableSet unitCube3 := by
  unfold unitCube3
  have : {x : Vel | ∀ i : Fin 3, 0 ≤ x i ∧ x i < 1} =
      ⋂ i : Fin 3, (fun x : Vel => x i) ⁻¹' Set.Ico 0 1 := by
    ext x; simp [Set.mem_Ico]
  rw [this]
  exact MeasurableSet.iInter fun i =>
    measurableSet_Ico.preimage (EuclideanSpace.proj i).continuous.measurable

private lemma volume_torus_ball_le {y : Vel} {r : ℝ} (hr0 : 0 < r) :
    volume {x : Vel | x ∈ unitCube3 ∧ torusDist x y < r} ≤
      ENNReal.ofReal (r ^ 3 * (Real.pi * 4 / 3)) := by
  let lat : (Fin 3 → ℤ) → Vel := fun k => WithLp.toLp 2 (fun i : Fin 3 => (k i : ℝ))
  let S : (Fin 3 → ℤ) → Set Vel := fun k => {x | x ∈ unitCube3 ∧ ‖x - y - lat k‖ < r}
  let T : (Fin 3 → ℤ) → Set Vel := fun k => {w | w + lat k ∈ unitCube3 ∧ ‖w - y‖ < r}
  have hsub : {x : Vel | x ∈ unitCube3 ∧ torusDist x y < r} ⊆ ⋃ k, S k := by
    intro x hx
    rw [Set.mem_iUnion]
    obtain ⟨k, hk⟩ := (torusDist_lt_iff x y r).mp hx.2
    exact ⟨k, hx.1, hk⟩
  have hST : ∀ k, volume (S k) = volume (T k) := by
    intro k
    have hpre : T k = (fun w => w + lat k) ⁻¹' S k := by
      ext w
      simp only [Set.mem_preimage, S, T, Set.mem_setOf_eq]
      have : w + lat k - y - lat k = w - y := by abel
      rw [this]
    rw [hpre]
    exact (measure_preimage_add_right volume (lat k) (S k)).symm
  have hT_meas : ∀ k, MeasurableSet (T k) := by
    intro k
    have h1 : MeasurableSet {w : Vel | w + lat k ∈ unitCube3} :=
      measurableSet_unitCube3.preimage (continuous_id.add continuous_const).measurable
    have h2 : MeasurableSet {w : Vel | ‖w - y‖ < r} :=
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).measurableSet
    exact h1.inter h2
  have hT_disj : Pairwise (Function.onFun Disjoint T) := by
    intro k1 k2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    apply hne
    funext i
    have h1 := hw1.1 i
    have h2 := hw2.1 i
    simp only [lat, PiLp.add_apply, PiLp.toLp_apply] at h1 h2
    have hlt1 : ((k1 i : ℤ) : ℝ) < ((k2 i : ℤ) : ℝ) + 1 := by linarith
    have hlt2 : ((k2 i : ℤ) : ℝ) < ((k1 i : ℤ) : ℝ) + 1 := by linarith
    have hi1 : k1 i < k2 i + 1 := by exact_mod_cast hlt1
    have hi2 : k2 i < k1 i + 1 := by exact_mod_cast hlt2
    omega
  have hT_ball : (⋃ k, T k) ⊆ Metric.ball y r := by
    intro w hw
    rw [Set.mem_iUnion] at hw
    obtain ⟨k, hk⟩ := hw
    rw [Metric.mem_ball, dist_eq_norm]
    exact hk.2
  calc volume {x : Vel | x ∈ unitCube3 ∧ torusDist x y < r}
      ≤ volume (⋃ k, S k) := measure_mono hsub
    _ ≤ ∑' k, volume (S k) := measure_iUnion_le S
    _ = ∑' k, volume (T k) := by simp_rw [hST]
    _ = volume (⋃ k, T k) := (measure_iUnion hT_disj hT_meas).symm
    _ ≤ volume (Metric.ball y r) := measure_mono hT_ball
    _ = ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) :=
        EuclideanSpace.volume_ball_fin_three y r
    _ = ENNReal.ofReal (r ^ 3 * (Real.pi * 4 / 3)) := by
        rw [← ENNReal.ofReal_pow hr0.le, ← ENNReal.ofReal_mul (pow_nonneg hr0.le 3)]

private lemma measurePreserving_prodProdProdComm {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [SigmaFinite μα] [SigmaFinite μβ] [SigmaFinite μγ] [SigmaFinite μδ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  let e : (α × β) × (γ × δ) → (α × γ) × (β × δ) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  have he_meas : Measurable e := by fun_prop
  refine ⟨he_meas, ?_⟩
  symm
  refine Measure.prod_eq fun A B hA hB => ?_
  rw [Measure.map_apply he_meas (hA.prod hB)]
  rw [← lintegral_indicator_one (he_meas (hA.prod hB))]
  rw [lintegral_prod _ (measurable_one.indicator (he_meas (hA.prod hB))).aemeasurable]
  have h1 : ∀ a b c d,
      (e ⁻¹' (A ×ˢ B)).indicator (fun _ => (1 : ℝ≥0∞)) ((a, b), (c, d)) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) (a, c) * B.indicator (fun _ => (1 : ℝ≥0∞)) (b, d) := by
    intro a b c d
    by_cases ha : (a, c) ∈ A <;> by_cases hb : (b, d) ∈ B <;>
      simp [e, ha, hb]
  have hmA : Measurable (A.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_one.indicator hA
  have hmB : Measurable (B.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_one.indicator hB
  trans (∫⁻ ab, (∫⁻ c, A.indicator (fun _ => (1 : ℝ≥0∞)) (ab.1, c) *
      (∫⁻ d, B.indicator (fun _ => (1 : ℝ≥0∞)) (ab.2, d) ∂μδ) ∂μγ) ∂(μα.prod μβ))
  · refine lintegral_congr fun ab => ?_
    rw [lintegral_prod (fun y : γ × δ => (e ⁻¹' (A ×ˢ B)).indicator (1 : ((α × β) × (γ × δ)) → ℝ≥0∞) (ab, y))
      ((measurable_one.indicator (he_meas (hA.prod hB))).comp
        measurable_prodMk_left).aemeasurable]
    refine lintegral_congr fun c => ?_
    simp_rw [show ∀ d, (e ⁻¹' (A ×ˢ B)).indicator (1 : ((α × β) × (γ × δ)) → ℝ≥0∞) (ab, (c, d)) =
      A.indicator (fun _ => (1 : ℝ≥0∞)) (ab.1, c) * B.indicator (fun _ => (1 : ℝ≥0∞)) (ab.2, d)
      from fun d => h1 ab.1 ab.2 c d]
    exact lintegral_const_mul _ (hmB.comp measurable_prodMk_left)
  trans (∫⁻ ab, (∫⁻ c, A.indicator (fun _ => (1 : ℝ≥0∞)) (ab.1, c) ∂μγ) *
      (∫⁻ d, B.indicator (fun _ => (1 : ℝ≥0∞)) (ab.2, d) ∂μδ) ∂(μα.prod μβ))
  · refine lintegral_congr fun ab => ?_
    exact lintegral_mul_const _ (hmA.comp measurable_prodMk_left)
  rw [lintegral_prod (fun ab : α × β =>
    (∫⁻ c, A.indicator (fun _ => (1 : ℝ≥0∞)) (ab.1, c) ∂μγ) *
      (∫⁻ d, B.indicator (fun _ => (1 : ℝ≥0∞)) (ab.2, d) ∂μδ))
    ((hmA.lintegral_prod_right'.comp measurable_fst).mul
      (hmB.lintegral_prod_right'.comp measurable_snd)).aemeasurable]
  trans (∫⁻ a, (∫⁻ c, A.indicator (fun _ => (1 : ℝ≥0∞)) (a, c) ∂μγ) *
      (∫⁻ b, ∫⁻ d, B.indicator (fun _ => (1 : ℝ≥0∞)) (b, d) ∂μδ ∂μβ) ∂μα)
  · refine lintegral_congr fun a => ?_
    dsimp only
    exact lintegral_const_mul _ hmB.lintegral_prod_right'
  rw [lintegral_mul_const _ hmA.lintegral_prod_right']
  rw [← lintegral_prod _ hmA.aemeasurable, ← lintegral_prod _ hmB.aemeasurable]
  simp [lintegral_indicator, hA, hB]

private lemma measurePreserving_arrowProd_vel :
    ∀ s : ℕ, MeasurePreserving
      (MeasurableEquiv.arrowProdEquivProdArrow Vel Vel (Fin s))
      (volume : Measure (Fin s → Vel × Vel))
      ((volume : Measure (Fin s → Vel)).prod (volume : Measure (Fin s → Vel)))
  | 0 => by
      let e := MeasurableEquiv.arrowProdEquivProdArrow Vel Vel (Fin 0)
      refine ⟨e.measurable, ?_⟩
      symm
      refine Measure.prod_eq fun A B hA hB => ?_
      rw [Measure.map_apply e.measurable (hA.prod hB)]
      have huniq : ∀ x : Fin 0 → Vel, x = Fin.elim0 := fun x => funext fun i => Fin.elim0 i
      by_cases hA0 : Fin.elim0 ∈ A <;> by_cases hB0 : Fin.elim0 ∈ B
      · have hA1 : A = Set.univ := Set.eq_univ_of_forall fun x => by rwa [huniq x]
        have hB1 : B = Set.univ := Set.eq_univ_of_forall fun x => by rwa [huniq x]
        subst hA1; subst hB1
        have h0 : (volume : Measure (Fin 0 → Vel × Vel)) Set.univ = 1 := by
          change Measure.pi (fun _ : Fin 0 => (volume : Measure (Vel × Vel))) Set.univ = 1
          simp [Measure.pi_univ]
        have h1 : (volume : Measure (Fin 0 → Vel)) Set.univ = 1 := by
          change Measure.pi (fun _ : Fin 0 => (volume : Measure Vel)) Set.univ = 1
          simp [Measure.pi_univ]
        simp [h0, h1]
      · have hB1 : B = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hB0 (by rwa [← huniq x])
        subst hB1; simp
      · have hA1 : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hA0 (by rwa [← huniq x])
        subst hA1; simp
      · have hA1 : A = ∅ := Set.eq_empty_of_forall_notMem fun x hx => hA0 (by rwa [← huniq x])
        subst hA1; simp
  | s + 1 => by
      have ih := measurePreserving_arrowProd_vel s
      have h1 : MeasurePreserving
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0)
          (volume : Measure (Fin (s + 1) → Vel × Vel))
          (((volume : Measure Vel).prod (volume : Measure Vel)).prod
            (volume : Measure (Fin s → Vel × Vel))) := by
        simpa only [Measure.volume_eq_prod] using
          volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0
      have : SigmaFinite (volume : Measure (Vel × Vel)) := by
        rw [Measure.volume_eq_prod]; infer_instance
      have : SigmaFinite (volume : Measure (Fin s → Vel × Vel)) := by
        change SigmaFinite (Measure.pi (fun _ : Fin s => (volume : Measure (Vel × Vel))))
        infer_instance
      have h2 := (MeasurePreserving.id ((volume : Measure Vel).prod (volume : Measure Vel))).prod ih
      have h3 := measurePreserving_prodProdProdComm
        (volume : Measure Vel) (volume : Measure Vel)
        (volume : Measure (Fin s → Vel)) (volume : Measure (Fin s → Vel))
      have h4 := (volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0).symm.prod
        (volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0).symm
      have hcomp := ((h4.comp h3).comp h2).comp h1
      have heq :
          (((Prod.map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0).symm
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0).symm ∘
          (fun p : (Vel × Vel) × ((Fin s → Vel) × (Fin s → Vel)) =>
            ((p.1.1, p.2.1), (p.1.2, p.2.2)))) ∘
          Prod.map id (MeasurableEquiv.arrowProdEquivProdArrow Vel Vel (Fin s))) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel × Vel) 0)) =
          MeasurableEquiv.arrowProdEquivProdArrow Vel Vel (Fin (s + 1)) := by
        ext z i
        · refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [MeasurableEquiv.arrowProdEquivProdArrow, Fin.tail]
        · refine Fin.cases ?_ (fun j => ?_) i <;>
            simp [MeasurableEquiv.arrowProdEquivProdArrow, Fin.tail]
      simpa only [heq] using hcomp

private lemma integrable_fintype_prod_vel {f : Vel → ℝ} (hf : Integrable f) :
    ∀ m : ℕ, Integrable (fun x : Fin m → Vel => ∏ j : Fin m, f (x j))
  | 0 => by
      have hfin : IsFiniteMeasure (volume : Measure (Fin 0 → Vel)) := by
        constructor; simp [Measure.pi_univ]
      simpa using (integrable_const (1 : ℝ))
  | m + 1 => by
      have ih := integrable_fintype_prod_vel hf m
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Vel) 0
      have hprod : Integrable (fun p : Vel × (Fin m → Vel) => f p.1 * ∏ j : Fin m, f (p.2 j)) :=
        hf.mul_prod ih
      have hcomp := (hmp.integrable_comp_emb
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Vel) 0).measurableEmbedding).mpr hprod
      convert hcomp using 1
      ext x
      rw [Fin.prod_univ_succ]
      rfl

private lemma integral_fintype_prod_vel_le :
    ∀ (s : ℕ) (f : Fin s → Vel → ℝ), (∀ i v, 0 ≤ f i v) →
      (∫ v : Fin s → Vel, ∏ i : Fin s, f i (v i)) ≤ ∏ i : Fin s, ∫ v : Vel, f i v
  | 0, f, _ => by
      have h1 : (volume : Measure (Fin 0 → Vel)) Set.univ = 1 := by
        change Measure.pi (fun _ : Fin 0 => (volume : Measure Vel)) Set.univ = 1
        simp [Measure.pi_univ]
      simp [Measure.real, h1]
  | s + 1, f, hf0 => by
      by_cases hint : Integrable (fun v : Fin (s + 1) → Vel => ∏ i : Fin (s + 1), f i (v i))
      · have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0
        have heq : (∫ v : Fin (s + 1) → Vel, ∏ i : Fin (s + 1), f i (v i)) =
            ∫ p : Vel × (Fin s → Vel),
              f 0 p.1 * ∏ j : Fin s, f j.succ (p.2 j) := by
          rw [← hmp.integral_comp']
          congr 1; ext v
          rw [Fin.prod_univ_succ]
          rfl
        have hint' : Integrable (fun p : Vel × (Fin s → Vel) =>
            f 0 p.1 * ∏ j : Fin s, f j.succ (p.2 j)) := by
          refine (hmp.integrable_comp_emb
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) => Vel) 0).measurableEmbedding).mp ?_
          convert hint using 1
          ext v
          simp only [Function.comp_apply]
          rw [Fin.prod_univ_succ]; rfl
        rw [heq, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hint']
        simp_rw [integral_const_mul]
        rw [integral_mul_const]
        rw [Fin.prod_univ_succ]
        refine mul_le_mul_of_nonneg_left
          (integral_fintype_prod_vel_le s (fun j => f j.succ) (fun j v => hf0 j.succ v))
          (integral_nonneg (hf0 0))
      · rw [integral_undef hint]
        exact Finset.prod_nonneg (fun i _ => integral_nonneg (hf0 i))

/-- **Proposition 5.1 (Hard-core exclusion removal bound, eq. 5.3).**
Removing $\mathbf{1}_{\mathcal{D}_s}$ from $n(\tilde t)^{\otimes s}$ in $L^1((\mathbb{T}^3 \times \mathbb{R}^3)^s)$
costs at most $5 s^2 \varepsilon_{\mathrm{HS}}^3$ whenever $\int \rho_n = 1$ and $\|\rho_n\|_\infty \le 2$. -/
theorem prop_dhm_exclusion_bound {n : Vel → Vel → ℝ} {εHS : ℝ} {s : ℕ}
    (hε : 0 < εHS) (hε1 : εHS < 1 / 2)
    (hn_nonneg : ∀ x v, 0 ≤ n x v)
    (hn_mass : (∫ x in unitCube3, ∫ v : Vel, n x v) = 1)
    (hn_rho : ∀ x ∈ unitCube3, (∫ v : Vel, n x v) ≤ 2) :
    (∫ z : Fin s → Vel × Vel,
      (if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
       then ∏ i : Fin s, n (z i).1 (z i).2 else 0)) ≤ 5 * (s : ℝ) ^ 2 * εHS ^ 3 := by
  let F : (Fin s → Vel × Vel) → ℝ := fun z =>
    if (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
    then ∏ i : Fin s, n (z i).1 (z i).2 else 0
  change (∫ z, F z) ≤ 5 * (s : ℝ) ^ 2 * εHS ^ 3
  by_cases hF_int : Integrable F
  · let ρ : Vel → ℝ := fun x => ∫ v : Vel, n x v
    have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => integral_nonneg (hn_nonneg x)
    have hρ_intOn : IntegrableOn ρ unitCube3 volume := by
      by_contra hni
      have h0 : (∫ x in unitCube3, ρ x) = 0 := integral_undef hni
      linarith [hn_mass]
    let ρc : Vel → ℝ := unitCube3.indicator ρ
    have hρc_int : Integrable ρc := (integrable_indicator_iff measurableSet_unitCube3).mpr hρ_intOn
    have hρc_nn : ∀ x, 0 ≤ ρc x := fun x => Set.indicator_nonneg (fun _ _ => hρ_nn _) x
    have hρc_mass : (∫ x : Vel, ρc x) = 1 := by
      rw [integral_indicator measurableSet_unitCube3]
      exact hn_mass
    let P : Finset (Fin s × Fin s) := Finset.univ.filter (fun p => p.1 < p.2)
    let Ep : Fin s × Fin s → Set (Fin s → Vel × Vel) := fun p =>
      {z | (∀ i, (z i).1 ∈ unitCube3) ∧ torusDist (z p.1).1 (z p.2).1 < εHS}
    have hEp_meas : ∀ p, MeasurableSet (Ep p) := by
      intro p
      have h1 : MeasurableSet {z : Fin s → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} := by
        have : {z : Fin s → Vel × Vel | ∀ i, (z i).1 ∈ unitCube3} =
            ⋂ i : Fin s, (fun z : Fin s → Vel × Vel => (z i).1) ⁻¹' unitCube3 := by
          ext z; simp
        rw [this]
        exact MeasurableSet.iInter fun i =>
          measurableSet_unitCube3.preimage (measurable_fst.comp (measurable_pi_apply i))
      have h2 : MeasurableSet {z : Fin s → Vel × Vel | torusDist (z p.1).1 (z p.2).1 < εHS} :=
        measurableSet_Iio.preimage (measurable_torusDist.comp
          ((measurable_fst.comp (measurable_pi_apply p.1)).prodMk
            (measurable_fst.comp (measurable_pi_apply p.2))))
      exact h1.inter h2
    have hF_nn : ∀ z, 0 ≤ F z := by
      intro z; dsimp only [F]; split_ifs
      · exact Finset.prod_nonneg (fun i _ => hn_nonneg _ _)
      · exact le_rfl
    have hF_le_sum : ∀ z, F z ≤ ∑ p ∈ P, (Ep p).indicator F z := by
      intro z
      by_cases hz : (∀ i, (z i).1 ∈ unitCube3) ∧ z ∉ hardSphereDomain s εHS
      · have hex : ∃ p ∈ P, z ∈ Ep p := by
          unfold hardSphereDomain at hz
          simp only [Set.mem_setOf_eq, not_forall, not_le] at hz
          obtain ⟨i, j, hij, hlt⟩ := hz.2
          rcases lt_or_gt_of_ne hij with h | h
          · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hz.1, hlt⟩
          · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hz.1, ?_⟩
            rwa [torusDist_symm]
        obtain ⟨p0, hp0, hz0⟩ := hex
        calc F z = (Ep p0).indicator F z := (Set.indicator_of_mem hz0 F).symm
          _ ≤ ∑ p ∈ P, (Ep p).indicator F z :=
              Finset.single_le_sum (fun p _ => Set.indicator_nonneg (fun _ _ => hF_nn _) z) hp0
      · have h0 : F z = 0 := if_neg hz
        rw [h0]
        exact Finset.sum_nonneg (fun p _ => Set.indicator_nonneg (fun _ _ => hF_nn _) z)
    have hpair_bound : ∀ p ∈ P,
        (∫ z, (Ep p).indicator F z) ≤ 2 * (εHS ^ 3 * (Real.pi * 4 / 3)) := by
      intro p hp
      have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hEp_int : Integrable ((Ep p).indicator F) := hF_int.indicator (hEp_meas p)
      let e := MeasurableEquiv.arrowProdEquivProdArrow Vel Vel (Fin s)
      have hmp := measurePreserving_arrowProd_vel s
      have hpush_int : Integrable (fun xv : (Fin s → Vel) × (Fin s → Vel) =>
          (Ep p).indicator F (e.symm xv)) (volume.prod volume) :=
        (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hEp_int
      have hEq1 : (∫ z, (Ep p).indicator F z) =
          ∫ xv : (Fin s → Vel) × (Fin s → Vel), ((Ep p).indicator F) (e.symm xv) :=
        (hmp.symm.integral_comp' _).symm
      rw [hEq1, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hpush_int]
      -- Split off coordinate p.1 directly to bound ∫ x, ∫ v, ...
      cases s with
      | zero => exact Fin.elim0 p.1
      | succ m =>
        let eSucc := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Vel) p.1
        have hmpS := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => Vel) p.1
        obtain ⟨j0, hj0⟩ := Fin.exists_succAbove_eq hp_lt.ne.symm
        let H : Vel × (Fin m → Vel) → ℝ := fun q =>
          (if q.1 ∈ unitCube3 ∧ torusDist q.1 (q.2 j0) < εHS then (2 : ℝ) else 0) *
            ∏ j : Fin m, ρc (q.2 j)
        have hdom_direct : ∀ x : Fin (m + 1) → Vel,
            (∫ v : Fin (m + 1) → Vel, ((Ep p).indicator F) (e.symm (x, v))) ≤ H (eSucc x) := by
          intro x
          by_cases hx : (∀ i, x i ∈ unitCube3) ∧ torusDist (x p.1) (x p.2) < εHS
          · have hmem : ∀ v : Fin (m + 1) → Vel, e.symm (x, v) ∈ Ep p := fun v => hx
            have hnotD : ∀ v : Fin (m + 1) → Vel, e.symm (x, v) ∉ hardSphereDomain (m + 1) εHS := by
              intro v hD
              exact (not_le_of_gt hx.2) (hD p.1 p.2 hp_lt.ne)
            have heq_v : (fun v : Fin (m + 1) → Vel => ((Ep p).indicator F) (e.symm (x, v))) =
                fun v : Fin (m + 1) → Vel => ∏ i : Fin (m + 1), n (x i) (v i) := by
              ext v
              rw [Set.indicator_of_mem (hmem v)]
              dsimp only [F]
              rw [if_pos ⟨hx.1, hnotD v⟩]
              rfl
            rw [heq_v]
            have hcond : (eSucc x).1 ∈ unitCube3 ∧ torusDist (eSucc x).1 ((eSucc x).2 j0) < εHS := by
              change x p.1 ∈ unitCube3 ∧ torusDist (x p.1) (x (p.1.succAbove j0)) < εHS
              rw [hj0]
              exact ⟨hx.1 p.1, hx.2⟩
            dsimp only [H]
            rw [if_pos hcond]
            have hprod_eq : ∏ i ∈ Finset.univ.erase p.1, ρ (x i) =
                ∏ j : Fin m, ρc ((eSucc x).2 j) := by
              symm
              refine Finset.prod_nbij (fun j : Fin m => p.1.succAbove j) ?_ ?_ ?_ ?_
              · intro j _
                exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne p.1 j, Finset.mem_univ _⟩
              · intro j1 _ j2 _ h
                exact Fin.succAbove_right_injective h
              · intro i hi
                obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hi).1
                exact ⟨j, Finset.mem_univ j, rfl⟩
              · intro j _
                exact Set.indicator_of_mem (hx.1 (p.1.succAbove j)) ρ
            calc (∫ v : Fin (m + 1) → Vel, ∏ i : Fin (m + 1), n (x i) (v i))
                ≤ ∏ i : Fin (m + 1), ρ (x i) :=
                  integral_fintype_prod_vel_le (m + 1) (fun i => n (x i))
                    (fun i v => hn_nonneg (x i) v)
              _ = ρ (x p.1) * ∏ i ∈ Finset.univ.erase p.1, ρ (x i) :=
                  (Finset.mul_prod_erase Finset.univ (fun i => ρ (x i)) (Finset.mem_univ p.1)).symm
              _ = ρ (x p.1) * ∏ j : Fin m, ρc ((eSucc x).2 j) := by rw [hprod_eq]
              _ ≤ 2 * ∏ j : Fin m, ρc ((eSucc x).2 j) :=
                  mul_le_mul_of_nonneg_right (hn_rho (x p.1) (hx.1 p.1))
                    (Finset.prod_nonneg fun j _ => hρc_nn _)
          · have hnotmem : ∀ v : Fin (m + 1) → Vel, e.symm (x, v) ∉ Ep p := fun v h => hx h
            simp_rw [Set.indicator_of_notMem (hnotmem _)]
            simp only [integral_zero]
            dsimp only [H]
            split_ifs
            · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hρc_nn _)
            · simp
        -- Prove Integrable H and bound ∫ q, H q
        have hρc_prod_int : Integrable (fun y : Fin m → Vel => ∏ j : Fin m, ρc (y j)) :=
          integrable_fintype_prod_vel hρc_int m
        have hS_meas : MeasurableSet {q : Vel × (Fin m → Vel) |
            q.1 ∈ unitCube3 ∧ torusDist q.1 (q.2 j0) < εHS} := by
          have h1 : MeasurableSet {q : Vel × (Fin m → Vel) | q.1 ∈ unitCube3} :=
            measurableSet_unitCube3.preimage measurable_fst
          have h2 : MeasurableSet {q : Vel × (Fin m → Vel) | torusDist q.1 (q.2 j0) < εHS} :=
            measurableSet_Iio.preimage (measurable_torusDist.comp
              (measurable_fst.prodMk ((measurable_pi_apply j0).comp measurable_snd)))
          exact h1.inter h2
        have hS_slice_meas : ∀ y : Fin m → Vel,
            MeasurableSet {x0 : Vel | x0 ∈ unitCube3 ∧ torusDist x0 (y j0) < εHS} := by
          intro y
          exact measurableSet_unitCube3.inter
            (measurableSet_Iio.preimage (measurable_torusDist.comp
              (measurable_id.prodMk measurable_const)))
        have hH_meas : AEStronglyMeasurable H volume := by
          have h1 : Measurable (fun q : Vel × (Fin m → Vel) =>
              if q.1 ∈ unitCube3 ∧ torusDist q.1 (q.2 j0) < εHS then (2 : ℝ) else 0) :=
            Measurable.ite hS_meas measurable_const measurable_const
          exact h1.aestronglyMeasurable.mul
            (hρc_prod_int.aestronglyMeasurable.comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_snd)
        have hslice_int : ∀ y : Fin m → Vel,
            Integrable (fun x0 : Vel => H (x0, y)) ∧
            (∫ x0 : Vel, ‖H (x0, y)‖) ≤
              (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) * ∏ j : Fin m, ρc (y j) := by
          intro y
          let Sy : Set Vel := {x0 : Vel | x0 ∈ unitCube3 ∧ torusDist x0 (y j0) < εHS}
          have hvol : volume Sy ≤ ENNReal.ofReal (εHS ^ 3 * (Real.pi * 4 / 3)) :=
            volume_torus_ball_le hε
          have hfin : volume Sy < ⊤ := hvol.trans_lt ENNReal.ofReal_lt_top
          have hind_int : Integrable (Sy.indicator (fun _ : Vel => (2 : ℝ))) :=
            (integrable_indicator_iff (hS_slice_meas y)).mpr (integrableOn_const hfin.ne)
          have hHeq : (fun x0 : Vel => H (x0, y)) =
              fun x0 : Vel => Sy.indicator (fun _ : Vel => (2 : ℝ)) x0 * ∏ j : Fin m, ρc (y j) := by
            ext x0
            by_cases h : x0 ∈ unitCube3 ∧ torusDist x0 (y j0) < εHS
            · have hS : x0 ∈ Sy := h
              rw [Set.indicator_of_mem hS]; dsimp only [H]; rw [if_pos h]
            · have hS : x0 ∉ Sy := h
              rw [Set.indicator_of_notMem hS]; dsimp only [H]; rw [if_neg h]
          refine ⟨?_, ?_⟩
          · rw [hHeq]; exact hind_int.mul_const _
          · have hnn_y : 0 ≤ ∏ j : Fin m, ρc (y j) := Finset.prod_nonneg fun j _ => hρc_nn _
            have hH_nn : ∀ x0, 0 ≤ H (x0, y) := by
              intro x0; rw [congrFun hHeq x0]
              exact mul_nonneg (Set.indicator_nonneg (fun _ _ => by positivity) x0) hnn_y
            simp_rw [Real.norm_of_nonneg (hH_nn _), hHeq]
            rw [integral_mul_const, integral_indicator_const _ (hS_slice_meas y), smul_eq_mul,
              Measure.real, mul_comm (volume Sy).toReal 2]
            refine mul_le_mul_of_nonneg_right ?_ hnn_y
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol
        have hH_int : Integrable H (volume.prod volume) := by
          have hswap : MeasurePreserving Prod.swap
              ((volume : Measure (Fin m → Vel)).prod (volume : Measure Vel))
              ((volume : Measure Vel).prod (volume : Measure (Fin m → Vel))) :=
            Measure.measurePreserving_swap
          have hHswap_int : Integrable (H ∘ Prod.swap) (volume.prod volume) := by
            rw [MeasureTheory.integrable_prod_iff
              (hH_meas.comp_measurePreserving hswap)]
            refine ⟨Filter.Eventually.of_forall fun y => (hslice_int y).1, ?_⟩
            refine (hρc_prod_int.const_mul (2 * (εHS ^ 3 * (Real.pi * 4 / 3)))).mono'
              ((hH_meas.comp_measurePreserving hswap).norm.integral_prod_right') ?_
            filter_upwards with y
            rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
            exact (hslice_int y).2
          exact (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mp hHswap_int
        have hHe_int : Integrable (H ∘ eSucc) :=
          (hmpS.integrable_comp_emb eSucc.measurableEmbedding).mpr hH_int
        calc (∫ x : Fin (m + 1) → Vel, ∫ v : Fin (m + 1) → Vel,
                ((Ep p).indicator F) (e.symm (x, v)))
            ≤ ∫ x : Fin (m + 1) → Vel, H (eSucc x) :=
              integral_mono hpush_int.integral_prod_left hHe_int hdom_direct
          _ = ∫ q : Vel × (Fin m → Vel), H q ∂(volume.prod volume) := hmpS.integral_comp' H
          _ = ∫ y : Fin m → Vel, ∫ x0 : Vel, H (x0, y) := MeasureTheory.integral_prod_symm H hH_int
          _ ≤ ∫ y : Fin m → Vel,
                (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) * ∏ j : Fin m, ρc (y j) := by
              refine integral_mono hH_int.integral_prod_right
                (hρc_prod_int.const_mul _) fun y => ?_
              have hnn : ∀ x0, 0 ≤ H (x0, y) := by
                intro x0; dsimp only [H]; split_ifs
                · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ => hρc_nn _)
                · simp
              simpa only [Real.norm_of_nonneg (hnn _)] using (hslice_int y).2
          _ = (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) *
                ∫ y : Fin m → Vel, ∏ j : Fin m, ρc (y j) := integral_const_mul _ _
          _ ≤ (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) * ∏ _j : Fin m, ∫ y : Vel, ρc y := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact integral_fintype_prod_vel_le m (fun _ => ρc) (fun _ => hρc_nn)
          _ = 2 * (εHS ^ 3 * (Real.pi * 4 / 3)) := by
              simp [hρc_mass]
    have hsum_int_eq : ∀ S : Finset (Fin s × Fin s),
        Integrable (fun z => ∑ p ∈ S, (Ep p).indicator F z) ∧
        (∫ z, ∑ p ∈ S, (Ep p).indicator F z) = ∑ p ∈ S, ∫ z, (Ep p).indicator F z := by
      intro S
      induction S using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        have h1 : Integrable ((Ep a).indicator F) := hF_int.indicator (hEp_meas a)
        simp_rw [Finset.sum_cons]
        exact ⟨h1.add ih.1, by rw [integral_add h1 ih.1, ih.2]⟩
    calc (∫ z, F z)
        ≤ ∫ z, ∑ p ∈ P, (Ep p).indicator F z :=
          integral_mono hF_int (hsum_int_eq P).1 hF_le_sum
      _ = ∑ p ∈ P, ∫ z, (Ep p).indicator F z := (hsum_int_eq P).2
      _ ≤ ∑ p ∈ P, (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) :=
          Finset.sum_le_sum hpair_bound
      _ = (P.card : ℝ) * (2 * (εHS ^ 3 * (Real.pi * 4 / 3))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 5 * (s : ℝ) ^ 2 * εHS ^ 3 := by
          have hcard : 2 * P.card ≤ s * s := by
            let P' : Finset (Fin s × Fin s) := Finset.univ.filter (fun p => p.2 < p.1)
            have hdisj : Disjoint P P' := by
              rw [Finset.disjoint_filter]
              intro p _ h1 h2; exact lt_asymm h1 h2
            have hcard_eq : P.card = P'.card := by
              refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
              · intro p hp
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
              · intro p1 _ p2 _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
              · intro q hq
                exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩
            have hunion : (P ∪ P').card ≤ (Finset.univ : Finset (Fin s × Fin s)).card :=
              Finset.card_le_card (Finset.subset_univ _)
            rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq, Finset.card_univ,
              Fintype.card_prod, Fintype.card_fin] at hunion
            omega
          have hcardR : (2 : ℝ) * (P.card : ℝ) ≤ (s : ℝ) ^ 2 := by
            have : ((2 * P.card : ℕ) : ℝ) ≤ ((s * s : ℕ) : ℝ) := Nat.cast_le.mpr hcard
            push_cast at this
            nlinarith
          have hpi : Real.pi * 4 / 3 ≤ 5 := by linarith [Real.pi_lt_d2]
          have hpow : 0 ≤ εHS ^ 3 := pow_nonneg hε.le 3
          nlinarith [mul_le_mul hcardR hpi (by positivity) (by positivity)]
  · rw [integral_undef hF_int]
    positivity

private abbrev MomentPhase := Vel × Vel

private noncomputable abbrev momentMeasure : Measure MomentPhase :=
  (volume.restrict unitCube3).prod volume

private noncomputable def momentWeight (p : MomentPhase) : ℝ :=
  1 + ‖p.2‖ ^ 2

private noncomputable def momentTensor (f : MomentPhase → ℝ)
    (p : MomentPhase × MomentPhase) : ℝ :=
  f p.1 * f p.2

private noncomputable def momentE {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (f x) ∂μ

private lemma momentWeight_meas : Measurable momentWeight := by
  unfold momentWeight
  fun_prop

private lemma momentWeight_one (p : MomentPhase) : 1 ≤ momentWeight p := by
  unfold momentWeight
  exact le_add_of_nonneg_right (sq_nonneg _)

private lemma momentWeight_nn (p : MomentPhase) : 0 ≤ momentWeight p :=
  le_trans zero_le_one (momentWeight_one p)

private lemma momentTensor_meas {f : MomentPhase → ℝ} (hf : Measurable f) :
    Measurable (momentTensor f) :=
  (hf.comp measurable_fst).mul (hf.comp measurable_snd)

private lemma momentTensor_nn {f : MomentPhase → ℝ} (hf : ∀ p, 0 ≤ f p)
    (p : MomentPhase × MomentPhase) : 0 ≤ momentTensor f p :=
  mul_nonneg (hf _) (hf _)

private lemma momentE_mono {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    momentE μ f ≤ momentE μ g :=
  lintegral_mono fun x => ENNReal.ofReal_le_ofReal (h x)

private lemma momentE_eq {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) :
    momentE μ f = ENNReal.ofReal (∫ x, f x ∂μ) := by
  exact (ofReal_integral_eq_lintegral_ofReal hf (ae_of_all μ hn)).symm

private lemma momentE_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℝ} (hm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (h : momentE μ f ≠ ⊤) : Integrable f μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all μ hn)]
  exact lt_top_iff_ne_top.mpr h

private lemma momentE_const_mul {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f : X → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    momentE μ (fun x => a * f x) = ENNReal.ofReal a * momentE μ f := by
  unfold momentE
  simp_rw [ENNReal.ofReal_mul ha]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma momentE_add {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hm : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    momentE μ (fun x => f x + g x) = momentE μ f + momentE μ g := by
  unfold momentE
  simp_rw [show ∀ x, ENNReal.ofReal (f x + g x) =
      ENNReal.ofReal (f x) + ENNReal.ofReal (g x) from
    fun x => ENNReal.ofReal_add (hf x) (hg x)]
  exact lintegral_add_left hm.ennreal_ofReal _

private lemma moment_integrable_mono {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hg : Integrable g μ)
    (hm : Measurable f) (hn : ∀ x, 0 ≤ f x) (h : ∀ x, f x ≤ g x) :
    Integrable f μ := by
  apply hg.mono' hm.aestronglyMeasurable
  exact ae_of_all μ fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn x)]
    exact h x

private lemma moment_integral_one {f : MomentPhase → ℝ}
    (hf : Integrable f momentMeasure) :
    (∫ p, f p ∂momentMeasure) =
      ∫ x in unitCube3, ∫ v : Vel, f (x, v) := by
  exact integral_prod _ hf

private lemma moment_integral_two {f : MomentPhase × MomentPhase → ℝ}
    (hf : Integrable f (momentMeasure.prod momentMeasure)) :
    (∫ p, f p ∂(momentMeasure.prod momentMeasure)) =
      ∫ x₁ in unitCube3, ∫ v₁ : Vel, ∫ x₂ in unitCube3, ∫ v₂ : Vel,
        f ((x₁, v₁), (x₂, v₂)) := by
  rw [integral_prod _ hf]
  have hi : Integrable (fun p => ∫ q, f (p, q) ∂momentMeasure) momentMeasure := by
    first
    | exact hf.integral_prod_left
    | exact hf.integral_prod_right
  have heq :
      (fun p => ∫ q, f (p, q) ∂momentMeasure) =ᵐ[momentMeasure]
      (fun p => ∫ x in unitCube3, ∫ v : Vel, f (p, (x, v))) := by
    filter_upwards [hf.prod_right_ae] with p hp
    exact moment_integral_one hp
  rw [integral_congr_ae heq]
  exact moment_integral_one (hi.congr heq)

private lemma moment_lintegral_one {f : MomentPhase → ℝ}
    (hf : Measurable f) :
    momentE momentMeasure f =
      ∫⁻ x in unitCube3, ∫⁻ v : Vel, ENNReal.ofReal (f (x, v)) := by
  exact lintegral_prod _ hf.ennreal_ofReal.aemeasurable

private lemma moment_lintegral_two {f : MomentPhase × MomentPhase → ℝ}
    (hf : Measurable f) :
    momentE (momentMeasure.prod momentMeasure) f =
      ∫⁻ x₁ in unitCube3, ∫⁻ v₁ : Vel, ∫⁻ x₂ in unitCube3, ∫⁻ v₂ : Vel,
        ENNReal.ofReal (f ((x₁, v₁), (x₂, v₂))) := by
  unfold momentE
  rw [lintegral_prod _ hf.ennreal_ofReal.aemeasurable]
  have hm : Measurable (fun p : MomentPhase =>
      ∫⁻ q, ENNReal.ofReal (f (p, q)) ∂momentMeasure) :=
    hf.ennreal_ofReal.lintegral_prod_right'
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  apply lintegral_congr
  intro v
  exact lintegral_prod _
    (hf.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal.aemeasurable

private lemma moment_prod_integrable {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {f : X → ℝ} {g : Y → ℝ} (mf : Measurable f) (mg : Measurable g)
    (hf : Integrable f μ) (hg : Integrable g ν) :
    Integrable (fun p : X × Y => f p.1 * g p.2) (μ.prod ν) := by
  have hm : Measurable (fun p : X × Y => f p.1 * g p.2) :=
    (mf.comp measurable_fst).mul (mg.comp measurable_snd)
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · exact ae_of_all μ fun x => hg.const_mul (f x)
  · simp only [Real.norm_eq_abs, abs_mul, integral_const_mul]
    exact hf.abs.mul_const _

private lemma momentTensor_integrable {f : MomentPhase → ℝ}
    (mf : Measurable f) (hf : Integrable f momentMeasure) :
    Integrable (momentTensor f) (momentMeasure.prod momentMeasure) :=
  moment_prod_integrable mf mf hf hf

private lemma momentTensor_integral {f : MomentPhase → ℝ}
    (mf : Measurable f) (hf : Integrable f momentMeasure) :
    (∫ p, momentTensor f p ∂(momentMeasure.prod momentMeasure)) =
      (∫ p, f p ∂momentMeasure) ^ 2 := by
  rw [integral_prod _ (momentTensor_integrable mf hf)]
  simp only [momentTensor, integral_const_mul, integral_mul_const, pow_two]

private lemma moment_weighted_tensor (f : MomentPhase → ℝ) :
    (fun p => momentTensor momentWeight p * momentTensor f p) =
      momentTensor (fun p => momentWeight p * f p) := by
  funext p
  unfold momentTensor
  ring

private lemma moment_cube_finite : (volume : Measure Vel) unitCube3 < ⊤ := by
  have hs : unitCube3 ⊆ Metric.closedBall (0 : Vel) 3 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have h : ‖x‖ ^ 2 ≤ (3 : ℝ) := by
      rw [EuclideanSpace.norm_sq_eq]
      calc
        ∑ i : Fin 3, ‖x i‖ ^ 2 ≤ ∑ _i : Fin 3, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro i _
          rw [Real.norm_eq_abs, abs_of_nonneg (hx i).1]
          nlinarith [(hx i).1, (hx i).2]
        _ = 3 := by simp
    nlinarith [norm_nonneg x]
  exact lt_of_le_of_lt (measure_mono hs)
    (isCompact_closedBall (0 : Vel) 3).measure_lt_top

private noncomputable def momentGaussian (b c : ℝ) (p : MomentPhase) : ℝ :=
  momentWeight p ^ 2 * (c * Real.exp (-(b * ‖p.2‖ ^ 2)))

private lemma momentGaussian_meas (b c : ℝ) : Measurable (momentGaussian b c) := by
  unfold momentGaussian momentWeight
  fun_prop

private lemma momentGaussian_nn {b c : ℝ} (hc : 0 < c) (p : MomentPhase) :
    0 ≤ momentGaussian b c p := by
  unfold momentGaussian
  positivity

private lemma moment_poly_exp {b : ℝ} (hb : 0 < b) (z : ℝ) (hz : 0 ≤ z) :
    (1 + z) ^ 2 * Real.exp (-(b * z)) ≤
      (1 + 4 / b) ^ 2 * Real.exp (-(b / 2 * z)) := by
  have he := Real.add_one_le_exp (b / 4 * z)
  have h1 : 1 + z ≤ (1 + 4 / b) * Real.exp (b / 4 * z) := by
    calc
      1 + z ≤ (1 + 4 / b) * (b / 4 * z + 1) := by
        have heq : (1 + 4 / b) * (b / 4 * z + 1) =
            1 + z + (b / 4 * z + 4 / b) := by
          field_simp
          <;> ring
        rw [heq]
        exact le_add_of_nonneg_right (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    (1 + z) ^ 2 * Real.exp (-(b * z)) ≤
        ((1 + 4 / b) * Real.exp (b / 4 * z)) ^ 2 *
          Real.exp (-(b * z)) := by
            gcongr
    _ = (1 + 4 / b) ^ 2 * Real.exp (-(b / 2 * z)) := by
      rw [mul_pow, mul_assoc, pow_two (Real.exp _),
        ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

private lemma moment_gaussian_velocity {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Vel => Real.exp (-(b * ‖v‖ ^ 2))) := by
  simp only [← neg_mul]
  let g : Fin 3 → ℝ → ℝ := fun _ x => Real.exp (-b * x ^ 2)
  let F : (Fin 3 → ℝ) → ℝ := fun x => ∏ i, g i (x i)
  have hi : Integrable F := by
    exact Integrable.fintype_prod (f := g)
      (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (fun _ => integrable_exp_neg_mul_sq hb)
  have hmp : MeasurePreserving (fun v : Vel => fun i : Fin 3 => v i)
      volume volume := by
    exact PiLp.volume_preserving_ofLp (ι := Fin 3)
  have heq : (fun v : Vel => Real.exp (-b * ‖v‖ ^ 2)) =
      F ∘ (fun v : Vel => fun i : Fin 3 => v i) := by
    funext v
    simp only [Function.comp_apply, F, g, EuclideanSpace.norm_sq_eq,
      Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [heq]
  exact hmp.integrable_comp_of_integrable hi

private lemma momentGaussian_integrable {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Integrable (momentGaussian b c) momentMeasure := by
  haveI : IsFiniteMeasure (volume.restrict unitCube3) :=
    ⟨by simpa using moment_cube_finite⟩
  have hvel := moment_gaussian_velocity (show 0 < b / 2 by positivity)
  have hspace : Integrable (fun _ : Vel => (1 : ℝ))
      (volume.restrict unitCube3) := integrable_const _
  have hmvel : Measurable (fun v : Vel => Real.exp (-(b / 2 * ‖v‖ ^ 2))) := by
    fun_prop
  have hprod := moment_prod_integrable measurable_const hmvel hspace hvel
  have hmajor := hprod.const_mul (c * (1 + 4 / b) ^ 2)
  refine moment_integrable_mono hmajor (momentGaussian_meas _ _)
    (momentGaussian_nn hc) ?_
  intro p
  simp only [one_mul, momentGaussian, momentWeight]
  have h := mul_le_mul_of_nonneg_left
    (moment_poly_exp hb (‖p.2‖ ^ 2) (sq_nonneg _)) hc.le
  linarith only [h]

private lemma moment_gaussian_dom {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {f : MomentPhase → ℝ}
    (hf : ∀ p, f p ≤ c * Real.exp (-(2 * b * ‖p.2‖ ^ 2)))
    (p : MomentPhase) :
    momentWeight p ^ 2 * f p ≤ momentGaussian b c p := by
  unfold momentGaussian
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  refine (hf p).trans ?_
  apply mul_le_mul_of_nonneg_left _ hc.le
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg hb.le (sq_nonneg ‖p.2‖)]

private lemma moment_data_integrable {b c : ℝ} (hb : 0 < b) (hc : 0 < c)
    {f : MomentPhase → ℝ} (mf : Measurable f) (nf : ∀ p, 0 ≤ f p)
    (hf : ∀ p, f p ≤ c * Real.exp (-(2 * b * ‖p.2‖ ^ 2))) :
    Integrable f momentMeasure ∧
    Integrable (fun p => ‖p.2‖ ^ 2 * f p) momentMeasure ∧
    Integrable (fun p => momentWeight p * f p) momentMeasure ∧
    Integrable (fun p => momentWeight p ^ 2 * f p) momentMeasure := by
  have h4 := moment_integrable_mono (momentGaussian_integrable hb hc)
    ((momentWeight_meas.pow_const 2).mul mf)
    (fun p => mul_nonneg (sq_nonneg _) (nf p))
    (moment_gaussian_dom hb hc hf)
  have h2 : Integrable (fun p => momentWeight p * f p) momentMeasure := by
    refine moment_integrable_mono h4 (momentWeight_meas.mul mf)
      (fun p => mul_nonneg (momentWeight_nn _) (nf _)) ?_
    intro p
    apply mul_le_mul_of_nonneg_right _ (nf p)
    nlinarith [momentWeight_one p]
  refine ⟨?_, ?_, h2, h4⟩
  · refine moment_integrable_mono h2 mf nf ?_
    intro p
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (momentWeight_one p) (nf p)
  · refine moment_integrable_mono h2
      ((measurable_snd.norm.pow_const 2).mul mf)
      (fun p => mul_nonneg (sq_nonneg _) (nf _)) ?_
    intro p
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (nf p)

private lemma moment_mass_energy {f g : MomentPhase → ℝ}
    (hf : Integrable f momentMeasure)
    (hef : Integrable (fun p => ‖p.2‖ ^ 2 * f p) momentMeasure)
    (hg : Integrable g momentMeasure)
    (heg : Integrable (fun p => ‖p.2‖ ^ 2 * g p) momentMeasure)
    (hm : (∫ x in unitCube3, ∫ v : Vel, f (x, v)) =
      ∫ x in unitCube3, ∫ v : Vel, g (x, v))
    (he : (∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * f (x, v)) =
      ∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * g (x, v)) :
    (∫ p, momentWeight p * f p ∂momentMeasure) =
      ∫ p, momentWeight p * g p ∂momentMeasure := by
  simp only [momentWeight, add_mul, one_mul]
  rw [integral_add hf hef, integral_add hg heg,
      moment_integral_one hf, moment_integral_one hef,
      moment_integral_one hg, moment_integral_one heg, hm, he]

private lemma moment_log_lower {e : ℝ} (he : 0 < e) (he' : e < 1 / 2) :
    1 ≤ 2 * |Real.log e| := by
  have h := Real.log_le_sub_one_of_pos he
  linarith [neg_le_abs (Real.log e)]

private lemma moment_rpow_lower {e θ : ℝ} (he : 0 < e) (he' : e < 1 / 2)
    (hθ : θ ≤ 1) : e ≤ e ^ θ := by
  have h := Real.rpow_le_rpow_of_exponent_ge he
    (show e ≤ 1 by linarith) hθ
  simpa only [Real.rpow_one] using h

private lemma moment_activity {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {α0 θ : ℝ}
    (hα0 : 0 < α0) (hα : α0 ≤ D.α)
    (he : 0 < D.εHS) (he' : D.εHS < 1 / 2) (hθ : θ ≤ 1) :
    0 < D.Nbar ∧ D.Nbar⁻¹ ≤ α0⁻¹ * D.εHS ^ θ := by
  have ha : 0 < D.α := lt_of_lt_of_le hα0 hα
  constructor
  · unfold HardSphereData.Nbar
    positivity
  · have hsq : D.εHS ^ 2 ≤ D.εHS := by nlinarith
    have hi : D.α⁻¹ ≤ α0⁻¹ := by
      simpa only [one_div] using one_div_le_one_div_of_le hα0 hα
    have heq : D.Nbar⁻¹ = D.α⁻¹ * D.εHS ^ 2 := by
      simp [HardSphereData.Nbar, mul_inv, inv_pow, mul_comm]
    rw [heq]
    exact mul_le_mul hi (hsq.trans (moment_rpow_lower he he' hθ))
      (sq_nonneg _) (by positivity)

private lemma moment_tail {b c e θ : ℝ} (hb : 0 < b) (hc : 0 < c)
    (he : 0 < e) (he' : e < 1 / 2) (hθ : θ ≤ 1)
    {f : MomentPhase → ℝ}
    (hf : ∀ p, f p ≤ c * Real.exp (-(2 * b * ‖p.2‖ ^ 2)))
    (p : MomentPhase) :
    momentWeight p ≤ (2 + b⁻¹) * |Real.log e| ∨
      momentWeight p * f p ≤ e ^ θ * momentGaussian b c p := by
  by_cases h : momentWeight p ≤ (2 + b⁻¹) * |Real.log e|
  · exact Or.inl h
  right
  have hlog := moment_log_lower he he'
  have hcut : |Real.log e| ≤ b * ‖p.2‖ ^ 2 := by
    have hx : b⁻¹ * |Real.log e| ≤ ‖p.2‖ ^ 2 := by
      unfold momentWeight at h
      rw [add_mul] at h
      linarith
    have hh := mul_le_mul_of_nonneg_left hx hb.le
    rwa [← mul_assoc, mul_inv_cancel₀ hb.ne', one_mul] at hh
  have hexp : Real.exp (-(b * ‖p.2‖ ^ 2)) ≤ e ^ θ := by
    apply le_trans _ (moment_rpow_lower he he' hθ)
    calc
      Real.exp (-(b * ‖p.2‖ ^ 2)) ≤ Real.exp (Real.log e) := by
        exact Real.exp_le_exp.mpr (by linarith [neg_le_abs (Real.log e)])
      _ = e := Real.exp_log he
  have hw := momentWeight_nn p
  have hw2 : momentWeight p ≤ momentWeight p ^ 2 := by
    nlinarith [momentWeight_one p]
  have hex :
      Real.exp (-(2 * b * ‖p.2‖ ^ 2)) =
        Real.exp (-(b * ‖p.2‖ ^ 2)) * Real.exp (-(b * ‖p.2‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    momentWeight p * f p ≤
        momentWeight p * (c * Real.exp (-(2 * b * ‖p.2‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left (hf p) hw
    _ = Real.exp (-(b * ‖p.2‖ ^ 2)) *
        (momentWeight p * (c * Real.exp (-(b * ‖p.2‖ ^ 2)))) := by
      rw [hex]
      ring
    _ ≤ e ^ θ * momentGaussian b c p := by
      unfold momentGaussian
      gcongr

private lemma moment_tensor_tail {f G : MomentPhase → ℝ} {K r : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (nf : ∀ p, 0 ≤ f p) (nG : ∀ p, 0 ≤ G p)
    (hdom : ∀ p, momentWeight p * f p ≤ G p)
    (htail : ∀ p, momentWeight p ≤ K ∨ momentWeight p * f p ≤ r * G p)
    (p : MomentPhase × MomentPhase) :
    momentTensor momentWeight p ≤ K ^ 2 ∨
      momentTensor momentWeight p * momentTensor f p ≤ r * momentTensor G p := by
  have h1 := momentWeight_nn p.1
  have h2 := momentWeight_nn p.2
  have hf1 := nf p.1
  have hf2 := nf p.2
  have hg1 := nG p.1
  have hg2 := nG p.2
  unfold momentTensor
  rcases htail p.1 with ha | ha
  · rcases htail p.2 with hb | hb
    · left
      rw [pow_two]
      exact mul_le_mul ha hb h2 hK
    · right
      calc
        momentWeight p.1 * momentWeight p.2 * (f p.1 * f p.2) =
            (momentWeight p.1 * f p.1) * (momentWeight p.2 * f p.2) := by ring
        _ ≤ G p.1 * (r * G p.2) :=
          mul_le_mul (hdom _) hb (mul_nonneg h2 hf2) hg1
        _ = _ := by ring
  · right
    calc
      momentWeight p.1 * momentWeight p.2 * (f p.1 * f p.2) =
          (momentWeight p.1 * f p.1) * (momentWeight p.2 * f p.2) := by ring
      _ ≤ (r * G p.1) * G p.2 :=
        mul_le_mul ha (hdom _) (mul_nonneg h2 hf2) (mul_nonneg hr hg1)
      _ = _ := by ring

private lemma moment_scheffe_pointwise {w f g K r G : ℝ}
    (hw : 0 ≤ w) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hG : 0 ≤ G)
    (ht : w ≤ K ∨ w * g ≤ r * G) :
    w * |f - g| ≤ w * f - w * g + 2 * K * |f - g| + 2 * r * G := by
  rcases le_total g f with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg hK (sub_nonneg.mpr h), mul_nonneg hr hG]
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    rcases ht with ht | ht
    · nlinarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr h),
        mul_nonneg hr hG]
    · nlinarith [mul_nonneg hw hf, mul_nonneg hK (sub_nonneg.mpr h)]

private lemma moment_scheffe {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {w f g G : X → ℝ} {K r : ℝ}
    (mw : Measurable w) (mf : Measurable f) (mg : Measurable g)
    (nw : ∀ x, 0 ≤ w x) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (nG : ∀ x, 0 ≤ G x)
    (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hif : Integrable (fun x => w x * f x) μ)
    (hig : Integrable (fun x => w x * g x) μ)
    (hiG : Integrable G μ)
    (hil : Integrable (fun x => |f x - g x|) μ)
    (hl : (∫ x, |f x - g x| ∂μ) ≤ 2 * r)
    (ht : ∀ x, w x ≤ K ∨ w x * g x ≤ r * G x) :
    Integrable (fun x => w x * |f x - g x|) μ ∧
    (∫ x, w x * |f x - g x| ∂μ) ≤
      (∫ x, w x * f x ∂μ) - (∫ x, w x * g x ∂μ) +
        4 * K * r + 2 * r * (∫ x, G x ∂μ) := by
  have hi : Integrable (fun x => w x * |f x - g x|) μ := by
    refine moment_integrable_mono (hif.add hig) (mw.mul (mf.sub mg).abs)
      (fun x => mul_nonneg (nw x) (abs_nonneg _)) ?_
    intro x
    change w x * |f x - g x| ≤ w x * f x + w x * g x
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (nw x)
    exact (abs_sub _ _).trans (by rw [abs_of_nonneg (nf x), abs_of_nonneg (ng x)])
  refine ⟨hi, ?_⟩
  have h₁ : Integrable (fun x => w x * f x - w x * g x) μ :=
    hif.sub hig
  have h₂ : Integrable (fun x => 2 * K * |f x - g x|) μ :=
    hil.const_mul (2 * K)
  have h₃ : Integrable (fun x => 2 * r * G x) μ :=
    hiG.const_mul (2 * r)
  have h₁₂ : Integrable
      (fun x => w x * f x - w x * g x + 2 * K * |f x - g x|) μ :=
    h₁.add h₂
  have hle : (∫ x, w x * |f x - g x| ∂μ) ≤
      ∫ x, (w x * f x - w x * g x + 2 * K * |f x - g x| + 2 * r * G x) ∂μ := by
    apply integral_mono hi ((h₁.add h₂).add h₃)
    intro x
    exact moment_scheffe_pointwise (nw x) (nf x) (ng x) hK hr (nG x) (ht x)
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂,
    integral_sub hif hig, integral_const_mul, integral_const_mul] at hle
  have hmul := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * K by positivity)
  linarith only [hle, hmul]

private lemma moment_sum_square (s : Finset ℕ) (u : ℕ → ℝ) :
    (∑ i ∈ s, u i) ^ 2 =
      (∑ i ∈ s, u i ^ 2) +
      ∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j := by
  rw [pow_two, Finset.sum_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, ← Finset.add_sum_erase s (fun j => u i * u j) hi, pow_two]

private noncomputable def momentObs {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (f : MomentPhase → ℝ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range (D.Npart ω), f (D.posTilde t ω j, D.velTilde t ω j)

private noncomputable def momentOff {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (f : MomentPhase → ℝ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range (D.Npart ω),
    ∑ j ∈ (Finset.range (D.Npart ω)).erase i,
      f (D.posTilde t ω i, D.velTilde t ω i) *
        f (D.posTilde t ω j, D.velTilde t ω j)

private noncomputable def momentCorrOne {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (p : MomentPhase) : ℝ :=
  D.corrFn 1 t (fun _ => p)

private noncomputable def momentCorrTwo {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (p : MomentPhase × MomentPhase) : ℝ :=
  D.corrFn 2 t (fun k => if k = 0 then p.1 else p.2)

private lemma momentObs_nn {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) {f : MomentPhase → ℝ}
    (hf : ∀ p, 0 ≤ f p) (ω : Ω) : 0 ≤ momentObs D t f ω :=
  Finset.sum_nonneg fun _ _ => hf _

private lemma momentOff_nn {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) {f : MomentPhase → ℝ}
    (hf : ∀ p, 0 ≤ f p) (ω : Ω) : 0 ≤ momentOff D t f ω :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (hf _) (hf _)

private lemma momentObs_weight {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) :
    momentObs D t momentWeight = D.augHamiltonian t := by
  rfl

private lemma momentObs_square {Ω : Type*} [MeasurableSpace Ω]
    (D : HardSphereData Ω) (t : ℝ) (ω : Ω) :
    D.augHamiltonian t ω ^ 2 =
      momentObs D t (fun p => momentWeight p ^ 2) ω +
      momentOff D t momentWeight ω := by
  exact moment_sum_square (Finset.range (D.Npart ω))
    (fun i => momentWeight (D.posTilde t ω i, D.velTilde t ω i))

private lemma moment_initial_one {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (hn0 : ∀ x v, 0 ≤ n0 x v) (p : MomentPhase) :
    momentCorrOne D 0 p ≤ n0 p.1 p.2 := by
  simpa [momentCorrOne] using
    (prop_gc_initial_dominance dhm htFin hn0 1 (fun _ => p)).2

private lemma moment_initial_two {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (hn0 : ∀ x v, 0 ≤ n0 x v) (p : MomentPhase × MomentPhase) :
    momentCorrTwo D 0 p ≤ momentTensor (Function.uncurry n0) p := by
  simpa [momentCorrTwo, momentTensor, Function.uncurry, Fin.prod_univ_two] using
    (prop_gc_initial_dominance dhm htFin hn0 2
      (fun k => if k = 0 then p.1 else p.2)).2

private lemma moment_emp_one {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin t : ℝ}
    (dhm : DHM2025Input D n0 tFin) (ht : t ∈ Set.Icc 0 tFin)
    (mc : Measurable (momentCorrOne D t))
    {f : MomentPhase → ℝ} (mf : Measurable f) (nf : ∀ p, 0 ≤ f p) :
    ENNReal.ofReal D.Nbar⁻¹ * momentE D.P (momentObs D t f) =
      momentE momentMeasure (fun p => f p * momentCorrOne D t p) := by
  have h := dhm.emp_expect_1 t (fun p => ENNReal.ofReal (f p))
    ht mf.ennreal_ofReal
  rw [moment_lintegral_one
    (f := fun p => f p * momentCorrOne D t p) (mf.mul mc)]
  unfold momentE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro ω
    exact congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal D.Nbar⁻¹ * z)
      (ENNReal.ofReal_sum_of_nonneg
        (s := Finset.range (D.Npart ω))
        (f := fun i => f (D.posTilde t ω i, D.velTilde t ω i))
        (fun i _ => nf _))
  · apply lintegral_congr
    intro x
    apply lintegral_congr
    intro v
    have hmul (z : ℝ) :
        ENNReal.ofReal (f (x, v) * z) =
          ENNReal.ofReal (f (x, v)) * ENNReal.ofReal z :=
      ENNReal.ofReal_mul (nf (x, v))
    exact (hmul (momentCorrOne D t (x, v))).symm

private lemma moment_emp_two {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin t : ℝ}
    (dhm : DHM2025Input D n0 tFin) (ht : t ∈ Set.Icc 0 tFin)
    (mc : Measurable (momentCorrTwo D t))
    {f : MomentPhase → ℝ} (mf : Measurable f) (nf : ∀ p, 0 ≤ f p) :
    ENNReal.ofReal (D.Nbar⁻¹ ^ 2) * momentE D.P (momentOff D t f) =
      momentE (momentMeasure.prod momentMeasure)
        (fun p => momentTensor f p * momentCorrTwo D t p) := by
  have h := dhm.emp_expect_2 t (fun p => ENNReal.ofReal (f p))
    ht mf.ennreal_ofReal
  rw [moment_lintegral_two
    (f := fun p => momentTensor f p * momentCorrTwo D t p)
    ((momentTensor_meas mf).mul mc)]
  unfold momentE
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine Eq.trans ?_ (h.trans ?_)
  · apply lintegral_congr
    intro ω
    let s := Finset.range (D.Npart ω)
    let u : ℕ → ℝ := fun i => f (D.posTilde t ω i, D.velTilde t ω i)
    have nu : ∀ i, 0 ≤ u i := fun i => nf _
    refine congrArg (fun z : ℝ≥0∞ => ENNReal.ofReal (D.Nbar⁻¹ ^ 2) * z) ?_
    refine (ENNReal.ofReal_sum_of_nonneg (s := s)
      (f := fun i => ∑ j ∈ s.erase i, u i * u j)
      (fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (nu i) (nu j))).trans ?_
    apply Finset.sum_congr rfl
    intro i _
    refine (ENNReal.ofReal_sum_of_nonneg (s := s.erase i)
      (f := fun j => u i * u j)
      (fun j _ => mul_nonneg (nu i) (nu j))).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    exact ENNReal.ofReal_mul (nu i)
  · have hmul (p : MomentPhase × MomentPhase) (z : ℝ) :
        ENNReal.ofReal (momentTensor f p * z) =
          ENNReal.ofReal (f p.1) * ENNReal.ofReal (f p.2) *
            ENNReal.ofReal z := by
      rw [ENNReal.ofReal_mul (momentTensor_nn nf p)]
      unfold momentTensor
      rw [ENNReal.ofReal_mul (nf p.1)]
    apply lintegral_congr
    intro x
    apply lintegral_congr
    intro v
    apply lintegral_congr
    intro y
    apply lintegral_congr
    intro w
    exact (hmul ((x, v), (y, w))
      (momentCorrTwo D t ((x, v), (y, w)))).symm

private lemma moment_first_conservation {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin t : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (ht : t ∈ Set.Icc 0 tFin) (hn0 : ∀ x v, 0 ≤ n0 x v)
    (mc0 : Measurable (momentCorrOne D 0))
    (mct : Measurable (momentCorrOne D t)) :
    momentE momentMeasure (fun p => momentWeight p * momentCorrOne D t p) ≤
      momentE momentMeasure (fun p => momentWeight p * n0 p.1 p.2) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 tFin := ⟨le_rfl, htFin⟩
  have heq : momentE D.P (momentObs D t momentWeight) =
      momentE D.P (momentObs D 0 momentWeight) := by
    rw [momentObs_weight, momentObs_weight]
    apply lintegral_congr_ae
    filter_upwards [(dhm.prop1_2_conservation t ht).2] with ω hω
    simp only [hω]
  rw [← moment_emp_one dhm ht mct momentWeight_meas momentWeight_nn,
    heq, moment_emp_one dhm h0 mc0 momentWeight_meas momentWeight_nn]
  exact momentE_mono fun p =>
    mul_le_mul_of_nonneg_left (moment_initial_one dhm htFin hn0 p)
      (momentWeight_nn p)

private noncomputable def momentCorrection (k : ℝ) (p : MomentPhase) : ℝ :=
  max (2 * k * momentWeight p - momentWeight p ^ 2) 0

private lemma momentCorrection_meas (k : ℝ) : Measurable (momentCorrection k) := by
  unfold momentCorrection momentWeight
  fun_prop

private lemma momentCorrection_nn (k : ℝ) (p : MomentPhase) :
    0 ≤ momentCorrection k p :=
  le_max_right _ _

private lemma momentCorrection_bound {k : ℝ} (hk : 0 ≤ k) (p : MomentPhase) :
    momentCorrection k p ≤ 2 * k * momentWeight p := by
  unfold momentCorrection
  exact max_le (sub_le_self _ (sq_nonneg _))
    (mul_nonneg (by positivity) (momentWeight_nn p))

private lemma momentCorrection_sum (s : Finset ℕ) (u : ℕ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (k : ℝ) :
    (∑ i ∈ s, max (2 * k * u i - u i ^ 2) 0) ≤
      (∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j) + k ^ 2 := by
  let a : ℕ → ℝ := fun i => if 0 ≤ 2 * k * u i - u i ^ 2 then u i else 0
  have ha : ∀ i, 0 ≤ a i := by
    intro i
    unfold a
    split
    · exact hu i
    · exact le_rfl
  have hau : ∀ i, a i ≤ u i := by
    intro i
    unfold a
    split
    · exact le_rfl
    · exact hu i
  have heq : ∀ i, max (2 * k * u i - u i ^ 2) 0 =
      2 * k * a i - a i ^ 2 := by
    intro i
    unfold a
    split
    next h => exact max_eq_left h
    next h => simp [max_eq_right (le_of_not_ge h)]
  have hoff : (∑ i ∈ s, ∑ j ∈ s.erase i, a i * a j) ≤
      ∑ i ∈ s, ∑ j ∈ s.erase i, u i * u j := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul (hau i) (hau j) (ha j) (hu i)
  simp_rw [heq]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hs := moment_sum_square s a
  nlinarith [sq_nonneg ((∑ i ∈ s, a i) - k)]

private lemma moment_lower_add {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (f g : X → ℝ≥0∞) :
    (∫⁻ x, f x ∂μ) + (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x + g x ∂μ := by
  exact le_lintegral_add f g

private lemma moment_lower_restrict {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ≥0∞}
    (heq : (∫⁻ x, f x + g x ∂μ) =
      (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ)
    (hfin : (∫⁻ x, f x + g x ∂μ) ≠ ⊤)
    {s : Set X} (hs : MeasurableSet s) :
    (∫⁻ x in s, f x + g x ∂μ) =
      (∫⁻ x in s, f x ∂μ) + ∫⁻ x in s, g x ∂μ := by
  let F := fun x => f x + g x
  have hF := lintegral_add_compl (μ := μ) F hs
  have hf := lintegral_add_compl (μ := μ) f hs
  have hg := lintegral_add_compl (μ := μ) g hs
  have hc := moment_lower_add (μ.restrict sᶜ) f g
  have hcf : (∫⁻ x in sᶜ, F x ∂μ) ≠ ⊤ := by
    exact ne_top_of_le_ne_top hfin
      (le_trans (le_add_self) (le_of_eq hF))
  apply le_antisymm
  · apply (ENNReal.add_le_add_iff_left hcf).mp
    calc
      (∫⁻ x in sᶜ, F x ∂μ) + (∫⁻ x in s, f x + g x ∂μ) =
          (∫⁻ x, f x + g x ∂μ) := by
            rw [add_comm]
            exact hF
      _ = (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ := heq
      _ = ((∫⁻ x in sᶜ, f x ∂μ) + (∫⁻ x in sᶜ, g x ∂μ)) +
          ((∫⁻ x in s, f x ∂μ) + (∫⁻ x in s, g x ∂μ)) := by
            rw [← hf, ← hg]
            ac_rfl
      _ ≤ _ := add_le_add_left hc _
  · exact moment_lower_add _ _ _

private lemma moment_simple_partition {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (q : MeasureTheory.SimpleFunc X ℝ≥0∞) (f g : X → ℝ≥0∞)
    (h : ∀ s : Set X, MeasurableSet s → ∀ c : ℝ≥0∞,
      (∀ x ∈ s, q x = c) →
      (∫⁻ x in s, q x ∂μ) ≤ (∫⁻ x in s, f x ∂μ) + ∫⁻ x in s, g x ∂μ) :
    (∫⁻ x, q x ∂μ) ≤ (∫⁻ x, f x ∂μ) + ∫⁻ x, g x ∂μ := by
  have aux : ∀ u : Finset ℝ≥0∞, ∀ s : Set X, MeasurableSet s →
      (∀ x ∈ s, q x ∈ u) →
      (∫⁻ x in s, q x ∂μ) ≤ (∫⁻ x in s, f x ∂μ) + ∫⁻ x in s, g x ∂μ := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro s hs hu
      have hse : s = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        simpa using hu x hx
      simp [hse]
    | @insert a u ha ih =>
      intro s hs hu
      let A := {x | q x = a}
      have hA : MeasurableSet A := q.measurable (measurableSet_singleton a)
      have splitInt : ∀ F : X → ℝ≥0∞,
          (∫⁻ x in s, F x ∂μ) =
            (∫⁻ x in A ∩ s, F x ∂μ) + ∫⁻ x in Aᶜ ∩ s, F x ∂μ := by
        intro F
        rw [← lintegral_add_compl (μ := μ.restrict s) F hA,
          Measure.restrict_restrict hA, Measure.restrict_restrict hA.compl]
      have h₁ := h (A ∩ s) (hA.inter hs) a (fun x hx => hx.1)
      have h₂ := ih (Aᶜ ∩ s) (hA.compl.inter hs) (by
        intro x hx
        exact (Finset.mem_insert.mp (hu x hx.2)).resolve_left hx.1)
      rw [splitInt q, splitInt f, splitInt g]
      exact (add_le_add h₁ h₂).trans_eq (by ac_rfl)
  simpa using aux q.range Set.univ MeasurableSet.univ
    (fun x _ => q.mem_range_self x)

private lemma moment_lower_square {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]
    (H d o : X → ℝ) (R : ℝ → X → ℝ)
    (nH : ∀ x, 0 ≤ H x) (nd : ∀ x, 0 ≤ d x) (no : ∀ x, 0 ≤ o x)
    (nR : ∀ k x, 0 ≤ R k x)
    (hmajor : ∀ k ≥ 0, ∀ x, 2 * k * H x ≤ d x + R k x)
    (hminor : ∀ k ≥ 0, ∀ x, R k x ≤ o x + k ^ 2)
    (hadd : ∀ k ≥ 0,
      momentE μ (fun x => d x + R k x) = momentE μ d + momentE μ (R k))
    (hfin : ∀ k ≥ 0, momentE μ (fun x => d x + R k x) ≠ ⊤) :
    momentE μ (fun x => H x ^ 2) ≤ momentE μ d + momentE μ o := by
  unfold momentE
  rw [lintegral_def]
  refine iSup_le fun q => iSup_le fun hq => ?_
  have hsimple : q.lintegral μ ≤ ∫⁻ x, q x ∂μ := by
    rw [lintegral_def]
    exact le_iSup_of_le q (le_iSup_of_le le_rfl le_rfl)
  refine hsimple.trans ?_
  refine moment_simple_partition q (fun x => ENNReal.ofReal (d x))
    (fun x => ENNReal.ofReal (o x)) ?_
  intro s hs c hconst
  rcases s.eq_empty_or_nonempty with hse | ⟨x₀, hx₀⟩
  · simp [hse]
  have hc : c ≠ ⊤ := by
    rw [← hconst x₀ hx₀]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hq x₀)
  let k := Real.sqrt c.toReal
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = c.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
  have hkc : ENNReal.ofReal (k ^ 2) = c := by
    rw [hk2, ENNReal.ofReal_toReal hc]
  have hl : ∀ x ∈ s, k ≤ H x := by
    intro x hx
    have hh := hq x
    rw [hconst x hx, ← hkc] at hh
    have hh' := (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (H x))).mp hh
    nlinarith [nH x]
  let D := fun x => ENNReal.ofReal (d x)
  let O := fun x => ENNReal.ofReal (o x)
  let T := fun x => ENNReal.ofReal (R k x)
  have heq : (∫⁻ x, D x + T x ∂μ) =
      (∫⁻ x, D x ∂μ) + ∫⁻ x, T x ∂μ := by
    have hh := hadd k hk
    unfold momentE at hh
    simp_rw [show ∀ x, ENNReal.ofReal (d x + R k x) = D x + T x from
      fun x => ENNReal.ofReal_add (nd x) (nR k x)] at hh
    exact hh
  have hft : (∫⁻ x, D x + T x ∂μ) ≠ ⊤ := by
    have hh := hfin k hk
    unfold momentE at hh
    simp_rw [show ∀ x, ENNReal.ofReal (d x + R k x) = D x + T x from
      fun x => ENNReal.ofReal_add (nd x) (nR k x)] at hh
    exact hh
  have hloc := moment_lower_restrict heq hft hs
  have hqeq : (∫⁻ x in s, q x ∂μ) = ∫⁻ _x in s, c ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    exact hconst x hx
  have hcf : (∫⁻ _x in s, c ∂μ) ≠ ⊤ := by
    rw [lintegral_const]
    exact ENNReal.mul_ne_top hc (measure_ne_top _ _)
  rw [hqeq]
  apply (ENNReal.add_le_add_iff_left hcf).mp
  calc
    (∫⁻ _x in s, c ∂μ) + (∫⁻ _x in s, c ∂μ) =
        ∫⁻ _x in s, c + c ∂μ := by
          rw [lintegral_add_left measurable_const]
    _ ≤ ∫⁻ x in s, D x + T x ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hs] with x hx
      rw [← hkc, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      unfold D T
      rw [← ENNReal.ofReal_add (nd x) (nR k x)]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [hmajor k hk x, mul_le_mul_of_nonneg_left (hl x hx) hk]
    _ = (∫⁻ x in s, D x ∂μ) + ∫⁻ x in s, T x ∂μ := hloc
    _ ≤ (∫⁻ x in s, D x ∂μ) + ∫⁻ x in s, O x + c ∂μ := by
      apply add_le_add_right
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (R k x) ≤ ENNReal.ofReal (o x) + c
      rw [← hkc, ← ENNReal.ofReal_add (no x) (sq_nonneg k)]
      exact ENNReal.ofReal_le_ofReal (hminor k hk x)
    _ = _ := by
      rw [lintegral_add_right _ measurable_const]
      unfold D O
      ac_rfl

private lemma moment_initial_lower_square {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (hN : 0 < D.Nbar) (hn0 : ∀ x v, 0 ≤ n0 x v)
    (mc0 : Measurable (momentCorrOne D 0))
    (hi0 : Integrable (fun p : MomentPhase => momentWeight p ^ 2 * n0 p.1 p.2)
      momentMeasure) :
    momentE D.P (fun ω => D.augHamiltonian 0 ω ^ 2) ≤
      momentE D.P (momentObs D 0 (fun p => momentWeight p ^ 2)) +
      momentE D.P (momentOff D 0 momentWeight) := by
  letI := dhm.isProb
  have ht : (0 : ℝ) ∈ Set.Icc 0 tFin := ⟨le_rfl, htFin⟩
  let d := fun p : MomentPhase => momentWeight p ^ 2
  have md : Measurable d := momentWeight_meas.pow_const 2
  have nd : ∀ p, 0 ≤ d p := fun p => sq_nonneg _
  have nc : ∀ p, 0 ≤ momentCorrOne D 0 p :=
    fun p => dhm.corrFn_nonneg 1 0 ht _
  have unscale : ∀ f : MomentPhase → ℝ, Measurable f → (∀ p, 0 ≤ f p) →
      momentE D.P (momentObs D 0 f) =
        ENNReal.ofReal D.Nbar *
          momentE momentMeasure (fun p => f p * momentCorrOne D 0 p) := by
    intro f mf nf
    rw [← moment_emp_one dhm ht mc0 mf nf, ← mul_assoc,
      ← ENNReal.ofReal_mul hN.le, mul_inv_cancel₀ hN.ne',
      ENNReal.ofReal_one, one_mul]
  have hsum : ∀ k : ℝ,
      (fun ω => momentObs D 0 d ω + momentObs D 0 (momentCorrection k) ω) =
      momentObs D 0 (fun p => d p + momentCorrection k p) := by
    intro k
    funext ω
    unfold momentObs
    rw [Finset.sum_add_distrib]
  have hfinite : momentE D.P (momentObs D 0 d) ≠ ⊤ := by
    rw [unscale d md nd]
    apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    have hle : momentE momentMeasure (fun p => d p * momentCorrOne D 0 p) ≤
        momentE momentMeasure (fun p => d p * n0 p.1 p.2) :=
      momentE_mono fun p =>
        mul_le_mul_of_nonneg_left (moment_initial_one dhm htFin hn0 p) (nd p)
    apply ne_top_of_le_ne_top _ hle
    rw [momentE_eq hi0 (fun p => mul_nonneg (nd p) (hn0 _ _))]
    exact ENNReal.ofReal_ne_top
  have hadd : ∀ k : ℝ,
      momentE D.P (fun ω => momentObs D 0 d ω +
        momentObs D 0 (momentCorrection k) ω) =
        momentE D.P (momentObs D 0 d) +
        momentE D.P (momentObs D 0 (momentCorrection k)) := by
    intro k
    have mr := momentCorrection_meas k
    have nr := momentCorrection_nn k
    rw [hsum, unscale (fun p => d p + momentCorrection k p)
      (md.add mr) (fun p => add_nonneg (nd p) (nr p)),
      unscale d md nd, unscale (momentCorrection k) mr nr, ← mul_add]
    congr 1
    simp only [add_mul]
    exact momentE_add (md.mul mc0) (fun p => mul_nonneg (nd p) (nc p))
      (fun p => mul_nonneg (nr p) (nc p))
  refine moment_lower_square (D.augHamiltonian 0)
    (momentObs D 0 d) (momentOff D 0 momentWeight)
    (fun k => momentObs D 0 (momentCorrection k))
    (momentObs_nn D 0 momentWeight_nn)
    (momentObs_nn D 0 nd)
    (momentOff_nn D 0 momentWeight_nn)
    (fun k => momentObs_nn D 0 (momentCorrection_nn k))
    ?_ ?_ (fun k _ => hadd k) ?_
  · intro k hk ω
    change 2 * k * momentObs D 0 momentWeight ω ≤ _
    unfold momentObs
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    unfold d momentCorrection
    linarith [le_max_left
      (2 * k * momentWeight (D.posTilde 0 ω i, D.velTilde 0 ω i) -
        momentWeight (D.posTilde 0 ω i, D.velTilde 0 ω i) ^ 2) 0]
  · intro k hk ω
    exact momentCorrection_sum (Finset.range (D.Npart ω))
      (fun i => momentWeight (D.posTilde 0 ω i, D.velTilde 0 ω i))
      (fun i => momentWeight_nn _) k
  · intro k hk
    rw [hadd]
    apply ENNReal.add_ne_top.mpr
    refine ⟨hfinite, ?_⟩
    have hle : momentE D.P (momentObs D 0 (momentCorrection k)) ≤
        momentE D.P (fun ω => (2 * k) * momentObs D 0 d ω) := by
      apply momentE_mono
      intro ω
      unfold momentObs
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      let p := (D.posTilde 0 ω i, D.velTilde 0 ω i)
      apply (momentCorrection_bound hk p).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change momentWeight p ≤ momentWeight p ^ 2
      nlinarith [momentWeight_one p]
    rw [momentE_const_mul _ _ (show 0 ≤ 2 * k by positivity)] at hle
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite) hle

set_option maxHeartbeats 2000000 in
private lemma moment_second_conservation {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin t : ℝ}
    (dhm : DHM2025Input D n0 tFin) (htFin : 0 ≤ tFin)
    (ht : t ∈ Set.Icc 0 tFin) (hN : 0 < D.Nbar)
    (hn0 : ∀ x v, 0 ≤ n0 x v)
    (mc0 : Measurable (momentCorrOne D 0))
    (mct : Measurable (momentCorrOne D t))
    (mp0 : Measurable (momentCorrTwo D 0))
    (mpt : Measurable (momentCorrTwo D t))
    (hi0 : Integrable (fun p : MomentPhase => momentWeight p ^ 2 * n0 p.1 p.2)
      momentMeasure) :
    ENNReal.ofReal D.Nbar⁻¹ *
      momentE momentMeasure (fun p => momentWeight p ^ 2 * momentCorrOne D t p) +
      momentE (momentMeasure.prod momentMeasure)
        (fun p => momentTensor momentWeight p * momentCorrTwo D t p) ≤
    ENNReal.ofReal D.Nbar⁻¹ *
      momentE momentMeasure (fun p => momentWeight p ^ 2 * n0 p.1 p.2) +
      momentE (momentMeasure.prod momentMeasure)
        (fun p => momentTensor momentWeight p * momentTensor (Function.uncurry n0) p) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 tFin := ⟨le_rfl, htFin⟩
  let d := fun p : MomentPhase => momentWeight p ^ 2
  have md : Measurable d := momentWeight_meas.pow_const 2
  have nd : ∀ p, 0 ≤ d p := fun p => sq_nonneg _
  have ha : 0 ≤ D.Nbar⁻¹ := by positivity
  have heq : momentE D.P (fun ω => D.augHamiltonian t ω ^ 2) =
      momentE D.P (fun ω => D.augHamiltonian 0 ω ^ 2) := by
    apply lintegral_congr_ae
    filter_upwards [(dhm.prop1_2_conservation t ht).2] with ω hω
    simp only [hω]
  have hlow :
      momentE D.P (momentObs D t d) + momentE D.P (momentOff D t momentWeight) ≤
        momentE D.P (fun ω => D.augHamiltonian t ω ^ 2) := by
    unfold momentE
    refine (moment_lower_add D.P _ _).trans ?_
    apply lintegral_mono
    intro ω
    exact le_of_eq
      ((ENNReal.ofReal_add (momentObs_nn D t nd ω)
        (momentOff_nn D t momentWeight_nn ω)).symm.trans
          (congrArg ENNReal.ofReal (momentObs_square D t ω).symm))
  have hmain := hlow.trans (heq.le.trans
    (moment_initial_lower_square dhm htFin hN hn0 mc0 hi0))
  have hscale := mul_le_mul_of_nonneg_left hmain
    (show 0 ≤ ENNReal.ofReal (D.Nbar⁻¹ ^ 2) from zero_le)
  have hrewrite : ENNReal.ofReal (D.Nbar⁻¹ ^ 2) =
      ENNReal.ofReal D.Nbar⁻¹ * ENNReal.ofReal D.Nbar⁻¹ := by
    rw [pow_two, ENNReal.ofReal_mul ha]
  rw [mul_add, mul_add, moment_emp_two dhm ht mpt momentWeight_meas momentWeight_nn,
    moment_emp_two dhm h0 mp0 momentWeight_meas momentWeight_nn,
    hrewrite, mul_assoc, mul_assoc,
    moment_emp_one dhm ht mct md nd, moment_emp_one dhm h0 mc0 md nd] at hscale
  refine hscale.trans (add_le_add ?_ ?_)
  · apply mul_le_mul_of_nonneg_left _ zero_le
    exact momentE_mono fun p =>
      mul_le_mul_of_nonneg_left (moment_initial_one dhm htFin hn0 p) (nd p)
  · exact momentE_mono fun p =>
      mul_le_mul_of_nonneg_left (moment_initial_two dhm htFin hn0 p)
        (momentTensor_nn momentWeight_nn p)

private lemma moment_first_real {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ}
    (mf : Measurable f) (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x)
    (ig : Integrable g μ) (h : momentE μ f ≤ momentE μ g) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  rw [momentE_eq ig ng] at h
  have hi := momentE_integrable mf nf
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)
  refine ⟨hi, ?_⟩
  rw [momentE_eq hi nf] at h
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg ng)).mp h

private lemma moment_second_real {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {a : ℝ} (ha : 0 < a)
    {f F : X → ℝ} {g G : Y → ℝ}
    (mf : Measurable f) (mg : Measurable g)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ y, 0 ≤ g y)
    (nF : ∀ x, 0 ≤ F x) (nG : ∀ y, 0 ≤ G y)
    (iF : Integrable F μ) (iG : Integrable G ν)
    (h : ENNReal.ofReal a * momentE μ f + momentE ν g ≤
      ENNReal.ofReal a * momentE μ F + momentE ν G) :
    Integrable f μ ∧ Integrable g ν ∧
    a * (∫ x, f x ∂μ) + (∫ y, g y ∂ν) ≤
      a * (∫ x, F x ∂μ) + (∫ y, G y ∂ν) := by
  rw [momentE_eq iF nF, momentE_eq iG nG,
    ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_add (mul_nonneg ha.le (integral_nonneg nF))
      (integral_nonneg nG)] at h
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  have hd := ENNReal.add_ne_top.mp hfin
  have hf : momentE μ f ≠ ⊤ := by
    intro he
    apply hd.1
    rw [he, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne']
  have fi := momentE_integrable mf nf hf
  have gi := momentE_integrable mg ng hd.2
  refine ⟨fi, gi, ?_⟩
  rw [momentE_eq fi nf, momentE_eq gi ng,
    ← ENNReal.ofReal_mul ha.le,
    ← ENNReal.ofReal_add (mul_nonneg ha.le (integral_nonneg nf))
      (integral_nonneg ng)] at h
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg ha.le (integral_nonneg nF))
      (integral_nonneg nG))).mp h

private lemma moment_four_le (p : MomentPhase) :
    1 + ‖p.2‖ ^ 4 ≤ momentWeight p ^ 2 := by
  unfold momentWeight
  nlinarith [sq_nonneg ‖p.2‖]

private lemma moment_final_bounds {a A M B L r x y z d d₀ u v : ℝ}
    (ha : 0 ≤ a) (hA : 0 ≤ A) (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hL : 1 ≤ 2 * L) (hr : 0 ≤ r)
    (har : a ≤ A * r) (hd₀ : d₀ ≤ M) (hd : y ≤ d)
    (hyn : 0 ≤ y) (hzn : 0 ≤ z)
    (hx : x ≤ 4 * (B * L) * r + 2 * r * M)
    (hs : z ≤ u - v + 4 * (B * L) ^ 2 * r + 2 * r * M ^ 2)
    (hbudget : a * d + u ≤ a * d₀ + v) :
    let C := 1 + (4 * B + 4 * M) + (4 * B ^ 2 + 8 * M ^ 2 + 4 * A * M)
    x ≤ C * L * r ∧ a * y ≤ C * L ^ 2 * r ∧ z ≤ C * L ^ 2 * r := by
  dsimp only
  have hLp : 0 ≤ L := by linarith
  have hL2 : 1 ≤ 4 * L ^ 2 := by nlinarith
  have h1 := mul_le_mul_of_nonneg_right hL (show 0 ≤ 2 * r * M by positivity)
  have h2 := mul_le_mul_of_nonneg_right hL2
    (show 0 ≤ 2 * r * M ^ 2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right hL2
    (show 0 ≤ A * r * M by positivity)
  have h4 := mul_le_mul_of_nonneg_left hd ha
  have h5 := mul_le_mul_of_nonneg_left hd₀ ha
  have h6 := mul_le_mul_of_nonneg_right har hM
  have h7 := mul_nonneg ha hyn
  have h8 : 0 ≤ (1 + (4 * B ^ 2 + 8 * M ^ 2 + 4 * A * M)) * L * r := by
    positivity
  have h9 : 0 ≤ (1 + (4 * B + 4 * M)) * L ^ 2 * r := by positivity
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hx, h1, h8]
  · linarith only [hs, hbudget, h2, h3, h4, h5, h6, h9, hzn]
  · linarith only [hs, hbudget, h2, h3, h4, h5, h6, h7, h9]

set_option maxHeartbeats 5000000 in
/-- **Proposition 5.2 (Quantitative moment upgrades via $H_N$ and $\widetilde H_N^2$, eqs. 5.5–5.7).**
Assumes Gaussian decay of $n_0$ and $n$, mass/energy conservation of $n$, joint measurability,
and $L^1$ integrability/proximity of the 1- and 2-particle correlation functions (`hL1_1`, `hL1_2`),
with a constant `C` uniform across all hard-sphere systems satisfying `α0 ≤ D.α`. -/
theorem prop_moment_upgrade {βDHM Cn α0 : ℝ}
    (hβ : 0 < βDHM) (hCn : 0 < Cn) (hα0 : 0 < α0) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {n : ℝ → Vel → Vel → ℝ} {tFin : ℝ}
      (dhm : DHM2025Input D n0 tFin),
      0 < tFin → 0 < D.εHS → D.εHS < 1 / 2 → α0 ≤ D.α →
      Measurable (Function.uncurry n0) →
      (∀ x v, 0 ≤ n0 x v) →
      (∀ x v, n0 x v ≤ Cn * Real.exp (-(2 * βDHM * ‖v‖ ^ 2))) →
      (∀ tTilde ∈ Set.Icc 0 tFin, Measurable (Function.uncurry (n tTilde))) →
      (∀ tTilde ∈ Set.Icc 0 tFin, ∀ x v, 0 ≤ n tTilde x v) →
      (∀ tTilde ∈ Set.Icc 0 tFin, ∀ x v,
        n tTilde x v ≤ Cn * Real.exp (-(2 * βDHM * ‖v‖ ^ 2))) →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        (∫ x in unitCube3, ∫ v : Vel, n tTilde x v) = (∫ x in unitCube3, ∫ v : Vel, n0 x v)) →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        (∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * n tTilde x v) =
        (∫ x in unitCube3, ∫ v : Vel, ‖v‖ ^ 2 * n0 x v)) →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        Measurable (fun p : Vel × Vel => D.corrFn 1 tTilde (fun _ => p)) ∧
        Integrable (fun p : Vel × Vel => |D.corrFn 1 tTilde (fun _ => p) - n tTilde p.1 p.2|)
          ((volume.restrict unitCube3).prod volume) ∧
        (∫ x in unitCube3, ∫ v : Vel, |D.corrFn 1 tTilde (fun _ => (x, v)) - n tTilde x v|) ≤
          2 * D.εHS ^ dhm.θ) →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        Measurable (fun p : (Vel × Vel) × (Vel × Vel) =>
          D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2)) ∧
        Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          |D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2) -
            n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2|)
          (((volume.restrict unitCube3).prod volume).prod ((volume.restrict unitCube3).prod volume)) ∧
        (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
          |D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
            n tTilde x1 v1 * n tTilde x2 v2|) ≤ 2 * D.εHS ^ dhm.θ) →
      ∀ tTilde ∈ Set.Icc 0 tFin,
        Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 tTilde (fun _ => p) - n tTilde p.1 p.2|)
          ((volume.restrict unitCube3).prod volume) ∧
        Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 4) * D.corrFn 1 tTilde (fun _ => p))
          ((volume.restrict unitCube3).prod volume) ∧
        Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) *
            |D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2) -
              n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2|)
          (((volume.restrict unitCube3).prod volume).prod ((volume.restrict unitCube3).prod volume)) ∧
        (∫ x in unitCube3, ∫ v : Vel,
          (1 + ‖v‖ ^ 2) * |D.corrFn 1 tTilde (fun _ => (x, v)) - n tTilde x v|) ≤
          C * |Real.log D.εHS| * D.εHS ^ dhm.θ ∧
        D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel,
          (1 + ‖v‖ ^ 4) * D.corrFn 1 tTilde (fun _ => (x, v))) ≤
          C * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ ∧
        (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
          (1 + ‖v1‖ ^ 2) * (1 + ‖v2‖ ^ 2) *
            |D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
              n tTilde x1 v1 * n tTilde x2 v2|) ≤
          C * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
  let G := momentGaussian βDHM Cn
  let M := ∫ p, G p ∂momentMeasure
  let B := 2 + βDHM⁻¹
  let A := α0⁻¹
  let C := 1 + (4 * B + 4 * M) + (4 * B ^ 2 + 8 * M ^ 2 + 4 * A * M)
  have mG : Measurable G := momentGaussian_meas _ _
  have nG : ∀ p, 0 ≤ G p := momentGaussian_nn hCn
  have iG : Integrable G momentMeasure := momentGaussian_integrable hβ hCn
  have hM : 0 ≤ M := integral_nonneg nG
  have hB : 0 < B := by unfold B; positivity
  have hA : 0 < A := inv_pos.mpr hα0
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro Ω inst D n0 n tFin dhm htFin he he' hα mn0 nn0 gn0 mn nn gn
    hmass henergy hL1 hL2 t ht
  have ht0 : (0 : ℝ) ∈ Set.Icc 0 tFin := ⟨le_rfl, htFin.le⟩
  let f := momentCorrOne D t
  let F := momentCorrTwo D t
  let g := Function.uncurry (n t)
  let g0 := Function.uncurry n0
  let W := momentWeight
  let V := momentTensor momentWeight
  let μ := momentMeasure
  let ν := momentMeasure.prod momentMeasure
  let L := |Real.log D.εHS|
  let r := D.εHS ^ dhm.θ
  let a := D.Nbar⁻¹
  have hL : 1 ≤ 2 * L := moment_log_lower he he'
  have hLp : 0 ≤ L := abs_nonneg _
  have hr : 0 < r := Real.rpow_pos_of_pos he _
  have hK : 0 ≤ B * L := mul_nonneg hB.le hLp
  obtain ⟨hN, har⟩ := moment_activity hα0 hα he he' dhm.hθ_le
  have ha : 0 < a := inv_pos.mpr hN
  have mw : Measurable W := momentWeight_meas
  have nw : ∀ p, 0 ≤ W p := momentWeight_nn
  have mv : Measurable V := momentTensor_meas mw
  have nv : ∀ p, 0 ≤ V p := momentTensor_nn nw
  have mf : Measurable f := (hL1 t ht).1
  have mF : Measurable F := (hL2 t ht).1
  have mg : Measurable g := mn t ht
  have mg0 : Measurable g0 := mn0
  have nf : ∀ p, 0 ≤ f p := fun p => dhm.corrFn_nonneg 1 t ht _
  have nF : ∀ p, 0 ≤ F p := fun p => dhm.corrFn_nonneg 2 t ht _
  have ng : ∀ p, 0 ≤ g p := fun p => nn t ht _ _
  have ng0 : ∀ p, 0 ≤ g0 p := fun p => nn0 _ _
  have gg : ∀ p, g p ≤ Cn * Real.exp (-(2 * βDHM * ‖p.2‖ ^ 2)) :=
    fun p => gn t ht _ _
  have gg0 : ∀ p, g0 p ≤ Cn * Real.exp (-(2 * βDHM * ‖p.2‖ ^ 2)) :=
    fun p => gn0 _ _
  obtain ⟨ig, ieg, iwg, idg⟩ := moment_data_integrable hβ hCn mg ng gg
  obtain ⟨ig0, ieg0, iwg0, idg0⟩ := moment_data_integrable hβ hCn mg0 ng0 gg0
  have hwg : (∫ p, W p * g p ∂μ) = ∫ p, W p * g0 p ∂μ :=
    moment_mass_energy ig ieg ig0 ieg0 (hmass t ht) (henergy t ht)
  have hdom : ∀ p, W p * g p ≤ G p := by
    intro p
    apply le_trans _ (moment_gaussian_dom hβ hCn gg p)
    apply mul_le_mul_of_nonneg_right _ (ng p)
    change momentWeight p ≤ momentWeight p ^ 2
    nlinarith [momentWeight_one p]
  have hd0 : (∫ p, W p ^ 2 * g0 p ∂μ) ≤ M :=
    integral_mono idg0 iG (moment_gaussian_dom hβ hCn gg0)
  have ivg0 : Integrable (fun p => V p * momentTensor g0 p) ν := by
    change Integrable
      (fun p => momentTensor momentWeight p * momentTensor g0 p)
      (momentMeasure.prod momentMeasure)
    rw [moment_weighted_tensor]
    exact momentTensor_integrable (mw.mul mg0) iwg0
  have ivg : Integrable (fun p => V p * momentTensor g p) ν := by
    change Integrable
      (fun p => momentTensor momentWeight p * momentTensor g p)
      (momentMeasure.prod momentMeasure)
    rw [moment_weighted_tensor]
    exact momentTensor_integrable (mw.mul mg) iwg
  have hvg : (∫ p, V p * momentTensor g p ∂ν) =
      ∫ p, V p * momentTensor g0 p ∂ν := by
    change (∫ p, momentTensor momentWeight p * momentTensor g p
        ∂(momentMeasure.prod momentMeasure)) =
      ∫ p, momentTensor momentWeight p * momentTensor g0 p
        ∂(momentMeasure.prod momentMeasure)
    rw [moment_weighted_tensor, moment_weighted_tensor]
    exact (momentTensor_integral (mw.mul mg) iwg).trans
      ((congrArg (fun z : ℝ => z ^ 2) hwg).trans
        (momentTensor_integral (mw.mul mg0) iwg0).symm)
  have hc1 := moment_first_conservation dhm htFin.le ht nn0
    (hL1 0 ht0).1 mf
  obtain ⟨iwf, hwf⟩ := moment_first_real (mw.mul mf)
    (fun p => mul_nonneg (nw p) (nf p))
    (fun p => mul_nonneg (nw p) (ng0 p)) iwg0 hc1
  have hwf' : (∫ p, W p * f p ∂μ) ≤ ∫ p, W p * g p ∂μ :=
    hwf.trans_eq hwg.symm
  have hc2 := moment_second_conservation dhm htFin.le ht hN nn0
    (hL1 0 ht0).1 mf (hL2 0 ht0).1 mF idg0
  obtain ⟨idf, ivF, hbudget⟩ := moment_second_real ha
    ((mw.pow_const 2).mul mf) (mv.mul mF)
    (fun p => mul_nonneg (sq_nonneg _) (nf p))
    (fun p => mul_nonneg (nv p) (nF p))
    (fun p => mul_nonneg (sq_nonneg _) (ng0 p))
    (fun p => mul_nonneg (nv p) (momentTensor_nn ng0 p))
    idg0 ivg0 hc2
  have hbudget' :
      a * (∫ p, W p ^ 2 * f p ∂μ) + (∫ p, V p * F p ∂ν) ≤
        a * (∫ p, W p ^ 2 * g0 p ∂μ) + (∫ p, V p * momentTensor g p ∂ν) := by
    rw [hvg]
    exact hbudget
  have hil1 : Integrable (fun p => |f p - g p|) μ := (hL1 t ht).2.1
  have hil2 : Integrable (fun p => |F p - momentTensor g p|) ν := (hL2 t ht).2.1
  have hl1 : (∫ p, |f p - g p| ∂μ) ≤ 2 * r := by
    rw [moment_integral_one hil1]
    exact (hL1 t ht).2.2
  have hl2 : (∫ p, |F p - momentTensor g p| ∂ν) ≤ 2 * r := by
    rw [moment_integral_two hil2]
    exact (hL2 t ht).2.2
  have htail : ∀ p, W p ≤ B * L ∨ W p * g p ≤ r * G p :=
    moment_tail hβ hCn he he' dhm.hθ_le gg
  obtain ⟨iabs, habs⟩ := moment_scheffe mw mf mg nw nf ng nG hK hr.le
    iwf iwg iG hil1 hl1 htail
  have iGG := momentTensor_integrable mG iG
  have hGG : (∫ p, momentTensor G p ∂ν) = M ^ 2 :=
    momentTensor_integral mG iG
  have htail2 : ∀ p, V p ≤ (B * L) ^ 2 ∨
      V p * momentTensor g p ≤ r * momentTensor G p :=
    moment_tensor_tail hK hr.le ng nG hdom htail
  obtain ⟨iabs2, habs2⟩ := moment_scheffe mv mF (momentTensor_meas mg)
    nv nF (momentTensor_nn ng) (momentTensor_nn nG)
    (sq_nonneg (B * L)) hr.le ivF ivg iGG hil2 hl2 htail2
  rw [hGG] at habs2
  let Y := fun p : MomentPhase => (1 + ‖p.2‖ ^ 4) * f p
  have mY : Measurable Y := by
    exact (measurable_const.add (measurable_snd.norm.pow_const 4)).mul mf
  have nY : ∀ p, 0 ≤ Y p := by
    intro p
    exact mul_nonneg (by positivity) (nf p)
  have hY : ∀ p, Y p ≤ W p ^ 2 * f p :=
    fun p => mul_le_mul_of_nonneg_right (moment_four_le p) (nf p)
  have iY : Integrable Y μ := moment_integrable_mono idf mY nY hY
  have hYi : (∫ p, Y p ∂μ) ≤ ∫ p, W p ^ 2 * f p ∂μ :=
    integral_mono iY idf hY
  have hYn : 0 ≤ ∫ p, Y p ∂μ := integral_nonneg nY
  have hZn : 0 ≤ ∫ p, V p * |F p - momentTensor g p| ∂ν :=
    integral_nonneg (fun p => mul_nonneg (nv p) (abs_nonneg _))
  have hx : (∫ p, W p * |f p - g p| ∂μ) ≤
      4 * (B * L) * r + 2 * r * M := by
    change (∫ p, W p * |f p - g p| ∂μ) ≤
      (∫ p, W p * f p ∂μ) - (∫ p, W p * g p ∂μ) +
        4 * (B * L) * r + 2 * r * M at habs
    linarith only [habs, hwf']
  obtain ⟨hx', hy', hz'⟩ := moment_final_bounds ha.le hA.le hM hB.le hL hr.le
    har hd0 hYi hYn hZn hx habs2 hbudget'
  refine ⟨iabs, iY, iabs2, ?_, ?_, ?_⟩
  · rw [moment_integral_one iabs] at hx'
    exact hx'
  · rw [moment_integral_one iY] at hy'
    exact hy'
  · rw [moment_integral_two iabs2] at hz'
    exact hz'

private lemma measurable_nat_ennreal {Ω : Type*} [MeasurableSpace Ω] {u : Ω → ℕ}
    (hu : Measurable u) : Measurable (fun ω => (u ω : ℝ≥0∞)) :=
  measurable_from_top.comp hu

private lemma measurable_ennreal_tsum {Ω ι : Type*} [MeasurableSpace Ω] [Countable ι]
    {f : ι → Ω → ℝ≥0∞} (hf : ∀ k, Measurable (f k)) :
    Measurable (fun ω => ∑' k, f k ω) := by
  have heq : (fun ω => ∑' k, f k ω) = fun ω => ⨆ s : Finset ι, ∑ k ∈ s, f k ω := by
    ext ω; exact ENNReal.tsum_eq_iSup_sum
  rw [heq]
  exact Measurable.iSup fun s => Finset.measurable_sum s fun k _ => hf k

private lemma ennreal_tsum_mul_tsum {ι κ : Type*} (a : ι → ℝ≥0∞) (b : κ → ℝ≥0∞) :
    (∑' k, a k) * (∑' l, b l) = ∑' p : ι × κ, a p.1 * b p.2 := by
  rw [← ENNReal.tsum_mul_right]
  simp_rw [← ENNReal.tsum_mul_left]
  exact (ENNReal.tsum_prod' (f := fun p : ι × κ => a p.1 * b p.2)).symm

private lemma ennreal_tsum_finset_sum {ι α : Type*} (s : Finset α) (f : ι → α → ℝ≥0∞) :
    (∑' k, ∑ j ∈ s, f k j) = ∑ j ∈ s, ∑' k, f k j := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp_rw [Finset.sum_cons, ENNReal.tsum_add, ih]

private lemma exists_nat_lower_envelope {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (n : Ω → ℕ) :
    ∃ u : Ω → ℕ, Measurable u ∧ (∀ ω, u ω ≤ n ω) ∧
      (∫⁻ ω, (u ω : ℝ≥0∞) ∂P) = ∫⁻ ω, (n ω : ℝ≥0∞) ∂P := by
  obtain ⟨H, hHm, hHle, hHeq⟩ := exists_measurable_le_lintegral_eq P (fun ω => (n ω : ℝ≥0∞))
  have hHfin : ∀ ω, H ω ≠ ⊤ := fun ω =>
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top (n ω)) (hHle ω)
  let u : Ω → ℕ := fun ω => Nat.ceil (H ω).toReal
  have hum : Measurable u := Nat.ceil_mono.measurable.comp hHm.ennreal_toReal
  have hule : ∀ ω, u ω ≤ n ω := fun ω => Nat.ceil_le.mpr (by
    simpa only [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hHle ω))
  have hHu : ∀ ω, H ω ≤ (u ω : ℝ≥0∞) := fun ω => by
    rw [← ENNReal.ofReal_toReal (hHfin ω), ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)
  refine ⟨u, hum, hule, le_antisymm (lintegral_mono fun ω => Nat.cast_le.mpr (hule ω)) ?_⟩
  rw [hHeq]
  exact lintegral_mono hHu

private lemma nat_lower_envelope_add {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n₁ n₂ u₁ u₂ : Ω → ℕ} (hm₁ : Measurable u₁)
    (heq₁ : (∫⁻ ω, (u₁ ω : ℝ≥0∞) ∂P) = ∫⁻ ω, (n₁ ω : ℝ≥0∞) ∂P)
    (heq₂ : (∫⁻ ω, (u₂ ω : ℝ≥0∞) ∂P) = ∫⁻ ω, (n₂ ω : ℝ≥0∞) ∂P)
    (hadd : (∫⁻ ω, ((n₁ ω + n₂ ω : ℕ) : ℝ≥0∞) ∂P) =
      (∫⁻ ω, (n₁ ω : ℝ≥0∞) ∂P) + (∫⁻ ω, (n₂ ω : ℝ≥0∞) ∂P)) :
    (∫⁻ ω, ((u₁ ω + u₂ ω : ℕ) : ℝ≥0∞) ∂P) = ∫⁻ ω, ((n₁ ω + n₂ ω : ℕ) : ℝ≥0∞) ∂P := by
  simp_rw [Nat.cast_add]
  rw [lintegral_add_left (measurable_nat_ennreal hm₁), heq₁, heq₂]
  simpa only [Nat.cast_add] using hadd.symm

private lemma nat_lower_envelope_choose2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {n u : Ω → ℕ} (hm : Measurable u) (hle : ∀ ω, u ω ≤ n ω)
    (heq : (∫⁻ ω, (u ω : ℝ≥0∞) ∂P) = ∫⁻ ω, (n ω : ℝ≥0∞) ∂P)
    (hfin : (∫⁻ ω, (n ω : ℝ≥0∞) ∂P) ≠ ⊤) :
    (∫⁻ ω, ((u ω * (u ω - 1) : ℕ) : ℝ≥0∞) ∂P) =
      ∫⁻ ω, ((n ω * (n ω - 1) : ℕ) : ℝ≥0∞) ∂P := by
  refine le_antisymm ?_ ?_
  · refine lintegral_mono fun ω => Nat.cast_le.mpr ?_
    exact Nat.mul_le_mul (hle ω) (Nat.sub_le_sub_right (hle ω) 1)
  · obtain ⟨f, hfm, hf, hfeq⟩ := exists_measurable_le_lintegral_eq P
      (fun ω => ((n ω * (n ω - 1) : ℕ) : ℝ≥0∞))
    rw [hfeq]
    have hae : ∀ᵐ ω ∂P, f ω ≤ ((u ω * (u ω - 1) : ℕ) : ℝ≥0∞) := by
      let E : Set Ω := {ω | ((u ω * (u ω - 1) : ℕ) : ℝ≥0∞) < f ω}
      have hEm : MeasurableSet E :=
        measurableSet_lt (measurable_nat_ennreal (hm.mul (hm.sub measurable_const))) hfm
      have hsub : ∀ ω, (u ω : ℝ≥0∞) + E.indicator (1 : Ω → ℝ≥0∞) ω ≤ (n ω : ℝ≥0∞) := by
        intro ω
        by_cases hω : ω ∈ E
        · rw [Set.indicator_of_mem hω, Pi.one_apply]
          have hlt : u ω * (u ω - 1) < n ω * (n ω - 1) := by
            by_contra hge
            push_neg at hge
            have h1 : ((n ω * (n ω - 1) : ℕ) : ℝ≥0∞) ≤ ((u ω * (u ω - 1) : ℕ) : ℝ≥0∞) :=
              Nat.cast_le.mpr hge
            exact not_lt_of_ge ((hf ω).trans h1) hω
          have hlt' : u ω < n ω := by
            by_contra hge
            push_neg at hge
            have heq' : u ω = n ω := le_antisymm (hle ω) hge
            rw [heq'] at hlt
            exact lt_irrefl _ hlt
          exact_mod_cast (Nat.succ_le_of_lt hlt')
        · rw [Set.indicator_of_notMem hω, add_zero]
          exact Nat.cast_le.mpr (hle ω)
      have hle_int := lintegral_mono (μ := P) hsub
      rw [lintegral_add_left (measurable_nat_ennreal hm), lintegral_indicator_one hEm, heq] at hle_int
      have hP0 : P E = 0 := by
        have h2 : (∫⁻ ω, (n ω : ℝ≥0∞) ∂P) + P E ≤ (∫⁻ ω, (n ω : ℝ≥0∞) ∂P) + 0 := by
          simpa only [add_zero] using hle_int
        exact nonpos_iff_eq_zero.mp ((ENNReal.add_le_add_iff_left hfin).mp h2)
      rw [ae_iff]
      convert hP0 using 2
      ext ω; simp [E]
    exact lintegral_mono_ae hae

private lemma emp_count_identities {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) {tTilde : ℝ} (ht : tTilde ∈ Set.Icc 0 tFin)
    (hNbar : 0 < D.Nbar) {A : Set (Vel × Vel)} (hAm : MeasurableSet A) :
    let cnt : Ω → ℕ := fun samp =>
      ((Finset.range (D.Npart samp)).filter fun j =>
        (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A).card
    (∫⁻ samp, (cnt samp : ℝ≥0∞) ∂D.P) =
      ENNReal.ofReal D.Nbar *
        ∫⁻ x in unitCube3, ∫⁻ v : Vel,
          A.indicator (fun _ => (1 : ℝ≥0∞)) (x, v) *
            ENNReal.ofReal (D.corrFn 1 tTilde (fun _ => (x, v))) ∧
    (∫⁻ samp, ((cnt samp * (cnt samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) =
      ENNReal.ofReal (D.Nbar ^ 2) *
        ∫⁻ x1 in unitCube3, ∫⁻ v1 : Vel, ∫⁻ x2 in unitCube3, ∫⁻ v2 : Vel,
          A.indicator (fun _ => (1 : ℝ≥0∞)) (x1, v1) *
          A.indicator (fun _ => (1 : ℝ≥0∞)) (x2, v2) *
            ENNReal.ofReal (D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2))) := by
  intro cnt
  let φ : Vel × Vel → ℝ≥0∞ := A.indicator (fun _ => (1 : ℝ≥0∞))
  have hφm : Measurable φ := measurable_const.indicator hAm
  have hsum1 : ∀ samp,
      (cnt samp : ℝ≥0∞) =
        ENNReal.ofReal D.Nbar *
          (ENNReal.ofReal D.Nbar⁻¹ *
            ∑ j ∈ Finset.range (D.Npart samp),
              φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) := by
    intro samp
    rw [← mul_assoc, ← ENNReal.ofReal_mul hNbar.le, mul_inv_cancel₀ hNbar.ne',
      ENNReal.ofReal_one, one_mul]
    have hcard :
        ∑ j ∈ Finset.range (D.Npart samp),
          φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j) =
        ((Finset.range (D.Npart samp)).filter fun j =>
          (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A).card := by
      rw [Finset.card_filter]; push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [φ]
      by_cases h : (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A <;> simp [h]
    exact hcard.symm
  have hsum2 : ∀ samp,
      ((cnt samp * (cnt samp - 1) : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal (D.Nbar ^ 2) *
          (ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
            ∑ i ∈ Finset.range (D.Npart samp),
              ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
                φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) *
                φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) := by
    intro samp
    rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D.Nbar)]
    have hinv : D.Nbar ^ 2 * D.Nbar⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hNbar.ne', one_pow]
    rw [hinv, ENNReal.ofReal_one, one_mul]
    let S := (Finset.range (D.Npart samp)).filter fun j =>
      (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A
    have hprod :
        ∑ i ∈ Finset.range (D.Npart samp),
          ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
            φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) *
            φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j) =
        ((S.card * (S.card - 1) : ℕ) : ℝ≥0∞) := by
      have h1 : ∀ i ∈ Finset.range (D.Npart samp),
          ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
            φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) *
            φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j) =
          if i ∈ S then ((S.card - 1 : ℕ) : ℝ≥0∞) else 0 := by
        intro i hi
        by_cases hiS : i ∈ S
        · rw [if_pos hiS]
          have hmem : (D.posTilde tTilde samp i, D.velTilde tTilde samp i) ∈ A :=
            (Finset.mem_filter.mp hiS).2
          have hφi : φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) = 1 :=
            Set.indicator_of_mem hmem _
          simp_rw [hφi, one_mul]
          have hfilt :
              ∑ j ∈ (Finset.range (D.Npart samp)).erase i,
                φ (D.posTilde tTilde samp j, D.velTilde tTilde samp j) =
              ((S.erase i).card : ℝ≥0∞) := by
            have hSe : S.erase i = ((Finset.range (D.Npart samp)).erase i).filter fun j =>
                (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A := by
              ext j; simp [S, and_assoc, and_left_comm]
            rw [hSe, Finset.card_filter]; push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [φ]
            by_cases h : (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A <;> simp [h]
          rw [hfilt, Finset.card_erase_of_mem hiS]
        · rw [if_neg hiS]
          have hnotmem : (D.posTilde tTilde samp i, D.velTilde tTilde samp i) ∉ A := fun h =>
            hiS (Finset.mem_filter.mpr ⟨hi, h⟩)
          have hφi : φ (D.posTilde tTilde samp i, D.velTilde tTilde samp i) = 0 :=
            Set.indicator_of_notMem hnotmem _
          simp [hφi]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      have hfilt_eq : (Finset.range (D.Npart samp)).filter (· ∈ S) = S := by ext i; simp [S]
      rw [hfilt_eq, Finset.sum_const, nsmul_eq_mul, Nat.cast_mul]
    exact hprod.symm
  constructor
  · simp_rw [hsum1]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dhm.emp_expect_1 tTilde φ ht hφm]
  · simp_rw [hsum2]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, dhm.emp_expect_2 tTilde φ ht hφm]

private def empDyadSet (h : Vel × Vel → ℝ) (m k : ℕ) : Set (Vel × Vel) :=
  {p | ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m ≤ h p ∧ h p < ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m}

private noncomputable def empDyadCoeff (m k : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)

private noncomputable def empDyadApprox (h : Vel × Vel → ℝ) (m : ℕ) (p : Vel × Vel) : ℝ≥0∞ :=
  ∑' k : ℕ, empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p

private lemma empDyadSet_meas {h : Vel × Vel → ℝ} (hh : Measurable h) (m k : ℕ) :
    MeasurableSet (empDyadSet h m k) :=
  (measurableSet_le measurable_const hh).inter (measurableSet_lt hh measurable_const)

private lemma empDyadSet_disj {h : Vel × Vel → ℝ} (m : ℕ) {k l : ℕ} (hne : k ≠ l) :
    Disjoint (empDyadSet h m k) (empDyadSet h m l) := by
  rw [Set.disjoint_left]
  intro p hk hl
  apply hne
  have h1 : ((k + 1 : ℕ) : ℝ) < ((l + 2 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp (hk.1.trans_lt hl.2)
  have h2 : ((l + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) :=
    (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mp (hl.1.trans_lt hk.2)
  have h1' : k + 1 < l + 2 := by exact_mod_cast h1
  have h2' : l + 1 < k + 2 := by exact_mod_cast h2
  omega

private lemma empDyadApprox_meas {h : Vel × Vel → ℝ} (hh : Measurable h) (m : ℕ) :
    Measurable (empDyadApprox h m) :=
  measurable_ennreal_tsum fun k => measurable_const.mul (measurable_const.indicator (empDyadSet_meas hh m k))

private lemma empDyadApprox_le {h : Vel × Vel → ℝ} (m : ℕ) (p : Vel × Vel) :
    empDyadApprox h m p ≤ ENNReal.ofReal (h p) := by
  dsimp only [empDyadApprox]
  by_cases hpos : (1 : ℝ) / (2 : ℝ) ^ m ≤ h p
  · let k0 : ℕ := Nat.floor (h p * (2 : ℝ) ^ m) - 1
    have hfl_ge : 1 ≤ Nat.floor (h p * (2 : ℝ) ^ m) :=
      Nat.le_floor (by rw [Nat.cast_one]; exact (div_le_iff₀ (by positivity)).mp hpos)
    have hnn : 0 ≤ h p * (2 : ℝ) ^ m := by
      have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
      exact mul_nonneg (this.le.trans hpos) (by positivity)
    have hk0_mem : p ∈ empDyadSet h m k0 := by
      dsimp only [empDyadSet, k0]
      have h1 : (Nat.floor (h p * (2 : ℝ) ^ m) - 1 + 1 : ℕ) = Nat.floor (h p * (2 : ℝ) ^ m) :=
        Nat.sub_add_cancel hfl_ge
      have h2 : (Nat.floor (h p * (2 : ℝ) ^ m) - 1 + 2 : ℕ) = Nat.floor (h p * (2 : ℝ) ^ m) + 1 := by omega
      rw [h1, h2]
      refine ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr (Nat.floor_le hnn),
        (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr ?_⟩
      have hfl : ((Nat.floor (h p * (2 : ℝ) ^ m) + 1 : ℕ) : ℝ) = (Nat.floor (h p * (2 : ℝ) ^ m) : ℝ) + 1 := by
        simp
      rw [hfl]
      exact Nat.lt_floor_add_one (h p * (2 : ℝ) ^ m)
    rw [tsum_eq_single k0 (fun k hne => by
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp (empDyadSet_disj m hne.symm) hk0_mem), mul_zero]),
      Set.indicator_of_mem hk0_mem, mul_one]
    exact ENNReal.ofReal_le_ofReal hk0_mem.1
  · push_neg at hpos
    have h0 : ∀ k, empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p = 0 := by
      intro k
      have hnot : p ∉ empDyadSet h m k := fun hk => by
        have h1 : (1 : ℝ) / (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m :=
          div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos k) (by positivity)
        linarith [hk.1]
      rw [Set.indicator_of_notMem hnot, mul_zero]
    simp [h0]

private lemma empDyadApprox_tendsto {h : Vel × Vel → ℝ} (p : Vel × Vel) :
    Tendsto (fun m => empDyadApprox h m p) atTop (𝓝 (ENNReal.ofReal (h p))) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun m : ℕ => ENNReal.ofReal (h p - 1 / (2 : ℝ) ^ m)) ?_ tendsto_const_nhds ?_
    (fun m => empDyadApprox_le m p)
  · have h1 : Tendsto (fun m : ℕ => ENNReal.ofReal (h p - 1 / (2 : ℝ) ^ m)) atTop
        (𝓝 (ENNReal.ofReal (h p - 0))) := by
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_const_nhds.sub ?_)
      have hpow : Tendsto (fun m : ℕ => ((2 : ℝ)⁻¹) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      simpa only [one_div, inv_pow] using hpow
    simpa only [sub_zero] using h1
  · intro m
    by_cases hpos : (1 : ℝ) / (2 : ℝ) ^ m ≤ h p
    · let k0 : ℕ := Nat.floor (h p * (2 : ℝ) ^ m) - 1
      have hfl_ge : 1 ≤ Nat.floor (h p * (2 : ℝ) ^ m) :=
        Nat.le_floor (by rw [Nat.cast_one]; exact (div_le_iff₀ (by positivity)).mp hpos)
      have hnn : 0 ≤ h p * (2 : ℝ) ^ m := by
        have : (0 : ℝ) < 1 / (2 : ℝ) ^ m := by positivity
        exact mul_nonneg (this.le.trans hpos) (by positivity)
      have hk0_mem : p ∈ empDyadSet h m k0 := by
        dsimp only [empDyadSet, k0]
        have h1 : (Nat.floor (h p * (2 : ℝ) ^ m) - 1 + 1 : ℕ) = Nat.floor (h p * (2 : ℝ) ^ m) :=
          Nat.sub_add_cancel hfl_ge
        have h2 : (Nat.floor (h p * (2 : ℝ) ^ m) - 1 + 2 : ℕ) = Nat.floor (h p * (2 : ℝ) ^ m) + 1 := by omega
        rw [h1, h2]
        refine ⟨(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr (Nat.floor_le hnn),
          (lt_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr ?_⟩
        have hfl : ((Nat.floor (h p * (2 : ℝ) ^ m) + 1 : ℕ) : ℝ) = (Nat.floor (h p * (2 : ℝ) ^ m) : ℝ) + 1 := by
          simp
        rw [hfl]
        exact Nat.lt_floor_add_one (h p * (2 : ℝ) ^ m)
      calc ENNReal.ofReal (h p - 1 / (2 : ℝ) ^ m)
          ≤ empDyadCoeff m k0 := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hdiff : ((k0 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m - 1 / (2 : ℝ) ^ m =
                ((k0 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by push_cast; ring
            linarith [hk0_mem.2]
        _ = empDyadCoeff m k0 * (empDyadSet h m k0).indicator (fun _ => 1) p := by
            rw [Set.indicator_of_mem hk0_mem, mul_one]
        _ ≤ empDyadApprox h m p := le_tsum (f := fun j => empDyadCoeff m j * (empDyadSet h m j).indicator (fun _ => 1) p) k0
    · dsimp only
      rw [ENNReal.ofReal_of_nonpos (by linarith [not_le.mp hpos])]
      exact zero_le

private lemma empDyadApprox_mono {h : Vel × Vel → ℝ} (m : ℕ) (p : Vel × Vel) :
    empDyadApprox h m p ≤ empDyadApprox h (m + 1) p := by
  by_cases hex : ∃ k, p ∈ empDyadSet h m k
  · obtain ⟨k, hk⟩ := hex
    dsimp only [empDyadApprox]
    rw [tsum_eq_single k (fun k' hne => by
      rw [Set.indicator_of_notMem (Set.disjoint_left.mp (empDyadSet_disj m hne.symm) hk), mul_zero]),
      Set.indicator_of_mem hk, mul_one]
    have hL : ((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      rw [pow_succ]; push_cast; ring
    have hR : ((2 * k + 2 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
      rw [pow_succ]; push_cast; ring
    have hM : ((2 * k + 1 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((2 * k + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
      push_cast; ring
    by_cases hmid : ((2 * k + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) ≤ h p
    · have hmem : p ∈ empDyadSet h (m + 1) (2 * k + 2) := ⟨hmid, by rw [hR]; exact hk.2⟩
      calc empDyadCoeff m k
          ≤ empDyadCoeff (m + 1) (2 * k + 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← hL]; apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
        _ = empDyadCoeff (m + 1) (2 * k + 2) * (empDyadSet h (m + 1) (2 * k + 2)).indicator (fun _ => 1) p := by
            rw [Set.indicator_of_mem hmem, mul_one]
        _ ≤ ∑' j : ℕ, empDyadCoeff (m + 1) j * (empDyadSet h (m + 1) j).indicator (fun _ => 1) p :=
            le_tsum (f := fun j => empDyadCoeff (m + 1) j * (empDyadSet h (m + 1) j).indicator (fun _ => 1) p) (2 * k + 2)
    · push_neg at hmid
      have hmem : p ∈ empDyadSet h (m + 1) (2 * k + 1) := ⟨by rw [hL]; exact hk.1, by rw [hM]; exact hmid⟩
      calc empDyadCoeff m k
          = empDyadCoeff (m + 1) (2 * k + 1) := by dsimp only [empDyadCoeff]; rw [hL]
        _ = empDyadCoeff (m + 1) (2 * k + 1) * (empDyadSet h (m + 1) (2 * k + 1)).indicator (fun _ => 1) p := by
            rw [Set.indicator_of_mem hmem, mul_one]
        _ ≤ ∑' j : ℕ, empDyadCoeff (m + 1) j * (empDyadSet h (m + 1) j).indicator (fun _ => 1) p :=
            le_tsum (f := fun j => empDyadCoeff (m + 1) j * (empDyadSet h (m + 1) j).indicator (fun _ => 1) p) (2 * k + 1)
  · push_neg at hex
    have h0 : empDyadApprox h m p = 0 := by
      dsimp only [empDyadApprox]; simp [Set.indicator_of_notMem (hex _)]
    rw [h0]; exact zero_le

private lemma emp_single_field_L2 {Ω : Type*} [MeasurableSpace Ω]
    {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {n : ℝ → Vel → Vel → ℝ} {tFin : ℝ}
    (dhm : DHM2025Input D n0 tFin) {tTilde : ℝ} (ht : tTilde ∈ Set.Icc 0 tFin)
    (hNbar : 0 < D.Nbar)
    {g : Vel × Vel → ℝ} (hgm : Measurable g)
    (hgn : Integrable (fun p : Vel × Vel => g p * n tTilde p.1 p.2)
      ((volume.restrict unitCube3).prod volume))
    (hgf1 : Integrable (fun p : Vel × Vel => |g p| * D.corrFn 1 tTilde (fun _ => p))
      ((volume.restrict unitCube3).prod volume))
    (hg2f1 : Integrable (fun p : Vel × Vel => g p ^ 2 * D.corrFn 1 tTilde (fun _ => p))
      ((volume.restrict unitCube3).prod volume))
    (hg2f2 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
      |g p.1| * |g p.2| * D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2))
      (((volume.restrict unitCube3).prod volume).prod ((volume.restrict unitCube3).prod volume))) :
    let X : Ω → ℝ := fun samp =>
      D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
        g (D.posTilde tTilde samp j, D.velTilde tTilde samp j)
    let μ0 : ℝ := ∫ x in unitCube3, ∫ v : Vel, g (x, v) * n tTilde x v
    Measurable X ∧
    Integrable (fun samp => (X samp - μ0) ^ 2) D.P ∧
    (∫ samp, (X samp - μ0) ^ 2 ∂D.P) =
      D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel,
        g (x, v) ^ 2 * D.corrFn 1 tTilde (fun _ => (x, v))) +
      (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
        g (x1, v1) * g (x2, v2) *
          (D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
            n tTilde x1 v1 * n tTilde x2 v2)) -
      2 * μ0 * (∫ x in unitCube3, ∫ v : Vel,
        g (x, v) * (D.corrFn 1 tTilde (fun _ => (x, v)) - n tTilde x v)) := by
  haveI : IsProbabilityMeasure D.P := dhm.isProb
  intro X μ0
  let ν : Measure (Vel × Vel) := (volume.restrict unitCube3).prod volume
  let f1 : Vel × Vel → ℝ := fun p => D.corrFn 1 tTilde (fun _ => p)
  let f2 : (Vel × Vel) × (Vel × Vel) → ℝ := fun p =>
    D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2)
  have hf1_nn : ∀ p, 0 ≤ f1 p := fun p => dhm.corrFn_nonneg 1 tTilde ht _
  have hf2_nn : ∀ p, 0 ≤ f2 p := fun p => dhm.corrFn_nonneg 2 tTilde ht _
  have hf1_m : Measurable f1 :=
    (dhm.corrFn_measurable 1 tTilde ht).comp (measurable_pi_iff.mpr fun _ => measurable_id)
  have hf2_m : Measurable f2 :=
    (dhm.corrFn_measurable 2 tTilde ht).comp (measurable_pi_iff.mpr fun k => by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact measurable_fst
      · simp only [hk, ↓reduceIte]; exact measurable_snd)
  let gp : Vel × Vel → ℝ := fun p => max (g p) 0
  let gm : Vel × Vel → ℝ := fun p => max (-g p) 0
  have hgp_m : Measurable gp := hgm.max measurable_const
  have hgm_m : Measurable gm := hgm.neg.max measurable_const
  have hgp_nn : ∀ p, 0 ≤ gp p := fun _ => le_max_right _ _
  have hgm_nn : ∀ p, 0 ≤ gm p := fun _ => le_max_right _ _
  have hg_sub : ∀ p, gp p - gm p = g p := fun p => by
    dsimp only [gp, gm]
    rcases le_total 0 (g p) with h | h <;> simp [max_eq_left, max_eq_right, h, neg_nonpos.mpr,
      neg_nonneg.mpr]
  have hg_abs : ∀ p, gp p + gm p = |g p| := fun p => by
    dsimp only [gp, gm]
    rcases le_total 0 (g p) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), add_zero, abs_of_nonneg h]
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_add, abs_of_nonpos h]
  have hg_sq : ∀ p, gp p ^ 2 + gm p ^ 2 = g p ^ 2 := fun p => by
    dsimp only [gp, gm]
    rcases le_total 0 (g p) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
  let cntOf (A : Set (Vel × Vel)) (samp : Ω) : ℕ :=
    ((Finset.range (D.Npart samp)).filter fun j =>
      (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ A).card
  have hlin1 : ∀ {F : Vel × Vel → ℝ≥0∞}, Measurable F →
      (∫⁻ x in unitCube3, ∫⁻ v : Vel, F (x, v)) = ∫⁻ p, F p ∂ν := fun hFm =>
    (lintegral_prod _ hFm.aemeasurable).symm
  have hlin2 : ∀ {F : (Vel × Vel) × (Vel × Vel) → ℝ≥0∞}, Measurable F →
      (∫⁻ x1 in unitCube3, ∫⁻ v1 : Vel, ∫⁻ x2 in unitCube3, ∫⁻ v2 : Vel,
        F ((x1, v1), (x2, v2))) = ∫⁻ p, F p ∂(ν.prod ν) := by
    intro F hFm
    symm
    rw [lintegral_prod _ hFm.aemeasurable, lintegral_prod _ hFm.lintegral_prod_right'.aemeasurable]
    refine lintegral_congr fun x1 => lintegral_congr fun v1 => ?_
    exact lintegral_prod _ (hFm.comp measurable_prodMk_left).aemeasurable
  have hcnt_fin : ∀ {A : Set (Vel × Vel)}, MeasurableSet A →
      ∀ {c : ℝ}, 0 < c → (∀ p ∈ A, c ≤ |g p|) →
      (∫⁻ samp, (cntOf A samp : ℝ≥0∞) ∂D.P) ≠ ⊤ := by
    intro A hAm c hc hAc
    rw [(emp_count_identities dhm ht hNbar hAm).1]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [hlin1 (F := fun p => A.indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
      ((measurable_const.indicator hAm).mul (ENNReal.measurable_ofReal.comp hf1_m))]
    have hint_fin : (∫⁻ p, ENNReal.ofReal (|g p| * f1 p) ∂ν) ≠ ⊤ := by
      have h1 := hgf1.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
        mul_nonneg (abs_nonneg _) (hf1_nn p))] at h1
      exact h1.ne
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal c⁻¹ * ∫⁻ p, ENNReal.ofReal (|g p| * f1 p) ∂ν)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint_fin) ?_
    rw [← lintegral_const_mul' (ENNReal.ofReal c⁻¹) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ A
    · rw [Set.indicator_of_mem hp, one_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 1 ≤ c⁻¹ * |g p| := by rw [← div_eq_inv_mul, one_le_div hc]; exact hAc p hp
      calc f1 p = 1 * f1 p := (one_mul _).symm
        _ ≤ (c⁻¹ * |g p|) * f1 p := mul_le_mul_of_nonneg_right h1 (hf1_nn p)
        _ = c⁻¹ * (|g p| * f1 p) := by ring
    · rw [Set.indicator_of_notMem hp, zero_mul]; exact zero_le
  have hcnt2_fin : ∀ {A : Set (Vel × Vel)}, MeasurableSet A →
      ∀ {c : ℝ}, 0 < c → (∀ p ∈ A, c ≤ |g p|) →
      (∫⁻ samp, ((cntOf A samp * (cntOf A samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) ≠ ⊤ := by
    intro A hAm c hc hAc
    rw [(emp_count_identities dhm ht hNbar hAm).2]
    refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
    rw [hlin2 (F := fun p => A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (f2 p))
      ((((measurable_const.indicator hAm).comp measurable_fst).mul
        ((measurable_const.indicator hAm).comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp hf2_m))]
    have hfin2 : (∫⁻ p, ENNReal.ofReal (|g p.1| * |g p.2| * f2 p) ∂(ν.prod ν)) ≠ ⊤ := by
      have h1 := hg2f2.hasFiniteIntegral
      rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
        mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf2_nn p))] at h1
      exact h1.ne
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (c⁻¹ ^ 2) * ∫⁻ p, ENNReal.ofReal (|g p.1| * |g p.2| * f2 p) ∂(ν.prod ν))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin2) ?_
    rw [← lintegral_const_mul' (ENNReal.ofReal (c⁻¹ ^ 2)) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun p => ?_
    by_cases h1 : p.1 ∈ A <;> by_cases h2 : p.2 ∈ A
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, one_mul, one_mul,
        ← ENNReal.ofReal_mul (sq_nonneg c⁻¹)]
      refine ENNReal.ofReal_le_ofReal ?_
      have ha : 1 ≤ c⁻¹ * |g p.1| := by rw [← div_eq_inv_mul, one_le_div hc]; exact hAc p.1 h1
      have hb : 1 ≤ c⁻¹ * |g p.2| := by rw [← div_eq_inv_mul, one_le_div hc]; exact hAc p.2 h2
      have hab : 1 ≤ (c⁻¹ * |g p.1|) * (c⁻¹ * |g p.2|) := one_le_mul_of_one_le_of_one_le ha hb
      calc f2 p = 1 * f2 p := (one_mul _).symm
        _ ≤ ((c⁻¹ * |g p.1|) * (c⁻¹ * |g p.2|)) * f2 p := mul_le_mul_of_nonneg_right hab (hf2_nn p)
        _ = c⁻¹ ^ 2 * (|g p.1| * |g p.2| * f2 p) := by ring
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h1, h2]
  have hcross : ∀ {A B : Set (Vel × Vel)}, MeasurableSet A → MeasurableSet B → Disjoint A B →
      ∀ {uA uB : Ω → ℕ}, Measurable uA → Measurable uB →
      (∀ samp, uA samp ≤ cntOf A samp) → (∀ samp, uB samp ≤ cntOf B samp) →
      (∫⁻ samp, (uA samp : ℝ≥0∞) ∂D.P) = ∫⁻ samp, (cntOf A samp : ℝ≥0∞) ∂D.P →
      (∫⁻ samp, (uB samp : ℝ≥0∞) ∂D.P) = ∫⁻ samp, (cntOf B samp : ℝ≥0∞) ∂D.P →
      (∫⁻ samp, (cntOf A samp : ℝ≥0∞) ∂D.P) ≠ ⊤ →
      (∫⁻ samp, (cntOf B samp : ℝ≥0∞) ∂D.P) ≠ ⊤ →
      (∫⁻ samp, ((cntOf A samp * (cntOf A samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) ≠ ⊤ →
      (∫⁻ samp, ((cntOf B samp * (cntOf B samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) ≠ ⊤ →
      2 * (∫⁻ samp, ((uA samp * uB samp : ℕ) : ℝ≥0∞) ∂D.P) =
        ENNReal.ofReal (D.Nbar ^ 2) *
          ∫⁻ p, (A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * B.indicator (fun _ => (1 : ℝ≥0∞)) p.2 +
                 B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) p.2) *
                  ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
    intro A B hAm hBm hdisj uA uB huAm huBm huAle huBle huAeq huBeq hAfin hBfin hA2fin hB2fin
    have hcnt_union : ∀ samp, cntOf (A ∪ B) samp = cntOf A samp + cntOf B samp := by
      intro samp; dsimp only [cntOf]; rw [← Finset.card_union_of_disjoint]
      · congr 1; ext j; simp [Set.mem_union, and_or_left]
      · rw [Finset.disjoint_filter]; intro j _ hA hB; exact Set.disjoint_left.mp hdisj hA hB
    have hind_union : ∀ p, (A ∪ B).indicator (fun _ => (1 : ℝ≥0∞)) p =
        A.indicator (fun _ => (1 : ℝ≥0∞)) p + B.indicator (fun _ => (1 : ℝ≥0∞)) p := fun p =>
      congrFun (Set.indicator_union_of_disjoint hdisj (fun _ => (1 : ℝ≥0∞))) p
    have hadd1 : (∫⁻ samp, ((cntOf A samp + cntOf B samp : ℕ) : ℝ≥0∞) ∂D.P) =
        (∫⁻ samp, (cntOf A samp : ℝ≥0∞) ∂D.P) + (∫⁻ samp, (cntOf B samp : ℝ≥0∞) ∂D.P) := by
      simp_rw [← hcnt_union]
      rw [(emp_count_identities dhm ht hNbar (hAm.union hBm)).1,
        (emp_count_identities dhm ht hNbar hAm).1,
        (emp_count_identities dhm ht hNbar hBm).1, ← mul_add,
        hlin1 (F := fun p => (A ∪ B).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
          ((measurable_const.indicator (hAm.union hBm)).mul (ENNReal.measurable_ofReal.comp hf1_m)),
        hlin1 (F := fun p => A.indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
          ((measurable_const.indicator hAm).mul (ENNReal.measurable_ofReal.comp hf1_m)),
        hlin1 (F := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
          ((measurable_const.indicator hBm).mul (ENNReal.measurable_ofReal.comp hf1_m))]
      congr 1; simp_rw [hind_union, add_mul]
      exact lintegral_add_left ((measurable_const.indicator hAm).mul (ENNReal.measurable_ofReal.comp hf1_m)) _
    have huAB_eq : (∫⁻ samp, (((uA samp + uB samp : ℕ) : ℝ≥0∞)) ∂D.P) =
        ∫⁻ samp, (cntOf (A ∪ B) samp : ℝ≥0∞) ∂D.P := by
      simp_rw [hcnt_union]; exact nat_lower_envelope_add huAm huAeq huBeq hadd1
    have hAB_fin : (∫⁻ samp, (cntOf (A ∪ B) samp : ℝ≥0∞) ∂D.P) ≠ ⊤ := by
      simp_rw [hcnt_union]; rw [hadd1]; exact ENNReal.add_ne_top.mpr ⟨hAfin, hBfin⟩
    have hch_AB := nat_lower_envelope_choose2 (u := fun samp => uA samp + uB samp) (huAm.add huBm)
      (fun samp => by rw [hcnt_union]; exact Nat.add_le_add (huAle samp) (huBle samp)) huAB_eq hAB_fin
    have hch_A := nat_lower_envelope_choose2 huAm huAle huAeq hAfin
    have hch_B := nat_lower_envelope_choose2 huBm huBle huBeq hBfin
    have hpol : ∀ a b : ℕ, (a + b) * (a + b - 1) = a * (a - 1) + b * (b - 1) + 2 * (a * b) := by
      intro a b; cases a <;> cases b <;> simp <;> ring
    have hLHS :
        (∫⁻ samp, (((uA samp + uB samp) * (uA samp + uB samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) =
        (∫⁻ samp, ((uA samp * (uA samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) +
        (∫⁻ samp, ((uB samp * (uB samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) +
        2 * (∫⁻ samp, ((uA samp * uB samp : ℕ) : ℝ≥0∞) ∂D.P) := by
      simp_rw [hpol, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hmA : Measurable (fun samp => ((uA samp : ℝ≥0∞) * ((uA samp - 1 : ℕ) : ℝ≥0∞))) :=
        (measurable_nat_ennreal huAm).mul (measurable_nat_ennreal (huAm.sub measurable_const))
      have hmB : Measurable (fun samp => ((uB samp : ℝ≥0∞) * ((uB samp - 1 : ℕ) : ℝ≥0∞))) :=
        (measurable_nat_ennreal huBm).mul (measurable_nat_ennreal (huBm.sub measurable_const))
      have hmAB : Measurable (fun samp => (uA samp : ℝ≥0∞) * ((uA samp - 1 : ℕ) : ℝ≥0∞) +
          (uB samp : ℝ≥0∞) * ((uB samp - 1 : ℕ) : ℝ≥0∞)) := hmA.add hmB
      rw [lintegral_add_left hmAB, lintegral_add_left hmA,
        lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    have hRHS_eq :
        (∫⁻ samp, ((cntOf (A ∪ B) samp * (cntOf (A ∪ B) samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) =
        (∫⁻ samp, ((cntOf A samp * (cntOf A samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) +
        (∫⁻ samp, ((cntOf B samp * (cntOf B samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) +
        ENNReal.ofReal (D.Nbar ^ 2) *
          ∫⁻ p, (A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * B.indicator (fun _ => (1 : ℝ≥0∞)) p.2 +
                 B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) p.2) *
                  ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
      let iA : Vel × Vel → ℝ≥0∞ := A.indicator (fun _ => 1)
      let iB : Vel × Vel → ℝ≥0∞ := B.indicator (fun _ => 1)
      have hiAm : Measurable iA := measurable_const.indicator hAm
      have hiBm : Measurable iB := measurable_const.indicator hBm
      have hF2m : Measurable (fun p : (Vel × Vel) × (Vel × Vel) => ENNReal.ofReal (f2 p)) :=
        ENNReal.measurable_ofReal.comp hf2_m
      have hmAA : Measurable (fun p : (Vel × Vel) × (Vel × Vel) => iA p.1 * iA p.2 * ENNReal.ofReal (f2 p)) :=
        ((hiAm.comp measurable_fst).mul (hiAm.comp measurable_snd)).mul hF2m
      have hmBB : Measurable (fun p : (Vel × Vel) × (Vel × Vel) => iB p.1 * iB p.2 * ENNReal.ofReal (f2 p)) :=
        ((hiBm.comp measurable_fst).mul (hiBm.comp measurable_snd)).mul hF2m
      have hmAABB : Measurable (fun p : (Vel × Vel) × (Vel × Vel) =>
          iA p.1 * iA p.2 * ENNReal.ofReal (f2 p) + iB p.1 * iB p.2 * ENNReal.ofReal (f2 p)) :=
        hmAA.add hmBB
      rw [(emp_count_identities dhm ht hNbar (hAm.union hBm)).2,
        (emp_count_identities dhm ht hNbar hAm).2,
        (emp_count_identities dhm ht hNbar hBm).2, ← mul_add, ← mul_add,
        hlin2 (F := fun p => (A ∪ B).indicator (fun _ => (1 : ℝ≥0∞)) p.1 * (A ∪ B).indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (f2 p))
          ((((measurable_const.indicator (hAm.union hBm)).comp measurable_fst).mul
            ((measurable_const.indicator (hAm.union hBm)).comp measurable_snd)).mul hF2m),
        hlin2 (F := fun p => A.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * A.indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (f2 p)) hmAA,
        hlin2 (F := fun p => B.indicator (fun _ => (1 : ℝ≥0∞)) p.1 * B.indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (f2 p)) hmBB]
      congr 1
      trans (∫⁻ p, (iA p.1 * iA p.2 * ENNReal.ofReal (f2 p) +
          iB p.1 * iB p.2 * ENNReal.ofReal (f2 p)) +
          (iA p.1 * iB p.2 + iB p.1 * iA p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν))
      · refine lintegral_congr fun p => ?_; simp_rw [hind_union]; dsimp only [iA, iB]; ring
      · rw [lintegral_add_left hmAABB, lintegral_add_left hmAA]
    rw [hLHS, hch_A, hch_B] at hch_AB
    rw [hRHS_eq] at hch_AB
    exact (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨hA2fin, hB2fin⟩)).mp hch_AB
  -- Reusable branch builder for any nonnegative measurable h ≤ |g|!
  have hbranch : ∀ (h : Vel × Vel → ℝ), Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ |g p|) →
      ∃ (u : ℕ → ℕ → Ω → ℕ),
        (∀ m k, Measurable (u m k) ∧ (∀ samp, u m k samp ≤ cntOf (empDyadSet h m k) samp) ∧
          (∫⁻ samp, (u m k samp : ℝ≥0∞) ∂D.P) = ∫⁻ samp, (cntOf (empDyadSet h m k) samp : ℝ≥0∞) ∂D.P) ∧
        let Ym : ℕ → Ω → ℝ≥0∞ := fun m samp =>
          ENNReal.ofReal D.Nbar⁻¹ * ∑' k : ℕ, empDyadCoeff m k * (u m k samp : ℝ≥0∞)
        let Y : Ω → ℝ≥0∞ := fun samp => ⨆ m, Ym m samp
        Measurable Y ∧
        (∀ m, Measurable (Ym m)) ∧
        (∀ samp, Y samp ≤ ENNReal.ofReal D.Nbar⁻¹ *
          ∑ j ∈ Finset.range (D.Npart samp), ENNReal.ofReal (h (D.posTilde tTilde samp j, D.velTilde tTilde samp j))) ∧
        (∀ᵐ samp ∂D.P, Monotone (fun m => Ym m samp) ∧ Tendsto (fun m => Ym m samp) atTop (𝓝 (Y samp))) ∧
        (∫⁻ samp, Y samp ∂D.P) = ∫⁻ p, ENNReal.ofReal (h p) * ENNReal.ofReal (f1 p) ∂ν ∧
        (∫⁻ samp, Y samp ^ 2 ∂D.P) =
          ENNReal.ofReal D.Nbar⁻¹ * (∫⁻ p, ENNReal.ofReal (h p) ^ 2 * ENNReal.ofReal (f1 p) ∂ν) +
          ∫⁻ p, ENNReal.ofReal (h p.1) * ENNReal.ofReal (h p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
    intro h hhm hh0 hhle
    have hex : ∀ m k, ∃ u : Ω → ℕ, Measurable u ∧
        (∀ samp, u samp ≤ cntOf (empDyadSet h m k) samp) ∧
        (∫⁻ samp, (u samp : ℝ≥0∞) ∂D.P) = ∫⁻ samp, (cntOf (empDyadSet h m k) samp : ℝ≥0∞) ∂D.P := fun m k =>
      exists_nat_lower_envelope _
    choose u hum hule hueq using hex
    refine ⟨u, fun m k => ⟨hum m k, hule m k, hueq m k⟩, ?_⟩
    intro Ym Y
    have hYm_m : ∀ m, Measurable (Ym m) := fun m =>
      measurable_const.mul (measurable_ennreal_tsum fun k =>
        measurable_const.mul (measurable_nat_ennreal (hum m k)))
    have hY_m : Measurable Y := Measurable.iSup hYm_m
    have hYm_le : ∀ m samp, Ym m samp ≤ ENNReal.ofReal D.Nbar⁻¹ *
        ∑ j ∈ Finset.range (D.Npart samp), ENNReal.ofReal (h (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) := by
      intro m samp
      dsimp only [Ym]; gcongr
      calc ∑' k : ℕ, empDyadCoeff m k * (u m k samp : ℝ≥0∞)
          ≤ ∑' k : ℕ, empDyadCoeff m k * (cntOf (empDyadSet h m k) samp : ℝ≥0∞) :=
            ENNReal.tsum_le_tsum fun k => by gcongr; exact_mod_cast hule m k samp
        _ = ∑' k : ℕ, ∑ j ∈ Finset.range (D.Npart samp),
              empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1)
                (D.posTilde tTilde samp j, D.velTilde tTilde samp j) := by
            refine tsum_congr fun k => ?_
            rw [← Finset.mul_sum]; congr 1; dsimp only [cntOf]; rw [Finset.card_filter]; push_cast
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hm : (D.posTilde tTilde samp j, D.velTilde tTilde samp j) ∈ empDyadSet h m k <;> simp [hm]
        _ = ∑ j ∈ Finset.range (D.Npart samp),
              empDyadApprox h m (D.posTilde tTilde samp j, D.velTilde tTilde samp j) :=
            ennreal_tsum_finset_sum _ _
        _ ≤ _ := Finset.sum_le_sum fun j _ => empDyadApprox_le m _
    have hY_le : ∀ samp, Y samp ≤ ENNReal.ofReal D.Nbar⁻¹ *
        ∑ j ∈ Finset.range (D.Npart samp), ENNReal.ofReal (h (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) :=
      fun samp => iSup_le fun m => hYm_le m samp
    have hYm_int1 : ∀ m, (∫⁻ samp, Ym m samp ∂D.P) =
        ∫⁻ p, empDyadApprox h m p * ENNReal.ofReal (f1 p) ∂ν := by
      intro m
      dsimp only [Ym]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_tsum (f := fun k samp => empDyadCoeff m k * (u m k samp : ℝ≥0∞))
          fun k => (measurable_const.mul (measurable_nat_ennreal (hum m k))).aemeasurable]
      have hterm : ∀ k, (∫⁻ samp, empDyadCoeff m k * (u m k samp : ℝ≥0∞) ∂D.P) =
          ENNReal.ofReal D.Nbar * ∫⁻ p,
            empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p * ENNReal.ofReal (f1 p) ∂ν := by
        intro k
        rw [lintegral_const_mul' (empDyadCoeff m k) _ ENNReal.ofReal_ne_top, hueq m k,
          (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm m k)).1, mul_left_comm,
          hlin1 (F := fun p => (empDyadSet h m k).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
            ((measurable_const.indicator (empDyadSet_meas hhm m k)).mul (ENNReal.measurable_ofReal.comp hf1_m)),
          ← lintegral_const_mul' (empDyadCoeff m k) _ ENNReal.ofReal_ne_top]
        congr 1; refine lintegral_congr fun p => by ring
      simp_rw [hterm, ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNbar.le),
        inv_mul_cancel₀ hNbar.ne', ENNReal.ofReal_one, one_mul]
      rw [← lintegral_tsum (f := fun k p => empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p * ENNReal.ofReal (f1 p))
        fun k => ((measurable_const.mul (measurable_const.indicator (empDyadSet_meas hhm m k))).mul
          (ENNReal.measurable_ofReal.comp hf1_m)).aemeasurable]
      refine lintegral_congr fun p => by dsimp only [empDyadApprox]; rw [ENNReal.tsum_mul_right]
    have hYm_ae_mono : ∀ m, ∀ᵐ samp ∂D.P, Ym m samp ≤ Ym (m + 1) samp := by
      intro m
      have hk_ae : ∀ k, ∀ᵐ samp ∂D.P, u m k samp ≤ u (m + 1) (2 * k + 1) samp + u (m + 1) (2 * k + 2) samp := by
        intro k
        have hL : ((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          rw [pow_succ]; push_cast; ring
        have hR : ((2 * k + 2 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((k + 2 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          rw [pow_succ]; push_cast; ring
        have hM : ((2 * k + 1 + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((2 * k + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) := by
          push_cast; ring
        have hpart : empDyadSet h m k = empDyadSet h (m + 1) (2 * k + 1) ∪ empDyadSet h (m + 1) (2 * k + 2) := by
          ext p; simp only [empDyadSet, Set.mem_union, Set.mem_setOf_eq, hL, hR, hM]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases hm : h p < ((2 * k + 2 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1)
            · exact Or.inl ⟨h1, hm⟩
            · exact Or.inr ⟨le_of_not_gt hm, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · refine ⟨h1, h2.trans ?_⟩
              rw [← hR]; apply div_lt_div_of_pos_right _ (by positivity); push_cast; linarith
            · refine ⟨le_trans ?_ h1, h2⟩
              rw [← hL]; apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
        have hdisj : Disjoint (empDyadSet h (m + 1) (2 * k + 1)) (empDyadSet h (m + 1) (2 * k + 2)) :=
          empDyadSet_disj (m + 1) (by omega)
        have hcnt_eq : ∀ samp, cntOf (empDyadSet h m k) samp =
            cntOf (empDyadSet h (m + 1) (2 * k + 1)) samp + cntOf (empDyadSet h (m + 1) (2 * k + 2)) samp := by
          intro samp; dsimp only [cntOf]; rw [hpart, ← Finset.card_union_of_disjoint]
          · congr 1; ext j; simp [Set.mem_union, and_or_left]
          · rw [Finset.disjoint_filter]; intro j _ h1 h2; exact Set.disjoint_left.mp hdisj h1 h2
        let uSum : Ω → ℕ := fun samp => u (m + 1) (2 * k + 1) samp + u (m + 1) (2 * k + 2) samp
        have huSum_m : Measurable uSum := (hum (m + 1) (2 * k + 1)).add (hum (m + 1) (2 * k + 2))
        have huSum_le : ∀ samp, uSum samp ≤ cntOf (empDyadSet h m k) samp := fun samp => by
          rw [hcnt_eq]; exact Nat.add_le_add (hule _ _ samp) (hule _ _ samp)
        have huSum_eq : (∫⁻ samp, (uSum samp : ℝ≥0∞) ∂D.P) = ∫⁻ samp, (cntOf (empDyadSet h m k) samp : ℝ≥0∞) ∂D.P := by
          dsimp only [uSum]; simp_rw [Nat.cast_add]
          rw [lintegral_add_left (measurable_nat_ennreal (hum (m + 1) (2 * k + 1))),
            hueq _ _, hueq _ _,
            (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm (m + 1) (2 * k + 1))).1,
            (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm (m + 1) (2 * k + 2))).1,
            (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm m k)).1, ← mul_add,
            hlin1 (F := fun p => (empDyadSet h (m + 1) (2 * k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
              ((measurable_const.indicator (empDyadSet_meas hhm (m + 1) (2 * k + 1))).mul (ENNReal.measurable_ofReal.comp hf1_m)),
            hlin1 (F := fun p => (empDyadSet h (m + 1) (2 * k + 2)).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
              ((measurable_const.indicator (empDyadSet_meas hhm (m + 1) (2 * k + 2))).mul (ENNReal.measurable_ofReal.comp hf1_m)),
            hlin1 (F := fun p => (empDyadSet h m k).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
              ((measurable_const.indicator (empDyadSet_meas hhm m k)).mul (ENNReal.measurable_ofReal.comp hf1_m))]
          congr 1
          have hm1 : Measurable (fun p => (empDyadSet h (m + 1) (2 * k + 1)).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p)) :=
            (measurable_const.indicator (empDyadSet_meas hhm (m + 1) (2 * k + 1))).mul (ENNReal.measurable_ofReal.comp hf1_m)
          rw [← lintegral_add_left hm1]
          refine lintegral_congr fun p => ?_
          rw [hpart, congrFun (Set.indicator_union_of_disjoint hdisj (fun _ => (1 : ℝ≥0∞))) p, add_mul]
        have hfin_k := hcnt_fin (empDyadSet_meas hhm m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
          (by positivity) fun p hp => hp.1.trans (hhle p)
        have hmax_eq : (∫⁻ samp, ((max (u m k samp) (uSum samp) : ℕ) : ℝ≥0∞) ∂D.P) =
            ∫⁻ samp, (uSum samp : ℝ≥0∞) ∂D.P :=
          le_antisymm ((lintegral_mono fun samp => Nat.cast_le.mpr (max_le (hule m k samp) (huSum_le samp))).trans huSum_eq.symm.le)
            (lintegral_mono fun samp => Nat.cast_le.mpr (le_max_right _ _))
        have hdiff_zero : (∫⁻ samp, ((max (u m k samp) (uSum samp) - uSum samp : ℕ) : ℝ≥0∞) ∂D.P) = 0 := by
          have hsum_int : (∫⁻ samp, (uSum samp : ℝ≥0∞) ∂D.P) +
              (∫⁻ samp, ((max (u m k samp) (uSum samp) - uSum samp : ℕ) : ℝ≥0∞) ∂D.P) =
              (∫⁻ samp, (uSum samp : ℝ≥0∞) ∂D.P) + 0 := by
            rw [← lintegral_add_left (measurable_nat_ennreal huSum_m)]
            have hadd : ∀ samp, (uSum samp : ℝ≥0∞) + ((max (u m k samp) (uSum samp) - uSum samp : ℕ) : ℝ≥0∞) =
                ((max (u m k samp) (uSum samp) : ℕ) : ℝ≥0∞) := fun samp => by
              exact_mod_cast Nat.add_sub_of_le (le_max_right (u m k samp) (uSum samp))
            simp_rw [hadd]; rw [hmax_eq, add_zero]
          exact (ENNReal.add_right_inj (huSum_eq.symm ▸ hfin_k)).mp hsum_int
        have hae0 := (lintegral_eq_zero_iff
          (measurable_nat_ennreal (((hum m k).max huSum_m).sub huSum_m))).mp hdiff_zero
        filter_upwards [hae0] with samp hsamp
        have h0 : max (u m k samp) (uSum samp) - uSum samp = 0 := by
          simpa only [Pi.sub_apply, Pi.zero_apply, Nat.cast_eq_zero] using hsamp
        exact (le_max_left _ _).trans (Nat.sub_eq_zero_iff_le.mp h0)
      filter_upwards [ae_all_iff.mpr hk_ae] with samp hsamp
      dsimp only [Ym]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hsplit : ∑' k : ℕ, empDyadCoeff m k * (u m k samp : ℝ≥0∞) ≤
          ∑' k : ℕ, (empDyadCoeff (m + 1) (2 * k + 1) * (u (m + 1) (2 * k + 1) samp : ℝ≥0∞) +
                     empDyadCoeff (m + 1) (2 * k + 2) * (u (m + 1) (2 * k + 2) samp : ℝ≥0∞)) := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        have hL : ((2 * k + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (m + 1) = ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
          rw [pow_succ]; push_cast; ring
        have hc1 : empDyadCoeff m k = empDyadCoeff (m + 1) (2 * k + 1) := by dsimp only [empDyadCoeff]; rw [hL]
        have hc2 : empDyadCoeff m k ≤ empDyadCoeff (m + 1) (2 * k + 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← hL]; apply div_le_div_of_nonneg_right _ (by positivity); push_cast; linarith
        calc empDyadCoeff m k * (u m k samp : ℝ≥0∞)
            ≤ empDyadCoeff m k * ((u (m + 1) (2 * k + 1) samp : ℝ≥0∞) + (u (m + 1) (2 * k + 2) samp : ℝ≥0∞)) := by
              gcongr; exact_mod_cast hsamp k
          _ = empDyadCoeff m k * (u (m + 1) (2 * k + 1) samp : ℝ≥0∞) +
              empDyadCoeff m k * (u (m + 1) (2 * k + 2) samp : ℝ≥0∞) := mul_add _ _ _
          _ ≤ _ := add_le_add (by rw [hc1]) (mul_le_mul_of_nonneg_right hc2 zero_le)
      refine hsplit.trans ?_
      let fn : ℕ → ℝ≥0∞ := fun j => empDyadCoeff (m + 1) j * (u (m + 1) j samp : ℝ≥0∞)
      change (∑' k : ℕ, (fn (2 * k + 1) + fn (2 * k + 2))) ≤ ∑' j : ℕ, fn j
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      calc ∑ k ∈ s, (fn (2 * k + 1) + fn (2 * k + 2))
          = (∑ k ∈ s, fn (2 * k + 1)) + (∑ k ∈ s, fn (2 * k + 2)) := Finset.sum_add_distrib
        _ = (∑ j ∈ s.image (fun k => 2 * k + 1), fn j) + (∑ j ∈ s.image (fun k => 2 * k + 2), fn j) := by
            rw [Finset.sum_image (fun _ _ _ _ h => by omega), Finset.sum_image (fun _ _ _ _ h => by omega)]
        _ = ∑ j ∈ s.image (fun k => 2 * k + 1) ∪ s.image (fun k => 2 * k + 2), fn j :=
            (Finset.sum_union (Finset.disjoint_left.mpr fun j hj1 hj2 => by
              rcases Finset.mem_image.mp hj1 with ⟨a, _, rfl⟩
              rcases Finset.mem_image.mp hj2 with ⟨b, _, h⟩; omega)).symm
        _ ≤ ∑' j : ℕ, fn j := ENNReal.sum_le_tsum _
    have hY_ae_tendsto : ∀ᵐ samp ∂D.P, Monotone (fun m => Ym m samp) ∧
        Tendsto (fun m => Ym m samp) atTop (𝓝 (Y samp)) := by
      filter_upwards [ae_all_iff.mpr hYm_ae_mono] with samp hsamp
      have hmon : Monotone (fun m => Ym m samp) := monotone_nat_of_le_succ hsamp
      exact ⟨hmon, tendsto_atTop_iSup hmon⟩
    have hY_int1 : (∫⁻ samp, Y samp ∂D.P) = ∫⁻ p, ENNReal.ofReal (h p) * ENNReal.ofReal (f1 p) ∂ν := by
      rw [lintegral_iSup_ae (f := Ym) hYm_m hYm_ae_mono]
      simp_rw [hYm_int1]
      rw [← lintegral_iSup (f := fun m p => empDyadApprox h m p * ENNReal.ofReal (f1 p))
        (fun m => (empDyadApprox_meas hhm m).mul (ENNReal.measurable_ofReal.comp hf1_m))
        (fun a b hab p => mul_le_mul_of_nonneg_right (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p) hab) zero_le)]
      refine lintegral_congr fun p => ?_
      have htd1 := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (f1 p))
        (empDyadApprox_tendsto (h := h) p) (Or.inr ENNReal.ofReal_ne_top)
      have htd2 : Tendsto (fun m => empDyadApprox h m p * ENNReal.ofReal (f1 p)) atTop
          (𝓝 (⨆ m, empDyadApprox h m p * ENNReal.ofReal (f1 p))) :=
        tendsto_atTop_iSup fun a b hab =>
          mul_le_mul_of_nonneg_right (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p) hab) zero_le
      exact tendsto_nhds_unique htd2 htd1
    have hYm_sq : ∀ m, (∫⁻ samp, Ym m samp ^ 2 ∂D.P) =
        ENNReal.ofReal D.Nbar⁻¹ * (∫⁻ p, empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p) ∂ν) +
        ∫⁻ p, empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
      intro m
      have hexp : ∀ samp, Ym m samp ^ 2 =
          ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
            (((∑' k : ℕ, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞)) +
              (∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞))) +
             (∑' p : ℕ × ℕ, if p.1 < p.2 then
                empDyadCoeff m p.1 * empDyadCoeff m p.2 * (2 * ((u m p.1 samp * u m p.2 samp : ℕ) : ℝ≥0∞)) else 0)) := by
        intro samp; dsimp only [Ym]
        rw [mul_pow, ← ENNReal.ofReal_pow (inv_nonneg.mpr hNbar.le)]
        congr 1; rw [sq, ennreal_tsum_mul_tsum]
        have hsplit : ∀ p : ℕ × ℕ,
            (empDyadCoeff m p.1 * (u m p.1 samp : ℝ≥0∞)) * (empDyadCoeff m p.2 * (u m p.2 samp : ℝ≥0∞)) =
            (if p.1 = p.2 then empDyadCoeff m p.1 ^ 2 * ((u m p.1 samp : ℝ≥0∞) +
                ((u m p.1 samp * (u m p.1 samp - 1) : ℕ) : ℝ≥0∞)) else 0) +
            (if p.1 < p.2 then empDyadCoeff m p.1 * empDyadCoeff m p.2 * ((u m p.1 samp * u m p.2 samp : ℕ) : ℝ≥0∞) else 0) +
            (if p.2 < p.1 then empDyadCoeff m p.1 * empDyadCoeff m p.2 * ((u m p.1 samp * u m p.2 samp : ℕ) : ℝ≥0∞) else 0) := by
          intro ⟨k, l⟩
          rcases lt_trichotomy k l with hlt | rfl | hgt
          · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt), zero_add, add_zero, Nat.cast_mul]; ring
          · simp only [if_pos rfl, lt_irrefl, ↓reduceIte, add_zero]
            have hsq : ∀ n : ℕ, (n : ℝ≥0∞) + ((n * (n - 1) : ℕ) : ℝ≥0∞) = (n : ℝ≥0∞) * (n : ℝ≥0∞) := by
              intro n; cases n with | zero => simp | succ n => push_cast; ring
            rw [hsq]; ring
          · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add, zero_add, Nat.cast_mul]; ring
        simp_rw [hsplit]; rw [ENNReal.tsum_add, ENNReal.tsum_add]
        have hdiag : (∑' p : ℕ × ℕ, if p.1 = p.2 then
              empDyadCoeff m p.1 ^ 2 * ((u m p.1 samp : ℝ≥0∞) + ((u m p.1 samp * (u m p.1 samp - 1) : ℕ) : ℝ≥0∞)) else 0) =
            (∑' k : ℕ, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞)) +
            (∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞)) := by
          rw [ENNReal.tsum_prod']
          trans (∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp : ℝ≥0∞) + ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞)))
          · refine tsum_congr fun k => ?_
            rw [tsum_eq_single k (fun l hl => if_neg (Ne.symm hl)), if_pos rfl]
          · simp_rw [mul_add]; exact ENNReal.tsum_add
        have hswap : (∑' p : ℕ × ℕ, if p.2 < p.1 then
              empDyadCoeff m p.1 * empDyadCoeff m p.2 * ((u m p.1 samp * u m p.2 samp : ℕ) : ℝ≥0∞) else 0) =
            (∑' p : ℕ × ℕ, if p.1 < p.2 then
              empDyadCoeff m p.1 * empDyadCoeff m p.2 * ((u m p.1 samp * u m p.2 samp : ℕ) : ℝ≥0∞) else 0) := by
          rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
          refine tsum_congr fun ⟨k, l⟩ => ?_
          change (if k < l then empDyadCoeff m l * empDyadCoeff m k * ((u m l samp * u m k samp : ℕ) : ℝ≥0∞) else 0) =
                 (if k < l then empDyadCoeff m k * empDyadCoeff m l * ((u m k samp * u m l samp : ℕ) : ℝ≥0∞) else 0)
          by_cases hkl : k < l
          · simp only [if_pos hkl, Nat.mul_comm (u m l samp) (u m k samp)]; ring
          · simp only [if_neg hkl]
        rw [hdiag, hswap, add_assoc ((∑' k : ℕ, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞)) +
            (∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞)))]
        congr 1
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun p => ?_
        by_cases hkl : p.1 < p.2
        · simp only [if_pos hkl, two_mul]; ring
        · simp only [if_neg hkl, add_zero]
      simp_rw [hexp]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      let S1 : Ω → ℝ≥0∞ := fun samp => ∑' k : ℕ, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞)
      let S2 : Ω → ℝ≥0∞ := fun samp => ∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞)
      have hm1 : Measurable S1 :=
        measurable_ennreal_tsum fun k => measurable_const.mul (measurable_nat_ennreal (hum m k))
      have hm2 : Measurable S2 :=
        measurable_ennreal_tsum fun k => measurable_const.mul
          (measurable_nat_ennreal ((hum m k).mul ((hum m k).sub measurable_const)))
      have hm12 : Measurable (fun samp => S1 samp + S2 samp) := hm1.add hm2
      change ENNReal.ofReal (D.Nbar⁻¹ ^ 2) * ∫⁻ samp, (S1 samp + S2 samp) + _ ∂D.P = _
      rw [lintegral_add_left hm12, lintegral_add_left hm1, mul_add, mul_add]
      have hT1 : ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
          (∫⁻ samp, ∑' k : ℕ, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞) ∂D.P) =
          ENNReal.ofReal D.Nbar⁻¹ * ∫⁻ p, empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p) ∂ν := by
        rw [lintegral_tsum (f := fun k samp => empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞))
          fun k => (measurable_const.mul (measurable_nat_ennreal (hum m k))).aemeasurable]
        have hk : ∀ k, (∫⁻ samp, empDyadCoeff m k ^ 2 * (u m k samp : ℝ≥0∞) ∂D.P) =
            ENNReal.ofReal D.Nbar * ∫⁻ p, empDyadCoeff m k ^ 2 *
              (empDyadSet h m k).indicator (fun _ => 1) p * ENNReal.ofReal (f1 p) ∂ν := by
          intro k
          rw [lintegral_const_mul' (empDyadCoeff m k ^ 2) _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top), hueq m k,
            (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm m k)).1, mul_left_comm,
            hlin1 (F := fun p => (empDyadSet h m k).indicator (fun _ => (1 : ℝ≥0∞)) p * ENNReal.ofReal (f1 p))
              ((measurable_const.indicator (empDyadSet_meas hhm m k)).mul (ENNReal.measurable_ofReal.comp hf1_m)),
            ← lintegral_const_mul' (empDyadCoeff m k ^ 2) _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
          congr 1; refine lintegral_congr fun p => by ring
        simp_rw [hk, ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D.Nbar⁻¹)]
        have hnb : D.Nbar⁻¹ ^ 2 * D.Nbar = D.Nbar⁻¹ := by field_simp [hNbar.ne']
        rw [hnb]; congr 1
        rw [← lintegral_tsum (f := fun k p => empDyadCoeff m k ^ 2 * (empDyadSet h m k).indicator (fun _ => 1) p * ENNReal.ofReal (f1 p))
          fun k => ((measurable_const.mul (measurable_const.indicator (empDyadSet_meas hhm m k))).mul
            (ENNReal.measurable_ofReal.comp hf1_m)).aemeasurable]
        refine lintegral_congr fun p => ?_
        have hsq : empDyadApprox h m p ^ 2 = ∑' k : ℕ, empDyadCoeff m k ^ 2 * (empDyadSet h m k).indicator (fun _ => 1) p := by
          dsimp only [empDyadApprox]
          by_cases hex : ∃ k, p ∈ empDyadSet h m k
          · obtain ⟨k0, hk0⟩ := hex
            rw [tsum_eq_single k0 (fun k hne => by
                rw [Set.indicator_of_notMem (Set.disjoint_left.mp (empDyadSet_disj m hne.symm) hk0), mul_zero]),
              tsum_eq_single k0 (fun k hne => by
                rw [Set.indicator_of_notMem (Set.disjoint_left.mp (empDyadSet_disj m hne.symm) hk0), mul_zero]),
              Set.indicator_of_mem hk0, mul_one, mul_one]
          · push_neg at hex; simp [Set.indicator_of_notMem (hex _)]
        rw [hsq, ENNReal.tsum_mul_right]
      have hT2 : ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
          (∫⁻ samp, ∑' k : ℕ, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) =
          ∑' k : ℕ, ∫⁻ p, (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.1) *
            (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
        rw [lintegral_tsum (f := fun k samp => empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞))
          fun k => (measurable_const.mul (measurable_nat_ennreal ((hum m k).mul ((hum m k).sub measurable_const)))).aemeasurable]
        have hk : ∀ k, (∫⁻ samp, empDyadCoeff m k ^ 2 * ((u m k samp * (u m k samp - 1) : ℕ) : ℝ≥0∞) ∂D.P) =
            ENNReal.ofReal (D.Nbar ^ 2) * ∫⁻ p,
              (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
          intro k
          have hfin_k := hcnt_fin (empDyadSet_meas hhm m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
            (by positivity) fun p hp => hp.1.trans (hhle p)
          rw [lintegral_const_mul' (empDyadCoeff m k ^ 2) _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top),
            nat_lower_envelope_choose2 (hum m k) (hule m k) (hueq m k) hfin_k,
            (emp_count_identities dhm ht hNbar (empDyadSet_meas hhm m k)).2, mul_left_comm,
            hlin2 (F := fun p => (empDyadSet h m k).indicator (fun _ => (1 : ℝ≥0∞)) p.1 *
                (empDyadSet h m k).indicator (fun _ => (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (f2 p))
              ((((measurable_const.indicator (empDyadSet_meas hhm m k)).comp measurable_fst).mul
                ((measurable_const.indicator (empDyadSet_meas hhm m k)).comp measurable_snd)).mul
                  (ENNReal.measurable_ofReal.comp hf2_m)),
            ← lintegral_const_mul' (empDyadCoeff m k ^ 2) _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
          congr 1; refine lintegral_congr fun p => by ring
        simp_rw [hk, ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D.Nbar⁻¹)]
        have hnb : D.Nbar⁻¹ ^ 2 * D.Nbar ^ 2 = 1 := by field_simp [hNbar.ne']
        rw [hnb, ENNReal.ofReal_one, one_mul]
      have hT3 : ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
          (∫⁻ samp, ∑' q : ℕ × ℕ, if q.1 < q.2 then
            empDyadCoeff m q.1 * empDyadCoeff m q.2 * (2 * ((u m q.1 samp * u m q.2 samp : ℕ) : ℝ≥0∞)) else 0 ∂D.P) =
          ∑' q : ℕ × ℕ, if q.1 < q.2 then
            ∫⁻ p, ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
                   (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
                   (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
                   (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
                   ENNReal.ofReal (f2 p) ∂(ν.prod ν) else 0 := by
        rw [lintegral_tsum fun (q : ℕ × ℕ) => by
          by_cases hq : q.1 < q.2
          · simp only [if_pos hq]
            exact (measurable_const.mul (measurable_const.mul
              (measurable_nat_ennreal ((hum m q.1).mul (hum m q.2))))).aemeasurable
          · simp only [if_neg hq]; exact measurable_const.aemeasurable]
        have hq : ∀ q : ℕ × ℕ,
            (∫⁻ samp, if q.1 < q.2 then
              empDyadCoeff m q.1 * empDyadCoeff m q.2 * (2 * ((u m q.1 samp * u m q.2 samp : ℕ) : ℝ≥0∞)) else 0 ∂D.P) =
            ENNReal.ofReal (D.Nbar ^ 2) * if q.1 < q.2 then
              ∫⁻ p, ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
                     (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
                     (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
                     (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
                     ENNReal.ofReal (f2 p) ∂(ν.prod ν) else 0 := by
          intro ⟨k, l⟩
          by_cases hkl : k < l
          · simp only [if_pos hkl]
            have hfin_k := hcnt_fin (empDyadSet_meas hhm m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
              (by positivity) fun p hp => hp.1.trans (hhle p)
            have hfin_l := hcnt_fin (empDyadSet_meas hhm m l) (c := ((l + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
              (by positivity) fun p hp => hp.1.trans (hhle p)
            have hfin2_k := hcnt2_fin (empDyadSet_meas hhm m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
              (by positivity) fun p hp => hp.1.trans (hhle p)
            have hfin2_l := hcnt2_fin (empDyadSet_meas hhm m l) (c := ((l + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
              (by positivity) fun p hp => hp.1.trans (hhle p)
            rw [lintegral_const_mul' (empDyadCoeff m k * empDyadCoeff m l) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
              lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
              hcross (empDyadSet_meas hhm m k) (empDyadSet_meas hhm m l) (empDyadSet_disj m (ne_of_lt hkl))
                (hum m k) (hum m l) (hule m k) (hule m l) (hueq m k) (hueq m l)
                hfin_k hfin_l hfin2_k hfin2_l,
              mul_left_comm, ← lintegral_const_mul' (empDyadCoeff m k * empDyadCoeff m l) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
            congr 1; refine lintegral_congr fun p => by ring
          · simp only [if_neg hkl, lintegral_zero, mul_zero]
        simp_rw [hq, ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D.Nbar⁻¹)]
        have hnb : D.Nbar⁻¹ ^ 2 * D.Nbar ^ 2 = 1 := by field_simp [hNbar.ne']
        rw [hnb, ENNReal.ofReal_one, one_mul]
      rw [hT1, add_assoc, hT2, hT3]
      congr 1
      have hm_diag : ∀ k, Measurable (fun p : (Vel × Vel) × (Vel × Vel) =>
          (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.1) *
          (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.2) * ENNReal.ofReal (f2 p)) := fun k =>
        ((measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m k)).comp measurable_fst)).mul
         (measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m k)).comp measurable_snd))).mul
          (ENNReal.measurable_ofReal.comp hf2_m)
      have hm_off : ∀ q : ℕ × ℕ, Measurable (fun p : (Vel × Vel) × (Vel × Vel) =>
          if q.1 < q.2 then
            ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
            ENNReal.ofReal (f2 p) else 0) := fun q => by
        by_cases hq : q.1 < q.2
        · simp only [if_pos hq]
          exact ((((measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m q.1)).comp measurable_fst)).mul
            (measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m q.2)).comp measurable_snd))).add
            ((measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m q.2)).comp measurable_fst)).mul
            (measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hhm m q.1)).comp measurable_snd)))).mul
            (ENNReal.measurable_ofReal.comp hf2_m))
        · simp only [if_neg hq]; exact measurable_const
      have hite_int : ∀ q : ℕ × ℕ,
          (if q.1 < q.2 then
            ∫⁻ p, ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
                   (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
                   (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
                   (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
                   ENNReal.ofReal (f2 p) ∂(ν.prod ν) else 0) =
          ∫⁻ p, (if q.1 < q.2 then
            ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
            ENNReal.ofReal (f2 p) else 0) ∂(ν.prod ν) := fun q => by
        by_cases hq : q.1 < q.2 <;> simp [hq]
      simp_rw [hite_int]
      rw [← lintegral_tsum (f := fun k p => (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.1) *
          (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.2) * ENNReal.ofReal (f2 p))
          fun k => (hm_diag k).aemeasurable,
        ← lintegral_tsum (f := fun (q : ℕ × ℕ) (p : (Vel × Vel) × (Vel × Vel)) =>
          if q.1 < q.2 then
            ((empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
             (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
             (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2)) *
            ENNReal.ofReal (f2 p) else 0) fun q => (hm_off q).aemeasurable,
        ← lintegral_add_left (measurable_ennreal_tsum hm_diag)]
      refine lintegral_congr fun p => ?_
      have hprod_h : empDyadApprox h m p.1 * empDyadApprox h m p.2 =
          (∑' k : ℕ, (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.1) *
            (empDyadCoeff m k * (empDyadSet h m k).indicator (fun _ => 1) p.2)) +
          (∑' q : ℕ × ℕ, if q.1 < q.2 then
            (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
            (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) +
            (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
            (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2) else 0) := by
        dsimp only [empDyadApprox]
        rw [ennreal_tsum_mul_tsum]
        have hsp : ∀ q : ℕ × ℕ,
            (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
            (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) =
            (if q.1 = q.2 then (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2) else 0) +
            (if q.1 < q.2 then (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) else 0) +
            (if q.2 < q.1 then (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) else 0) := by
          intro ⟨k, l⟩
          rcases lt_trichotomy k l with hlt | rfl | hgt
          · rw [if_neg (ne_of_lt hlt), if_pos hlt, if_neg (not_lt_of_gt hlt), zero_add, add_zero]
          · simp only [lt_irrefl, ↓reduceIte, add_zero]
          · rw [if_neg (ne_of_gt hgt), if_neg (not_lt_of_gt hgt), if_pos hgt, zero_add, zero_add]
        rw [tsum_congr hsp]; rw [ENNReal.tsum_add, ENNReal.tsum_add, add_assoc]
        congr 1
        · rw [ENNReal.tsum_prod']; refine tsum_congr fun k => ?_
          rw [tsum_eq_single k (fun l hl => if_neg (Ne.symm hl)), if_pos rfl]
        · have hsw : (∑' q : ℕ × ℕ, if q.2 < q.1 then
              (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.2) else 0) =
            (∑' q : ℕ × ℕ, if q.1 < q.2 then
              (empDyadCoeff m q.2 * (empDyadSet h m q.2).indicator (fun _ => 1) p.1) *
              (empDyadCoeff m q.1 * (empDyadSet h m q.1).indicator (fun _ => 1) p.2) else 0) := by
            rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]; refine tsum_congr fun ⟨k, l⟩ => rfl
          rw [hsw, ← ENNReal.tsum_add]; refine tsum_congr fun q => by by_cases hkl : q.1 < q.2 <;> simp [hkl]
      rw [hprod_h, add_mul, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
      congr 1; refine tsum_congr fun q => by by_cases hkl : q.1 < q.2 <;> simp [hkl]
    have hY_sq : (∫⁻ samp, Y samp ^ 2 ∂D.P) =
        ENNReal.ofReal D.Nbar⁻¹ * (∫⁻ p, ENNReal.ofReal (h p) ^ 2 * ENNReal.ofReal (f1 p) ∂ν) +
        ∫⁻ p, ENNReal.ofReal (h p.1) * ENNReal.ofReal (h p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
      have h1 : (∫⁻ samp, Y samp ^ 2 ∂D.P) = ⨆ m, ∫⁻ samp, Ym m samp ^ 2 ∂D.P := by
        have hmono_sq : ∀ m, ∀ᵐ samp ∂D.P, Ym m samp ^ 2 ≤ Ym (m + 1) samp ^ 2 := fun m => by
          filter_upwards [hYm_ae_mono m] with samp hs
          exact pow_le_pow_left' hs 2
        have hsup_ae : (fun samp => Y samp ^ 2) =ᵐ[D.P] fun samp => ⨆ m, Ym m samp ^ 2 := by
          filter_upwards [hY_ae_tendsto] with samp hs
          have htd := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp hs.2
          have htd2 := tendsto_atTop_iSup fun a b hab => pow_le_pow_left' (hs.1 hab) 2
          exact tendsto_nhds_unique htd htd2
        rw [lintegral_congr_ae hsup_ae]
        exact lintegral_iSup_ae (f := fun m samp => Ym m samp ^ 2) (fun m => (hYm_m m).pow_const 2) hmono_sq
      rw [h1]
      have hmon1 : Monotone (fun m => ENNReal.ofReal D.Nbar⁻¹ * ∫⁻ p, empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p) ∂ν) :=
        fun a b hab => mul_le_mul_of_nonneg_left (lintegral_mono fun p =>
          mul_le_mul_of_nonneg_right (pow_le_pow_left' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p) hab) 2) zero_le) zero_le
      have hmon2 : Monotone (fun m => ∫⁻ p, empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p) ∂(ν.prod ν)) :=
        fun a b hab => lintegral_mono fun p =>
          mul_le_mul_of_nonneg_right (mul_le_mul'
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab)) zero_le
      simp_rw [hYm_sq]
      rw [← ENNReal.iSup_add_iSup_of_monotone hmon1 hmon2, ← ENNReal.mul_iSup]
      congr 1
      · congr 1
        rw [← lintegral_iSup (f := fun m p => empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p))
          (fun m => ((empDyadApprox_meas hhm m).pow_const 2).mul (ENNReal.measurable_ofReal.comp hf1_m))
          (fun a b hab p => mul_le_mul_of_nonneg_right
            (pow_le_pow_left' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p) hab) 2) zero_le)]
        refine lintegral_congr fun p => ?_
        have htd1 : Tendsto (fun m => empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p)) atTop
            (𝓝 (ENNReal.ofReal (h p) ^ 2 * ENNReal.ofReal (f1 p))) :=
          ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (f1 p))
            ((ENNReal.continuous_pow 2).continuousAt.tendsto.comp (empDyadApprox_tendsto (h := h) p))
            (Or.inr ENNReal.ofReal_ne_top)
        have htd2 : Tendsto (fun m => empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p)) atTop
            (𝓝 (⨆ m, empDyadApprox h m p ^ 2 * ENNReal.ofReal (f1 p))) :=
          tendsto_atTop_iSup fun a b hab =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p) hab) 2) zero_le
        exact tendsto_nhds_unique htd2 htd1
      · rw [← lintegral_iSup (f := fun m p => empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p))
          (fun m => (((empDyadApprox_meas hhm m).comp measurable_fst).mul
            ((empDyadApprox_meas hhm m).comp measurable_snd)).mul (ENNReal.measurable_ofReal.comp hf2_m))
          (fun a b hab p => mul_le_mul_of_nonneg_right (mul_le_mul'
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab)) zero_le)]
        refine lintegral_congr fun p => ?_
        have htd1 : Tendsto (fun m => empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p)) atTop
            (𝓝 (ENNReal.ofReal (h p.1) * ENNReal.ofReal (h p.2) * ENNReal.ofReal (f2 p))) :=
          ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (f2 p))
            (ENNReal.Tendsto.mul (empDyadApprox_tendsto (h := h) p.1) (Or.inr ENNReal.ofReal_ne_top)
              (empDyadApprox_tendsto (h := h) p.2) (Or.inr ENNReal.ofReal_ne_top))
            (Or.inr ENNReal.ofReal_ne_top)
        have htd2 : Tendsto (fun m => empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p)) atTop
            (𝓝 (⨆ m, empDyadApprox h m p.1 * empDyadApprox h m p.2 * ENNReal.ofReal (f2 p))) :=
          tendsto_atTop_iSup fun a b hab =>
            mul_le_mul_of_nonneg_right (mul_le_mul'
              (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
              (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab)) zero_le
        exact tendsto_nhds_unique htd2 htd1
    exact ⟨hY_m, hYm_m, hY_le, hY_ae_tendsto, hY_int1, hY_sq⟩
  -- Invoke hbranch on gp and gm!
  obtain ⟨uP, huP_spec, hYP_m, hYPm_m, hYP_le, hYP_ae_tendsto, hYP_int, hYP_sq⟩ :=
    hbranch gp hgp_m hgp_nn (fun p => by rw [← hg_abs p]; exact le_add_of_nonneg_right (hgm_nn p))
  obtain ⟨uM, huM_spec, hYM_m, hYMm_m, hYM_le, hYM_ae_tendsto, hYM_int, hYM_sq⟩ :=
    hbranch gm hgm_m hgm_nn (fun p => by rw [← hg_abs p]; exact le_add_of_nonneg_left (hgp_nn p))
  let YPm : ℕ → Ω → ℝ≥0∞ := fun m samp =>
    ENNReal.ofReal D.Nbar⁻¹ * ∑' k : ℕ, empDyadCoeff m k * (uP m k samp : ℝ≥0∞)
  let YMm : ℕ → Ω → ℝ≥0∞ := fun m samp =>
    ENNReal.ofReal D.Nbar⁻¹ * ∑' k : ℕ, empDyadCoeff m k * (uM m k samp : ℝ≥0∞)
  let YP : Ω → ℝ≥0∞ := fun samp => ⨆ m, YPm m samp
  let YM : Ω → ℝ≥0∞ := fun samp => ⨆ m, YMm m samp
  let Xp : Ω → ℝ≥0∞ := fun samp =>
    ENNReal.ofReal D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
      ENNReal.ofReal (gp (D.posTilde tTilde samp j, D.velTilde tTilde samp j))
  let Xm : Ω → ℝ≥0∞ := fun samp =>
    ENNReal.ofReal D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
      ENNReal.ofReal (gm (D.posTilde tTilde samp j, D.velTilde tTilde samp j))
  have hXp_int : (∫⁻ samp, Xp samp ∂D.P) = ∫⁻ p, ENNReal.ofReal (gp p) * ENNReal.ofReal (f1 p) ∂ν := by
    rw [dhm.emp_expect_1 tTilde (fun p => ENNReal.ofReal (gp p)) ht (ENNReal.measurable_ofReal.comp hgp_m)]
    exact hlin1 ((ENNReal.measurable_ofReal.comp hgp_m).mul (ENNReal.measurable_ofReal.comp hf1_m))
  have hXm_int : (∫⁻ samp, Xm samp ∂D.P) = ∫⁻ p, ENNReal.ofReal (gm p) * ENNReal.ofReal (f1 p) ∂ν := by
    rw [dhm.emp_expect_1 tTilde (fun p => ENNReal.ofReal (gm p)) ht (ENNReal.measurable_ofReal.comp hgm_m)]
    exact hlin1 ((ENNReal.measurable_ofReal.comp hgm_m).mul (ENNReal.measurable_ofReal.comp hf1_m))
  have hXpm_int : (∫⁻ samp, (Xp samp + Xm samp) ∂D.P) =
      (∫⁻ samp, Xp samp ∂D.P) + (∫⁻ samp, Xm samp ∂D.P) := by
    have hsum : ∀ samp, Xp samp + Xm samp =
        ENNReal.ofReal D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
          (ENNReal.ofReal (gp (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) +
           ENNReal.ofReal (gm (D.posTilde tTilde samp j, D.velTilde tTilde samp j))) := fun samp => by
      dsimp only [Xp, Xm]; rw [← mul_add, ← Finset.sum_add_distrib]
    simp_rw [hsum]
    rw [dhm.emp_expect_1 tTilde (fun p => ENNReal.ofReal (gp p) + ENNReal.ofReal (gm p)) ht
      ((ENNReal.measurable_ofReal.comp hgp_m).add (ENNReal.measurable_ofReal.comp hgm_m)),
      hlin1 (F := fun p => (ENNReal.ofReal (gp p) + ENNReal.ofReal (gm p)) * ENNReal.ofReal (f1 p))
        (((ENNReal.measurable_ofReal.comp hgp_m).add (ENNReal.measurable_ofReal.comp hgm_m)).mul
          (ENNReal.measurable_ofReal.comp hf1_m))]
    simp_rw [add_mul]
    have hmp1 : Measurable (fun p => ENNReal.ofReal (gp p) * ENNReal.ofReal (f1 p)) :=
      (ENNReal.measurable_ofReal.comp hgp_m).mul (ENNReal.measurable_ofReal.comp hf1_m)
    rw [lintegral_add_left hmp1, hXp_int, hXm_int]
  have hXp_fin : (∫⁻ samp, Xp samp ∂D.P) ≠ ⊤ := by
    rw [hXp_int]
    have h1 := hgf1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (abs_nonneg _) (hf1_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_mul (hgp_nn p)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by rw [← hg_abs p]; exact le_add_of_nonneg_right (hgm_nn p)) (hf1_nn p))
  have hXm_fin : (∫⁻ samp, Xm samp ∂D.P) ≠ ⊤ := by
    rw [hXm_int]
    have h1 := hgf1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (abs_nonneg _) (hf1_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_mul (hgm_nn p)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by rw [← hg_abs p]; exact le_add_of_nonneg_left (hgp_nn p)) (hf1_nn p))
  -- Cross term 2 * ∫⁻ (YP * YM)
  have hYPMm_cross : ∀ m, 2 * (∫⁻ samp, YPm m samp * YMm m samp ∂D.P) =
      ∫⁻ p, (empDyadApprox gp m p.1 * empDyadApprox gm m p.2 +
             empDyadApprox gm m p.1 * empDyadApprox gp m p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
    intro m
    have hexp : ∀ samp, 2 * (YPm m samp * YMm m samp) =
        ENNReal.ofReal (D.Nbar⁻¹ ^ 2) *
          ∑' q : ℕ × ℕ, empDyadCoeff m q.1 * empDyadCoeff m q.2 *
            (2 * ((uP m q.1 samp * uM m q.2 samp : ℕ) : ℝ≥0∞)) := by
      intro samp; dsimp only [YPm, YMm]
      rw [mul_mul_mul_comm, ← sq, ← ENNReal.ofReal_pow (inv_nonneg.mpr hNbar.le),
        ennreal_tsum_mul_tsum, mul_left_comm, ← ENNReal.tsum_mul_left]
      congr 1; refine tsum_congr fun ⟨k, l⟩ => by rw [Nat.cast_mul]; ring
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    simp_rw [hexp]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_tsum (f := fun (q : ℕ × ℕ) samp => empDyadCoeff m q.1 * empDyadCoeff m q.2 *
        (2 * ((uP m q.1 samp * uM m q.2 samp : ℕ) : ℝ≥0∞)))
        fun q => (measurable_const.mul (measurable_const.mul
          (measurable_nat_ennreal ((huP_spec m q.1).1.mul (huM_spec m q.2).1)))).aemeasurable]
    have hq : ∀ q : ℕ × ℕ,
        (∫⁻ samp, empDyadCoeff m q.1 * empDyadCoeff m q.2 *
          (2 * ((uP m q.1 samp * uM m q.2 samp : ℕ) : ℝ≥0∞)) ∂D.P) =
        ENNReal.ofReal (D.Nbar ^ 2) *
          ∫⁻ p, ((empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.1) *
                 (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.2) +
                 (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.1) *
                 (empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.2)) *
                 ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
      intro ⟨k, l⟩
      have hdisj : Disjoint (empDyadSet gp m k) (empDyadSet gm m l) := by
        rw [Set.disjoint_left]; intro p hk hl
        have hp1 : 0 < gp p := lt_of_lt_of_le (by positivity) hk.1
        have hp2 : 0 < gm p := lt_of_lt_of_le (by positivity) hl.1
        dsimp only [gp, gm] at hp1 hp2
        rcases le_total 0 (g p) with h | h
        · rw [max_eq_right (neg_nonpos.mpr h)] at hp2; exact lt_irrefl 0 hp2
        · rw [max_eq_right h] at hp1; exact lt_irrefl 0 hp1
      have hfin_k := hcnt_fin (empDyadSet_meas hgp_m m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        (by positivity) fun p hp => hp.1.trans (by rw [← hg_abs p]; exact le_add_of_nonneg_right (hgm_nn p))
      have hfin_l := hcnt_fin (empDyadSet_meas hgm_m m l) (c := ((l + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        (by positivity) fun p hp => hp.1.trans (by rw [← hg_abs p]; exact le_add_of_nonneg_left (hgp_nn p))
      have hfin2_k := hcnt2_fin (empDyadSet_meas hgp_m m k) (c := ((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        (by positivity) fun p hp => hp.1.trans (by rw [← hg_abs p]; exact le_add_of_nonneg_right (hgm_nn p))
      have hfin2_l := hcnt2_fin (empDyadSet_meas hgm_m m l) (c := ((l + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)
        (by positivity) fun p hp => hp.1.trans (by rw [← hg_abs p]; exact le_add_of_nonneg_left (hgp_nn p))
      rw [lintegral_const_mul' (empDyadCoeff m k * empDyadCoeff m l) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
        lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top,
        hcross (empDyadSet_meas hgp_m m k) (empDyadSet_meas hgm_m m l) hdisj
          (huP_spec m k).1 (huM_spec m l).1 (huP_spec m k).2.1 (huM_spec m l).2.1
          (huP_spec m k).2.2 (huM_spec m l).2.2 hfin_k hfin_l hfin2_k hfin2_l,
        mul_left_comm, ← lintegral_const_mul' (empDyadCoeff m k * empDyadCoeff m l) _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
      congr 1; refine lintegral_congr fun p => by ring
    simp_rw [hq, ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg D.Nbar⁻¹)]
    have hnb : D.Nbar⁻¹ ^ 2 * D.Nbar ^ 2 = 1 := by field_simp [hNbar.ne']
    rw [hnb, ENNReal.ofReal_one, one_mul]
    have hq_assoc : ∀ q : ℕ × ℕ,
        ∫⁻ p, (empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.1 * empDyadCoeff m q.2 *
                (empDyadSet gm m q.2).indicator (fun _ => 1) p.2 +
               empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.1 * empDyadCoeff m q.1 *
                (empDyadSet gp m q.1).indicator (fun _ => 1) p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) =
        ∫⁻ p, ((empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.1) *
               (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.2) +
               (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.1) *
               (empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.2)) *
               ENNReal.ofReal (f2 p) ∂(ν.prod ν) := fun q =>
      lintegral_congr fun p => by ring
    simp_rw [hq_assoc]
    rw [← lintegral_tsum (f := fun (q : ℕ × ℕ) (p : (Vel × Vel) × (Vel × Vel)) =>
      ((empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.1) *
       (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.2) +
       (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.1) *
       (empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.2)) * ENNReal.ofReal (f2 p))
      fun (q : ℕ × ℕ) =>
        ((((measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hgp_m m q.1)).comp measurable_fst)).mul
          (measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hgm_m m q.2)).comp measurable_snd))).add
          ((measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hgm_m m q.2)).comp measurable_fst)).mul
          (measurable_const.mul ((measurable_const.indicator (empDyadSet_meas hgp_m m q.1)).comp measurable_snd)))).mul
          (ENNReal.measurable_ofReal.comp hf2_m)).aemeasurable]
    refine lintegral_congr fun p => ?_
    dsimp only [empDyadApprox]
    rw [ennreal_tsum_mul_tsum, ennreal_tsum_mul_tsum]
    have hsw : (∑' q : ℕ × ℕ,
        (empDyadCoeff m q.1 * (empDyadSet gm m q.1).indicator (fun _ => 1) p.1) *
        (empDyadCoeff m q.2 * (empDyadSet gp m q.2).indicator (fun _ => 1) p.2)) =
      (∑' q : ℕ × ℕ,
        (empDyadCoeff m q.2 * (empDyadSet gm m q.2).indicator (fun _ => 1) p.1) *
        (empDyadCoeff m q.1 * (empDyadSet gp m q.1).indicator (fun _ => 1) p.2)) :=
      ((Equiv.prodComm ℕ ℕ).tsum_eq _).symm
    rw [hsw, ← ENNReal.tsum_add, ENNReal.tsum_mul_right]
  have hYPM_cross : 2 * (∫⁻ samp, YP samp * YM samp ∂D.P) =
      ∫⁻ p, (ENNReal.ofReal (gp p.1) * ENNReal.ofReal (gm p.2) +
             ENNReal.ofReal (gm p.1) * ENNReal.ofReal (gp p.2)) * ENNReal.ofReal (f2 p) ∂(ν.prod ν) := by
    have h1 : (∫⁻ samp, YP samp * YM samp ∂D.P) = ⨆ m, ∫⁻ samp, YPm m samp * YMm m samp ∂D.P := by
      have hmono_cr : ∀ m, ∀ᵐ samp ∂D.P, YPm m samp * YMm m samp ≤ YPm (m + 1) samp * YMm (m + 1) samp := fun m => by
        filter_upwards [hYP_ae_tendsto, hYM_ae_tendsto] with samp hsp hsm
        exact mul_le_mul' (hsp.1 (Nat.le_succ m)) (hsm.1 (Nat.le_succ m))
      have hsup_ae : (fun samp => YP samp * YM samp) =ᵐ[D.P] fun samp => ⨆ m, YPm m samp * YMm m samp := by
        filter_upwards [hYP_ae_tendsto, hYM_ae_tendsto] with samp hsp hsm
        have hYP_nt : YP samp ≠ ⊤ := ne_top_of_le_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top))
          (hYP_le samp)
        have hYM_nt : YM samp ≠ ⊤ := ne_top_of_le_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top))
          (hYM_le samp)
        have htd := ENNReal.Tendsto.mul hsp.2 (Or.inr hYM_nt) hsm.2 (Or.inr hYP_nt)
        have htd2 := tendsto_atTop_iSup fun a b hab => mul_le_mul' (hsp.1 hab) (hsm.1 hab)
        exact tendsto_nhds_unique htd htd2
      rw [lintegral_congr_ae hsup_ae]
      exact lintegral_iSup_ae (f := fun m samp => YPm m samp * YMm m samp)
        (fun m => (hYPm_m m).mul (hYMm_m m)) hmono_cr
    rw [h1, ENNReal.mul_iSup]
    simp_rw [hYPMm_cross]
    rw [← lintegral_iSup (f := fun m p => (empDyadApprox gp m p.1 * empDyadApprox gm m p.2 +
          empDyadApprox gm m p.1 * empDyadApprox gp m p.2) * ENNReal.ofReal (f2 p))
      (fun m =>
        ((((empDyadApprox_meas hgp_m m).comp measurable_fst).mul ((empDyadApprox_meas hgm_m m).comp measurable_snd)).add
         (((empDyadApprox_meas hgm_m m).comp measurable_fst).mul ((empDyadApprox_meas hgp_m m).comp measurable_snd))).mul
        (ENNReal.measurable_ofReal.comp hf2_m))
      (fun a b hab p =>
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab))
          (mul_le_mul' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab))) zero_le)]
    refine lintegral_congr fun p => ?_
    have htd1 : Tendsto (fun m => (empDyadApprox gp m p.1 * empDyadApprox gm m p.2 +
          empDyadApprox gm m p.1 * empDyadApprox gp m p.2) * ENNReal.ofReal (f2 p)) atTop
        (𝓝 ((ENNReal.ofReal (gp p.1) * ENNReal.ofReal (gm p.2) +
          ENNReal.ofReal (gm p.1) * ENNReal.ofReal (gp p.2)) * ENNReal.ofReal (f2 p))) :=
      ENNReal.Tendsto.mul_const (b := ENNReal.ofReal (f2 p))
        ((ENNReal.Tendsto.mul (empDyadApprox_tendsto (h := gp) p.1) (Or.inr ENNReal.ofReal_ne_top)
          (empDyadApprox_tendsto (h := gm) p.2) (Or.inr ENNReal.ofReal_ne_top)).add
         (ENNReal.Tendsto.mul (empDyadApprox_tendsto (h := gm) p.1) (Or.inr ENNReal.ofReal_ne_top)
          (empDyadApprox_tendsto (h := gp) p.2) (Or.inr ENNReal.ofReal_ne_top)))
        (Or.inr ENNReal.ofReal_ne_top)
    have htd2 : Tendsto (fun m => (empDyadApprox gp m p.1 * empDyadApprox gm m p.2 +
          empDyadApprox gm m p.1 * empDyadApprox gp m p.2) * ENNReal.ofReal (f2 p)) atTop
        (𝓝 (⨆ m, (empDyadApprox gp m p.1 * empDyadApprox gm m p.2 +
          empDyadApprox gm m p.1 * empDyadApprox gp m p.2) * ENNReal.ofReal (f2 p))) :=
      tendsto_atTop_iSup fun a b hab =>
        mul_le_mul_of_nonneg_right (add_le_add
          (mul_le_mul' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab))
          (mul_le_mul' (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.1) hab)
            (monotone_nat_of_le_succ (fun k => empDyadApprox_mono k p.2) hab))) zero_le
    exact tendsto_nhds_unique htd2 htd1
  -- Convert YP, YM to real random variables and finish!
  have hXp_ne_top : ∀ samp, Xp samp ≠ ⊤ := fun samp =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hXm_ne_top : ∀ samp, Xm samp ≠ ⊤ := fun samp =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)
  have hYP_ne_top : ∀ samp, YP samp ≠ ⊤ := fun samp => ne_top_of_le_ne_top (hXp_ne_top samp) (hYP_le samp)
  have hYM_ne_top : ∀ samp, YM samp ≠ ⊤ := fun samp => ne_top_of_le_ne_top (hXm_ne_top samp) (hYM_le samp)
  let YpR : Ω → ℝ := fun samp => (YP samp).toReal
  let YmR : Ω → ℝ := fun samp => (YM samp).toReal
  let Y : Ω → ℝ := fun samp => YpR samp - YmR samp
  have hX_eq : ∀ samp, X samp = (Xp samp).toReal - (Xm samp).toReal := by
    intro samp; dsimp only [X, Xp, Xm]
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hNbar.le),
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top),
      ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    simp_rw [ENNReal.toReal_ofReal (hgp_nn _), ENNReal.toReal_ofReal (hgm_nn _)]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ => (hg_sub _).symm
  have hgp2_fin : (∫⁻ p, ENNReal.ofReal (gp p) ^ 2 * ENNReal.ofReal (f1 p) ∂ν) ≠ ⊤ := by
    have h1 := hg2f1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (sq_nonneg _) (hf1_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_pow (hgp_nn p), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by rw [← hg_sq p]; exact le_add_of_nonneg_right (sq_nonneg _)) (hf1_nn p))
  have hgm2_fin : (∫⁻ p, ENNReal.ofReal (gm p) ^ 2 * ENNReal.ofReal (f1 p) ∂ν) ≠ ⊤ := by
    have h1 := hg2f1.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (sq_nonneg _) (hf1_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_pow (hgm_nn p), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (by rw [← hg_sq p]; exact le_add_of_nonneg_left (sq_nonneg _)) (hf1_nn p))
  have hgp_f2_fin : (∫⁻ p, ENNReal.ofReal (gp p.1) * ENNReal.ofReal (gp p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν)) ≠ ⊤ := by
    have h1 := hg2f2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf2_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_mul (hgp_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgp_nn _) (hgp_nn _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _))
        (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _)) (hgp_nn _) (abs_nonneg _)) (hf2_nn p))
  have hgm_f2_fin : (∫⁻ p, ENNReal.ofReal (gm p.1) * ENNReal.ofReal (gm p.2) * ENNReal.ofReal (f2 p) ∂(ν.prod ν)) ≠ ⊤ := by
    have h1 := hg2f2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf2_nn p))] at h1
    refine ne_top_of_le_ne_top h1.ne (lintegral_mono fun p => ?_)
    rw [← ENNReal.ofReal_mul (hgm_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgm_nn _) (hgm_nn _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _))
        (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _)) (hgm_nn _) (abs_nonneg _)) (hf2_nn p))
  have hcr_f2_fin : (∫⁻ p, (ENNReal.ofReal (gp p.1) * ENNReal.ofReal (gm p.2) +
      ENNReal.ofReal (gm p.1) * ENNReal.ofReal (gp p.2)) * ENNReal.ofReal (f2 p) ∂(ν.prod ν)) ≠ ⊤ := by
    have h1 := hg2f2.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p =>
      mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf2_nn p))] at h1
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞) * ∫⁻ p, ENNReal.ofReal (|g p.1| * |g p.2| * f2 p) ∂(ν.prod ν))
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top h1.ne) ?_
    rw [← lintegral_const_mul' (2 : ℝ≥0∞) _ ENNReal.ofNat_ne_top]
    refine lintegral_mono fun p => ?_
    rw [two_mul, add_mul]
    have hle1 : ENNReal.ofReal (gp p.1) * ENNReal.ofReal (gm p.2) * ENNReal.ofReal (f2 p) ≤
        ENNReal.ofReal (|g p.1| * |g p.2| * f2 p) := by
      rw [← ENNReal.ofReal_mul (hgp_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgp_nn _) (hgm_nn _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _))
          (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _)) (hgm_nn _) (abs_nonneg _)) (hf2_nn p))
    have hle2 : ENNReal.ofReal (gm p.1) * ENNReal.ofReal (gp p.2) * ENNReal.ofReal (f2 p) ≤
        ENNReal.ofReal (|g p.1| * |g p.2| * f2 p) := by
      rw [← ENNReal.ofReal_mul (hgm_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgm_nn _) (hgp_nn _))]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _))
          (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _)) (hgp_nn _) (abs_nonneg _)) (hf2_nn p))
    exact add_le_add hle1 hle2
  have hYP_sq_fin : (∫⁻ samp, YP samp ^ 2 ∂D.P) ≠ ⊤ := by
    rw [hYP_sq]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgp2_fin, hgp_f2_fin⟩
  have hYM_sq_fin : (∫⁻ samp, YM samp ^ 2 ∂D.P) ≠ ⊤ := by
    rw [hYM_sq]; exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgm2_fin, hgm_f2_fin⟩
  have hYPM_fin : (∫⁻ samp, YP samp * YM samp ∂D.P) ≠ ⊤ := by
    intro htop
    have h2 : 2 * (∫⁻ samp, YP samp * YM samp ∂D.P) = ⊤ := by rw [htop]; exact ENNReal.mul_top (by norm_num)
    rw [hYPM_cross] at h2; exact hcr_f2_fin h2
  have hYpR_int : Integrable YpR D.P :=
    integrable_toReal_of_lintegral_ne_top hYP_m.aemeasurable (hYP_int.symm ▸ hXp_int ▸ hXp_fin)
  have hYmR_int : Integrable YmR D.P :=
    integrable_toReal_of_lintegral_ne_top hYM_m.aemeasurable (hYM_int.symm ▸ hXm_int ▸ hXm_fin)
  have hYpR_sq_int : Integrable (fun samp => YpR samp ^ 2) D.P := by
    have heq : (fun samp => YpR samp ^ 2) = fun samp => (YP samp ^ 2).toReal := funext fun samp => by
      dsimp only [YpR]; rw [ENNReal.toReal_pow]
    rw [heq]; exact integrable_toReal_of_lintegral_ne_top (hYP_m.pow_const 2).aemeasurable hYP_sq_fin
  have hYmR_sq_int : Integrable (fun samp => YmR samp ^ 2) D.P := by
    have heq : (fun samp => YmR samp ^ 2) = fun samp => (YM samp ^ 2).toReal := funext fun samp => by
      dsimp only [YmR]; rw [ENNReal.toReal_pow]
    rw [heq]; exact integrable_toReal_of_lintegral_ne_top (hYM_m.pow_const 2).aemeasurable hYM_sq_fin
  have hYpm_int : Integrable (fun samp => YpR samp * YmR samp) D.P := by
    have heq : (fun samp => YpR samp * YmR samp) = fun samp => (YP samp * YM samp).toReal := funext fun samp => by
      dsimp only [YpR, YmR]; rw [ENNReal.toReal_mul]
    rw [heq]; exact integrable_toReal_of_lintegral_ne_top (hYP_m.mul hYM_m).aemeasurable hYPM_fin
  have hY_sq_int : Integrable (fun samp => (Y samp - μ0) ^ 2) D.P := by
    have hexp : (fun samp => (Y samp - μ0) ^ 2) = fun samp =>
        ((((YpR samp ^ 2 + YmR samp ^ 2) - 2 * (YpR samp * YmR samp)) -
          2 * μ0 * YpR samp) + 2 * μ0 * YmR samp) + μ0 ^ 2 := by ext samp; dsimp only [Y]; ring
    rw [hexp]
    exact ((((hYpR_sq_int.add hYmR_sq_int).sub (hYpm_int.const_mul 2)).sub
      (hYpR_int.const_mul (2 * μ0))).add (hYmR_int.const_mul (2 * μ0))).add (integrable_const _)
  have hY_var_eq : (∫ samp, (Y samp - μ0) ^ 2 ∂D.P) =
      D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel, g (x, v) ^ 2 * f1 (x, v)) +
      (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
        g (x1, v1) * g (x2, v2) * (f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2)) -
      2 * μ0 * (∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v)) := by
    have hsplit_int : (∫ samp, (Y samp - μ0) ^ 2 ∂D.P) =
        (∫ samp, YpR samp ^ 2 ∂D.P) + (∫ samp, YmR samp ^ 2 ∂D.P) -
        2 * (∫ samp, YpR samp * YmR samp ∂D.P) -
        2 * μ0 * (∫ samp, YpR samp ∂D.P) +
        2 * μ0 * (∫ samp, YmR samp ∂D.P) + μ0 ^ 2 := by
      have hexp : (fun samp => (Y samp - μ0) ^ 2) = fun samp =>
          ((((YpR samp ^ 2 + YmR samp ^ 2) - 2 * (YpR samp * YmR samp)) -
            2 * μ0 * YpR samp) + 2 * μ0 * YmR samp) + μ0 ^ 2 := by ext samp; dsimp only [Y]; ring
      rw [hexp]
      have h1 : Integrable (fun samp => YpR samp ^ 2 + YmR samp ^ 2) D.P := hYpR_sq_int.add hYmR_sq_int
      have h2 : Integrable (fun samp => (YpR samp ^ 2 + YmR samp ^ 2) - 2 * (YpR samp * YmR samp)) D.P :=
        h1.sub (hYpm_int.const_mul 2)
      have h3 : Integrable (fun samp => ((YpR samp ^ 2 + YmR samp ^ 2) - 2 * (YpR samp * YmR samp)) - 2 * μ0 * YpR samp) D.P :=
        h2.sub (hYpR_int.const_mul (2 * μ0))
      have h4 : Integrable (fun samp => (((YpR samp ^ 2 + YmR samp ^ 2) - 2 * (YpR samp * YmR samp)) - 2 * μ0 * YpR samp) + 2 * μ0 * YmR samp) D.P :=
        h3.add (hYmR_int.const_mul (2 * μ0))
      rw [integral_add h4 (integrable_const _), integral_add h3 (hYmR_int.const_mul (2 * μ0)),
        integral_sub h2 (hYpR_int.const_mul (2 * μ0)), integral_sub h1 (hYpm_int.const_mul 2),
        integral_add hYpR_sq_int hYmR_sq_int,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [hsplit_int]
    have hI_Yp : (∫ samp, YpR samp ∂D.P) = ∫ p, gp p * f1 p ∂ν := by
      rw [integral_toReal hYP_m.aemeasurable (Filter.Eventually.of_forall fun samp => (hYP_ne_top samp).lt_top), hYP_int,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => mul_nonneg (hgp_nn p) (hf1_nn p))
          (hgp_m.mul hf1_m).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun p => (ENNReal.ofReal_mul (hgp_nn p)).symm
    have hI_Ym : (∫ samp, YmR samp ∂D.P) = ∫ p, gm p * f1 p ∂ν := by
      rw [integral_toReal hYM_m.aemeasurable (Filter.Eventually.of_forall fun samp => (hYM_ne_top samp).lt_top), hYM_int,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p => mul_nonneg (hgm_nn p) (hf1_nn p))
          (hgm_m.mul hf1_m).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun p => (ENNReal.ofReal_mul (hgm_nn p)).symm
    have hI_Yp2 : (∫ samp, YpR samp ^ 2 ∂D.P) =
        D.Nbar⁻¹ * (∫ p, gp p ^ 2 * f1 p ∂ν) + ∫ p, gp p.1 * gp p.2 * f2 p ∂(ν.prod ν) := by
      have heq : (fun samp => YpR samp ^ 2) = fun samp => (YP samp ^ 2).toReal := funext fun samp => by
        dsimp only [YpR]; rw [ENNReal.toReal_pow]
      rw [heq, integral_toReal (hYP_m.pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun samp => (ENNReal.pow_ne_top (hYP_ne_top samp)).lt_top),
        hYP_sq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgp2_fin) hgp_f2_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hNbar.le)]
      congr 1
      · congr 1
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
          mul_nonneg (sq_nonneg _) (hf1_nn p)) ((hgp_m.pow_const 2).mul hf1_m).aestronglyMeasurable]
        congr 1; refine lintegral_congr fun p => by
          rw [← ENNReal.ofReal_pow (hgp_nn p), ← ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
          mul_nonneg (mul_nonneg (hgp_nn _) (hgp_nn _)) (hf2_nn p))
          (((hgp_m.comp measurable_fst).mul (hgp_m.comp measurable_snd)).mul hf2_m).aestronglyMeasurable]
        congr 1; refine lintegral_congr fun p => by
          rw [← ENNReal.ofReal_mul (hgp_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgp_nn _) (hgp_nn _))]
    have hI_Ym2 : (∫ samp, YmR samp ^ 2 ∂D.P) =
        D.Nbar⁻¹ * (∫ p, gm p ^ 2 * f1 p ∂ν) + ∫ p, gm p.1 * gm p.2 * f2 p ∂(ν.prod ν) := by
      have heq : (fun samp => YmR samp ^ 2) = fun samp => (YM samp ^ 2).toReal := funext fun samp => by
        dsimp only [YmR]; rw [ENNReal.toReal_pow]
      rw [heq, integral_toReal (hYM_m.pow_const 2).aemeasurable
        (Filter.Eventually.of_forall fun samp => (ENNReal.pow_ne_top (hYM_ne_top samp)).lt_top),
        hYM_sq, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hgm2_fin) hgm_f2_fin,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hNbar.le)]
      congr 1
      · congr 1
        rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
          mul_nonneg (sq_nonneg _) (hf1_nn p)) ((hgm_m.pow_const 2).mul hf1_m).aestronglyMeasurable]
        congr 1; refine lintegral_congr fun p => by
          rw [← ENNReal.ofReal_pow (hgm_nn p), ← ENNReal.ofReal_mul (sq_nonneg _)]
      · rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
          mul_nonneg (mul_nonneg (hgm_nn _) (hgm_nn _)) (hf2_nn p))
          (((hgm_m.comp measurable_fst).mul (hgm_m.comp measurable_snd)).mul hf2_m).aestronglyMeasurable]
        congr 1; refine lintegral_congr fun p => by
          rw [← ENNReal.ofReal_mul (hgm_nn _), ← ENNReal.ofReal_mul (mul_nonneg (hgm_nn _) (hgm_nn _))]
    have hI_Ypm : 2 * (∫ samp, YpR samp * YmR samp ∂D.P) =
        ∫ p, (gp p.1 * gm p.2 + gm p.1 * gp p.2) * f2 p ∂(ν.prod ν) := by
      have heq : (fun samp => YpR samp * YmR samp) = fun samp => (YP samp * YM samp).toReal := funext fun samp => by
        dsimp only [YpR, YmR]; rw [ENNReal.toReal_mul]
      have hYPm_mul : Measurable (fun samp => YP samp * YM samp) := hYP_m.mul hYM_m
      rw [heq, integral_toReal hYPm_mul.aemeasurable
        (Filter.Eventually.of_forall fun samp => (ENNReal.mul_ne_top (hYP_ne_top samp) (hYM_ne_top samp)).lt_top)]
      have h2eq : 2 * (∫⁻ samp, YP samp * YM samp ∂D.P).toReal =
          (2 * ∫⁻ samp, YP samp * YM samp ∂D.P).toReal := by rw [ENNReal.toReal_mul]; norm_num
      rw [h2eq, hYPM_cross,
        integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun p =>
          mul_nonneg (add_nonneg (mul_nonneg (hgp_nn _) (hgm_nn _)) (mul_nonneg (hgm_nn _) (hgp_nn _))) (hf2_nn p))
          ((((hgp_m.comp measurable_fst).mul (hgm_m.comp measurable_snd)).add
            ((hgm_m.comp measurable_fst).mul (hgp_m.comp measurable_snd))).mul hf2_m).aestronglyMeasurable]
      congr 1; refine lintegral_congr fun p => by
        rw [← ENNReal.ofReal_mul (hgp_nn _), ← ENNReal.ofReal_mul (hgm_nn _),
          ← ENNReal.ofReal_add (mul_nonneg (hgp_nn _) (hgm_nn _)) (mul_nonneg (hgm_nn _) (hgp_nn _)),
          ← ENNReal.ofReal_mul (add_nonneg (mul_nonneg (hgp_nn _) (hgm_nn _)) (mul_nonneg (hgm_nn _) (hgp_nn _)))]
    have hgp2_i : Integrable (fun p => gp p ^ 2 * f1 p) ν :=
      hg2f1.mono' ((hgp_m.pow_const 2).mul hf1_m).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf1_nn p))]
        exact mul_le_mul_of_nonneg_right (by rw [← hg_sq p]; exact le_add_of_nonneg_right (sq_nonneg _)) (hf1_nn p))
    have hgm2_i : Integrable (fun p => gm p ^ 2 * f1 p) ν :=
      hg2f1.mono' ((hgm_m.pow_const 2).mul hf1_m).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf1_nn p))]
        exact mul_le_mul_of_nonneg_right (by rw [← hg_sq p]; exact le_add_of_nonneg_left (sq_nonneg _)) (hf1_nn p))
    have hgp_i : Integrable (fun p => gp p * f1 p) ν :=
      hgf1.mono' (hgp_m.mul hf1_m).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (hgp_nn _) (hf1_nn p))]
        exact mul_le_mul_of_nonneg_right (by rw [← hg_abs p]; exact le_add_of_nonneg_right (hgm_nn _)) (hf1_nn p))
    have hgm_i : Integrable (fun p => gm p * f1 p) ν :=
      hgf1.mono' (hgm_m.mul hf1_m).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (mul_nonneg (hgm_nn _) (hf1_nn p))]
        exact mul_le_mul_of_nonneg_right (by rw [← hg_abs p]; exact le_add_of_nonneg_left (hgp_nn _)) (hf1_nn p))
    have hgp_f2_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) => gp p.1 * gp p.2 * f2 p) (ν.prod ν) :=
      hg2f2.mono' (((hgp_m.comp measurable_fst).mul (hgp_m.comp measurable_snd)).mul hf2_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hgp_nn _) (hgp_nn _)) (hf2_nn p))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _))
              (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _)) (hgp_nn _) (abs_nonneg _)) (hf2_nn p))
    have hgm_f2_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) => gm p.1 * gm p.2 * f2 p) (ν.prod ν) :=
      hg2f2.mono' (((hgm_m.comp measurable_fst).mul (hgm_m.comp measurable_snd)).mul hf2_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hgm_nn _) (hgm_nn _)) (hf2_nn p))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _))
              (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _)) (hgm_nn _) (abs_nonneg _)) (hf2_nn p))
    have hcr_f2_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
        (gp p.1 * gm p.2 + gm p.1 * gp p.2) * f2 p) (ν.prod ν) :=
      (hg2f2.const_mul 2).mono'
        ((((hgp_m.comp measurable_fst).mul (hgm_m.comp measurable_snd)).add
          ((hgm_m.comp measurable_fst).mul (hgp_m.comp measurable_snd))).mul hf2_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg (mul_nonneg (hgp_nn _) (hgm_nn _))
            (mul_nonneg (hgm_nn _) (hgp_nn _))) (hf2_nn p))]
          have h1 : gp p.1 * gm p.2 ≤ |g p.1| * |g p.2| :=
            mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _))
              (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _)) (hgm_nn _) (abs_nonneg _)
          have h2 : gm p.1 * gp p.2 ≤ |g p.1| * |g p.2| :=
            mul_le_mul (by rw [← hg_abs]; exact le_add_of_nonneg_left (hgp_nn _))
              (by rw [← hg_abs]; exact le_add_of_nonneg_right (hgm_nn _)) (hgp_nn _) (abs_nonneg _)
          nlinarith [hf2_nn p])
    have hgf2_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) => g p.1 * g p.2 * f2 p) (ν.prod ν) := by
      have heq : (fun p : (Vel × Vel) × (Vel × Vel) => g p.1 * g p.2 * f2 p) = fun p =>
          gp p.1 * gp p.2 * f2 p + gm p.1 * gm p.2 * f2 p - (gp p.1 * gm p.2 + gm p.1 * gp p.2) * f2 p := by
        ext p; rw [← hg_sub p.1, ← hg_sub p.2]; ring
      rw [heq]; exact (hgp_f2_i.add hgm_f2_i).sub hcr_f2_i
    have hgn2_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
        g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) (ν.prod ν) := by
      have heq : (fun p : (Vel × Vel) × (Vel × Vel) =>
          g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) =
          fun p => (g p.1 * n tTilde p.1.1 p.1.2) * (g p.2 * n tTilde p.2.1 p.2.2) := by ext p; ring
      rw [heq]; exact hgn.mul_prod hgn
    have hμ0_eq : μ0 = ∫ p, g p * n tTilde p.1 p.2 ∂ν := (integral_prod _ hgn).symm
    have hμ0_sq : μ0 ^ 2 = ∫ p, g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) ∂(ν.prod ν) := by
      rw [hμ0_eq, sq, ← integral_prod_mul]; congr 1; ext p; ring
    have hdiag_eq : (∫ p, gp p ^ 2 * f1 p ∂ν) + (∫ p, gm p ^ 2 * f1 p ∂ν) =
        ∫ x in unitCube3, ∫ v : Vel, g (x, v) ^ 2 * f1 (x, v) := by
      rw [← integral_add hgp2_i hgm2_i, ← integral_prod _ hg2f1]
      congr 1; ext p; rw [← hg_sq p]; ring
    have hlin_eq : (∫ p, gp p * f1 p ∂ν) - (∫ p, gm p * f1 p ∂ν) - μ0 =
        ∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v) := by
      have hsub1 : Integrable (fun p => gp p * f1 p - gm p * f1 p) ν := hgp_i.sub hgm_i
      rw [← integral_sub hgp_i hgm_i, hμ0_eq, ← integral_sub hsub1 hgn]
      have hdiff_i : Integrable (fun p : Vel × Vel => g p * (f1 p - n tTilde p.1 p.2)) ν := by
        have heq : (fun p : Vel × Vel => g p * (f1 p - n tTilde p.1 p.2)) =
            fun p => (gp p * f1 p - gm p * f1 p) - g p * n tTilde p.1 p.2 := by
          ext p; rw [← hg_sub p]; ring
        rw [heq]; exact hsub1.sub hgn
      rw [← integral_prod _ hdiff_i]
      congr 1; ext p; rw [← hg_sub p]; ring
    have hoff_eq : (∫ p, gp p.1 * gp p.2 * f2 p ∂(ν.prod ν)) +
        (∫ p, gm p.1 * gm p.2 * f2 p ∂(ν.prod ν)) -
        (∫ p, (gp p.1 * gm p.2 + gm p.1 * gp p.2) * f2 p ∂(ν.prod ν)) - μ0 ^ 2 =
        ∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
          g (x1, v1) * g (x2, v2) * (f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2) := by
      have hadd1 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          gp p.1 * gp p.2 * f2 p + gm p.1 * gm p.2 * f2 p) (ν.prod ν) := hgp_f2_i.add hgm_f2_i
      have hsub1 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          (gp p.1 * gp p.2 * f2 p + gm p.1 * gm p.2 * f2 p) -
            (gp p.1 * gm p.2 + gm p.1 * gp p.2) * f2 p) (ν.prod ν) := hadd1.sub hcr_f2_i
      rw [← integral_add hgp_f2_i hgm_f2_i, ← integral_sub hadd1 hcr_f2_i,
        hμ0_sq, ← integral_sub hsub1 hgn2_i]
      have hsub_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) (ν.prod ν) := by
        have heq : (fun p : (Vel × Vel) × (Vel × Vel) =>
            g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) =
            fun p => g p.1 * g p.2 * f2 p - g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) := by
          ext p; ring
        rw [heq]; exact hgf2_i.sub hgn2_i
      have hiter :
          (∫ p, g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) ∂(ν.prod ν)) =
          ∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
            g (x1, v1) * g (x2, v2) * (f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2) := by
        rw [integral_prod _ hsub_i, integral_prod _ hsub_i.integral_prod_left]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hsub_i.prod_right_ae] with x1 hx1
        refine integral_congr_ae ?_
        filter_upwards [hx1] with v1 hv1
        exact integral_prod _ hv1
      rw [← hiter]
      congr 1; ext p; rw [← hg_sub p.1, ← hg_sub p.2]; ring
    rw [hI_Yp, hI_Ym, hI_Yp2, hI_Ym2, hI_Ypm]
    linear_combination D.Nbar⁻¹ * hdiag_eq + hoff_eq - 2 * μ0 * hlin_eq
  have hXp_m : Measurable Xp := by
    have hsum_eq : Xp = fun samp => ENNReal.ofReal D.Nbar⁻¹ * ∑' j : ℕ,
        if j < D.Npart samp then ENNReal.ofReal (gp (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) else 0 := by
      ext samp; dsimp only [Xp]; congr 1
      rw [tsum_eq_sum (s := Finset.range (D.Npart samp))]
      · refine Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
      · intro j hj; rw [if_neg (by simpa [Finset.mem_range] using hj)]
    rw [hsum_eq]
    refine measurable_const.mul (measurable_ennreal_tsum fun j => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const dhm.Npart_measurable)
      (ENNReal.measurable_ofReal.comp (hgp_m.comp
        ((dhm.posTilde_measurable tTilde ht j).prodMk (dhm.velTilde_measurable tTilde ht j))))
      measurable_const
  have hXm_m : Measurable Xm := by
    have hsum_eq : Xm = fun samp => ENNReal.ofReal D.Nbar⁻¹ * ∑' j : ℕ,
        if j < D.Npart samp then ENNReal.ofReal (gm (D.posTilde tTilde samp j, D.velTilde tTilde samp j)) else 0 := by
      ext samp; dsimp only [Xm]; congr 1
      rw [tsum_eq_sum (s := Finset.range (D.Npart samp))]
      · refine Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
      · intro j hj; rw [if_neg (by simpa [Finset.mem_range] using hj)]
    rw [hsum_eq]
    refine measurable_const.mul (measurable_ennreal_tsum fun j => ?_)
    exact Measurable.ite (measurableSet_lt measurable_const dhm.Npart_measurable)
      (ENNReal.measurable_ofReal.comp (hgm_m.comp
        ((dhm.posTilde_measurable tTilde ht j).prodMk (dhm.velTilde_measurable tTilde ht j))))
      measurable_const
  have hX_m : Measurable X := by
    have heq : X = fun samp => (Xp samp).toReal - (Xm samp).toReal := funext hX_eq
    rw [heq]
    exact hXp_m.ennreal_toReal.sub hXm_m.ennreal_toReal
  have hYP_ae_Xp : YP =ᵐ[D.P] Xp := by
    have hdiff0 : (∫⁻ samp, (Xp samp - YP samp) ∂D.P) = 0 := by
      rw [lintegral_sub hYP_m (hYP_int.symm ▸ hXp_int ▸ hXp_fin) (Filter.Eventually.of_forall hYP_le),
        hXp_int, hYP_int, tsub_self]
    have hae := (lintegral_eq_zero_iff (hXp_m.sub hYP_m)).mp hdiff0
    filter_upwards [hae] with samp hs
    exact le_antisymm (hYP_le samp) (tsub_eq_zero_iff_le.mp hs)
  have hYM_ae_Xm : YM =ᵐ[D.P] Xm := by
    have hdiff0 : (∫⁻ samp, (Xm samp - YM samp) ∂D.P) = 0 := by
      rw [lintegral_sub hYM_m (hYM_int.symm ▸ hXm_int ▸ hXm_fin) (Filter.Eventually.of_forall hYM_le),
        hXm_int, hYM_int, tsub_self]
    have hae := (lintegral_eq_zero_iff (hXm_m.sub hYM_m)).mp hdiff0
    filter_upwards [hae] with samp hs
    exact le_antisymm (hYM_le samp) (tsub_eq_zero_iff_le.mp hs)
  have hY_ae_X : Y =ᵐ[D.P] X := by
    filter_upwards [hYP_ae_Xp, hYM_ae_Xm] with samp hp hm
    rw [hX_eq samp]; dsimp only [Y, YpR, YmR]; rw [hp, hm]
  have hX_sq_int : Integrable (fun samp => (X samp - μ0) ^ 2) D.P :=
    hY_sq_int.congr (hY_ae_X.mono fun samp hs => by dsimp only; rw [hs])
  refine ⟨hX_m, hX_sq_int, ?_⟩
  rw [← hY_var_eq]
  exact integral_congr_ae (hY_ae_X.symm.mono fun samp hs => by dsimp only; rw [hs])

/-- **Proposition 5.3(i) (Genuine $L^2$ integrability and empirical variance bound for untruncated fluid fields, eq. 5.10).**
Proves trajectory-level measurability, genuine square-integrability (`Integrable` under `D.P`, with
no `integral_undef` fallback), and the uniform $L^2$ variance bound against the Boltzmann density `n`. -/
theorem prop_emp_fields_L2 {Cmom MbarMax : ℝ} (hCmom : 0 < Cmom) (hMbarMax : 0 < MbarMax) :
    ∃ C > 0, ∀ {Ω : Type*} [MeasurableSpace Ω]
      {D : HardSphereData Ω} {n0 : Vel → Vel → ℝ} {n : ℝ → Vel → Vel → ℝ} {tFin : ℝ}
      (dhm : DHM2025Input D n0 tFin),
      0 < D.L → 0 < D.Mbar → D.Mbar ≤ MbarMax → 0 < D.α → 0 < D.εHS → D.εHS < 1 / 2 →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 2) * |D.corrFn 1 tTilde (fun _ => p) - n tTilde p.1 p.2|)
          ((volume.restrict unitCube3).prod volume) ∧
        Integrable (fun p : Vel × Vel =>
          (1 + ‖p.2‖ ^ 4) * D.corrFn 1 tTilde (fun _ => p))
          ((volume.restrict unitCube3).prod volume) ∧
        Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) *
            |D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2) -
              n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2|)
          (((volume.restrict unitCube3).prod volume).prod ((volume.restrict unitCube3).prod volume)) ∧
        (∫ x in unitCube3, ∫ v : Vel,
          (1 + ‖v‖ ^ 2) * |D.corrFn 1 tTilde (fun _ => (x, v)) - n tTilde x v|) ≤
          Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ ∧
        D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel,
          (1 + ‖v‖ ^ 4) * D.corrFn 1 tTilde (fun _ => (x, v))) ≤
          Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ ∧
        (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
          (1 + ‖v1‖ ^ 2) * (1 + ‖v2‖ ^ 2) *
            |D.corrFn 2 tTilde (fun k => if k = 0 then (x1, v1) else (x2, v2)) -
              n tTilde x1 v1 * n tTilde x2 v2|) ≤
          Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) →
      (∀ tTilde ∈ Set.Icc 0 tFin,
        Measurable (Function.uncurry (n tTilde)) ∧
        Integrable (fun p : Vel × Vel => (1 + ‖p.2‖ ^ 2) * |n tTilde p.1 p.2|)
          ((volume.restrict unitCube3).prod volume) ∧
        (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 2) * |n tTilde x v|) ≤ Cmom) →
      ∀ {t : ℝ} {ψ : Vel → ℝ} {Mψ : ℝ},
        t / D.L ∈ Set.Icc 0 tFin → 0 ≤ Mψ → Measurable ψ → (∀ x, |ψ x| ≤ Mψ) →
        let μρ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (D.L • x) * n (t / D.L) x v
        let μm := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (D.L • x) * v 0 * n (t / D.L) x v
        let μE := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, ψ (D.L • x) * ((1 / 2 : ℝ) * ‖v‖ ^ 2) * n (t / D.L) x v
        Measurable (fun samp => (D.empFields t ψ samp).ρ) ∧
        Measurable (fun samp => (D.empFields t ψ samp).m) ∧
        Measurable (fun samp => (D.empFields t ψ samp).E) ∧
        Integrable (fun samp => ((D.empFields t ψ samp).ρ - μρ) ^ 2) D.P ∧
        Integrable (fun samp => ((D.empFields t ψ samp).m - μm) ^ 2) D.P ∧
        Integrable (fun samp => ((D.empFields t ψ samp).E - μE) ^ 2) D.P ∧
        (∫ samp, ((D.empFields t ψ samp).ρ - μρ) ^ 2 ∂D.P) +
        (∫ samp, ((D.empFields t ψ samp).m - μm) ^ 2 ∂D.P) +
        (∫ samp, ((D.empFields t ψ samp).E - μE) ^ 2 ∂D.P) ≤
          C * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
  refine ⟨3 * MbarMax ^ 2 * (2 * Cmom + 4 * Cmom ^ 2), by positivity, ?_⟩
  intro Ω _ D n0 n tFin dhm hL hMbar hMbar_le hα hε hε1 hmom hn t ψ Mψ ht hMψ hψm hψb
  let tTilde := t / D.L
  have hNbar : 0 < D.Nbar := mul_pos hα (pow_pos (inv_pos.mpr hε) 2)
  obtain ⟨hi1, hi4, hi2, hb1, hb4, hb2⟩ := hmom tTilde ht
  obtain ⟨hnm, hin, hbn⟩ := hn tTilde ht
  let ν : Measure (Vel × Vel) := (volume.restrict unitCube3).prod volume
  let f1 : Vel × Vel → ℝ := fun p => D.corrFn 1 tTilde (fun _ => p)
  let f2 : (Vel × Vel) × (Vel × Vel) → ℝ := fun p =>
    D.corrFn 2 tTilde (fun k => if k = 0 then p.1 else p.2)
  have hf1_nn : ∀ p, 0 ≤ f1 p := fun p => dhm.corrFn_nonneg 1 tTilde ht _
  have hf2_nn : ∀ p, 0 ≤ f2 p := fun p => dhm.corrFn_nonneg 2 tTilde ht _
  have hf1_m : Measurable f1 :=
    (dhm.corrFn_measurable 1 tTilde ht).comp (measurable_pi_iff.mpr fun _ => measurable_id)
  have hf2_m : Measurable f2 :=
    (dhm.corrFn_measurable 2 tTilde ht).comp (measurable_pi_iff.mpr fun k => by
      by_cases hk : k = 0
      · simp only [hk, ↓reduceIte]; exact measurable_fst
      · simp only [hk, ↓reduceIte]; exact measurable_snd)
  -- Helper: |log εHS| ≥ 1/2 since 0 < εHS < 1/2
  have hlog_ge : (1 / 2 : ℝ) ≤ |Real.log D.εHS| := by
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      have hexp_neg : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
        have h1 := Real.add_one_lt_exp (by norm_num : -(1 / 2 : ℝ) ≠ 0)
        linarith
      have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
        rw [Real.exp_neg] at hexp_neg
        have hpos := Real.exp_pos (1 / 2 : ℝ)
        have hmul := mul_lt_mul_of_pos_right hexp_neg hpos
        rw [inv_mul_cancel₀ hpos.ne'] at hmul
        linarith
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp
    have hlt : Real.log D.εHS < -Real.log 2 := by
      rw [← Real.log_inv]
      exact Real.log_lt_log hε (by simpa [one_div] using hε1)
    have hneg : Real.log D.εHS < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  have hlog_sq : |Real.log D.εHS| ≤ 2 * |Real.log D.εHS| ^ 2 := by
    nlinarith [abs_nonneg (Real.log D.εHS)]
  -- Unified component bound for any measurable g(x, v) = ψ (D.L • x) * w v with |g| ≤ Mψ(1+|v|^2), g^2 ≤ Mψ^2(1+|v|^4)
  have hcomp : ∀ (g : Vel × Vel → ℝ), Measurable g →
      (∀ p, |g p| ≤ Mψ * (1 + ‖p.2‖ ^ 2)) →
      (∀ p, g p ^ 2 ≤ Mψ ^ 2 * (1 + ‖p.2‖ ^ 4)) →
      let X : Ω → ℝ := fun samp =>
        (D.Mbar / D.Nbar) * ∑ j ∈ Finset.range (D.Npart samp),
          g (D.posTilde tTilde samp j, D.velTilde tTilde samp j)
      let μg : ℝ := D.Mbar * ∫ x in unitCube3, ∫ v : Vel, g (x, v) * n tTilde x v
      Measurable X ∧
      Integrable (fun samp => (X samp - μg) ^ 2) D.P ∧
      (∫ samp, (X samp - μg) ^ 2 ∂D.P) ≤
        MbarMax ^ 2 * (2 * Cmom + 4 * Cmom ^ 2) * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
    intro g hgm hgb1 hgb2 X μg
    let X0 : Ω → ℝ := fun samp =>
      D.Nbar⁻¹ * ∑ j ∈ Finset.range (D.Npart samp),
        g (D.posTilde tTilde samp j, D.velTilde tTilde samp j)
    let μ0 : ℝ := ∫ x in unitCube3, ∫ v : Vel, g (x, v) * n tTilde x v
    have hX_scale : X = fun samp => D.Mbar * X0 samp := by
      ext samp; dsimp only [X, X0]; ring
    have hscale : (fun samp => (X samp - μg) ^ 2) =
        fun samp => D.Mbar ^ 2 * (X0 samp - μ0) ^ 2 := by
      ext samp; dsimp only [X, μg, X0, μ0]; ring
    -- Verify the 4 integrability hypotheses for emp_single_field_L2
    have hn_meas : AEStronglyMeasurable (fun p : Vel × Vel => n tTilde p.1 p.2) ν :=
      hnm.aestronglyMeasurable
    have hgn : Integrable (fun p : Vel × Vel => g p * n tTilde p.1 p.2) ν :=
      (hin.const_mul Mψ).mono' (hgm.aestronglyMeasurable.mul hn_meas)
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_eq_abs, abs_mul]
          calc |g p| * |n tTilde p.1 p.2| ≤ (Mψ * (1 + ‖p.2‖ ^ 2)) * |n tTilde p.1 p.2| :=
                mul_le_mul_of_nonneg_right (hgb1 p) (abs_nonneg _)
            _ = Mψ * ((1 + ‖p.2‖ ^ 2) * |n tTilde p.1 p.2|) := by ring)
    have hgf1 : Integrable (fun p : Vel × Vel => |g p| * f1 p) ν := by
      have h1f1 : Integrable (fun p : Vel × Vel => (1 + ‖p.2‖ ^ 2) * f1 p) ν := by
        refine (hi1.add hin).mono' (((measurable_const.add (measurable_snd.norm.pow_const 2)).mul hf1_m).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hf1_nn p))]
            have htri : f1 p ≤ |f1 p - n tTilde p.1 p.2| + |n tTilde p.1 p.2| := by
              have := abs_add_le (f1 p - n tTilde p.1 p.2) (n tTilde p.1 p.2)
              rw [sub_add_cancel, abs_of_nonneg (hf1_nn p)] at this; exact this
            simp only [Pi.add_apply]
            nlinarith [sq_nonneg ‖p.2‖])
      exact (h1f1.const_mul Mψ).mono' ((continuous_abs.measurable.comp hgm).mul hf1_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hf1_nn p))]
          calc |g p| * f1 p ≤ (Mψ * (1 + ‖p.2‖ ^ 2)) * f1 p :=
                mul_le_mul_of_nonneg_right (hgb1 p) (hf1_nn p)
            _ = Mψ * ((1 + ‖p.2‖ ^ 2) * f1 p) := by ring)
    have hg2f1 : Integrable (fun p : Vel × Vel => g p ^ 2 * f1 p) ν :=
      (hi4.const_mul (Mψ ^ 2)).mono' ((hgm.pow_const 2).mul hf1_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf1_nn p))]
          calc g p ^ 2 * f1 p ≤ (Mψ ^ 2 * (1 + ‖p.2‖ ^ 4)) * f1 p :=
                mul_le_mul_of_nonneg_right (hgb2 p) (hf1_nn p)
            _ = Mψ ^ 2 * ((1 + ‖p.2‖ ^ 4) * f1 p) := by ring)
    have hg2f2 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
        |g p.1| * |g p.2| * f2 p) (ν.prod ν) := by
      have h1f2 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) * f2 p) (ν.prod ν) := by
        have hnn_prod : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
            ((1 + ‖p.1.2‖ ^ 2) * |n tTilde p.1.1 p.1.2|) *
            ((1 + ‖p.2.2‖ ^ 2) * |n tTilde p.2.1 p.2.2|)) (ν.prod ν) := hin.mul_prod hin
        refine (hi2.add hnn_prod).mono'
          ((((measurable_const.add ((measurable_snd.comp measurable_fst).norm.pow_const 2)).mul
            (measurable_const.add ((measurable_snd.comp measurable_snd).norm.pow_const 2))).mul
              hf2_m).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (hf2_nn p))]
            have htri : f2 p ≤ |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| +
                |n tTilde p.1.1 p.1.2| * |n tTilde p.2.1 p.2.2| := by
              have := abs_add_le (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)
                (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)
              rw [sub_add_cancel, abs_of_nonneg (hf2_nn p), abs_mul] at this; exact this
            simp only [Pi.add_apply]
            have hw : 0 ≤ (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) := by positivity
            calc (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) * f2 p
                ≤ (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) *
                    (|f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| +
                     |n tTilde p.1.1 p.1.2| * |n tTilde p.2.1 p.2.2|) :=
                  mul_le_mul_of_nonneg_left htri hw
              _ = _ := by ring)
      exact (h1f2.const_mul (Mψ ^ 2)).mono'
        ((((continuous_abs.measurable.comp hgm).comp measurable_fst).mul ((continuous_abs.measurable.comp hgm).comp measurable_snd)).mul hf2_m).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hf2_nn p))]
          have hmul : |g p.1| * |g p.2| ≤ Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2)) := by
            have := mul_le_mul (hgb1 p.1) (hgb1 p.2) (abs_nonneg _) (by positivity)
            linarith [this]
          calc |g p.1| * |g p.2| * f2 p
              ≤ (Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2))) * f2 p :=
                mul_le_mul_of_nonneg_right hmul (hf2_nn p)
            _ = Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) * f2 p) := by ring)
    obtain ⟨hX0_m, hX0_int, hsingle⟩ := emp_single_field_L2 dhm ht hNbar hgm hgn hgf1 hg2f1 hg2f2
    -- Bound the 3 terms on the RHS of hsingle!
    have hB1 : D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel, g (x, v) ^ 2 * f1 (x, v)) ≤
        Mψ ^ 2 * Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
      have hle : (∫ x in unitCube3, ∫ v : Vel, g (x, v) ^ 2 * f1 (x, v)) ≤
          Mψ ^ 2 * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 4) * f1 (x, v)) := by
        rw [← integral_prod _ hg2f1, ← integral_prod _ hi4, ← integral_const_mul]
        refine integral_mono hg2f1 (hi4.const_mul (Mψ ^ 2)) fun p => ?_
        calc g p ^ 2 * f1 p ≤ (Mψ ^ 2 * (1 + ‖p.2‖ ^ 4)) * f1 p :=
              mul_le_mul_of_nonneg_right (hgb2 p) (hf1_nn p)
          _ = Mψ ^ 2 * ((1 + ‖p.2‖ ^ 4) * f1 p) := by ring
      calc D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel, g (x, v) ^ 2 * f1 (x, v))
          ≤ D.Nbar⁻¹ * (Mψ ^ 2 * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 4) * f1 (x, v))) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hNbar.le)
        _ = Mψ ^ 2 * (D.Nbar⁻¹ * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 4) * f1 (x, v))) := by ring
        _ ≤ Mψ ^ 2 * (Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) :=
            mul_le_mul_of_nonneg_left hb4 (sq_nonneg _)
        _ = _ := by ring
    have hB2 : (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
        g (x1, v1) * g (x2, v2) * (f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2)) ≤
        Mψ ^ 2 * Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
      have hsub_i : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
          g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) (ν.prod ν) := by
        have h1 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) => g p.1 * g p.2 * f2 p) (ν.prod ν) :=
          hg2f2.mono' (((hgm.comp measurable_fst).mul (hgm.comp measurable_snd)).mul hf2_m).aestronglyMeasurable
            (Filter.Eventually.of_forall fun p => by
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hf2_nn p)])
        have h2 : Integrable (fun p : (Vel × Vel) × (Vel × Vel) =>
            g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) (ν.prod ν) := by
          have heq : (fun p : (Vel × Vel) × (Vel × Vel) =>
              g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) =
              fun p => (g p.1 * n tTilde p.1.1 p.1.2) * (g p.2 * n tTilde p.2.1 p.2.2) := by ext p; ring
          rw [heq]; exact hgn.mul_prod hgn
        have heq : (fun p : (Vel × Vel) × (Vel × Vel) =>
            g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)) =
            fun p => g p.1 * g p.2 * f2 p - g p.1 * g p.2 * (n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) := by
          ext p; ring
        rw [heq]; exact h1.sub h2
      have hiter_sub :
          (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
            g (x1, v1) * g (x2, v2) * (f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2)) =
          ∫ p, g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) ∂(ν.prod ν) := by
        symm
        rw [integral_prod _ hsub_i, integral_prod _ hsub_i.integral_prod_left]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hsub_i.prod_right_ae] with x1 hx1
        refine integral_congr_ae ?_
        filter_upwards [hx1] with v1 hv1
        exact integral_prod _ hv1
      have hiter_hi2 :
          (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
            (1 + ‖v1‖ ^ 2) * (1 + ‖v2‖ ^ 2) * |f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2|) =
          ∫ p, (1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) * |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| ∂(ν.prod ν) := by
        symm
        rw [integral_prod _ hi2, integral_prod _ hi2.integral_prod_left]
        refine integral_congr_ae ?_
        filter_upwards [Measure.ae_ae_of_ae_prod hi2.prod_right_ae] with x1 hx1
        refine integral_congr_ae ?_
        filter_upwards [hx1] with v1 hv1
        exact integral_prod _ hv1
      rw [hiter_sub]
      calc (∫ p, g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) ∂(ν.prod ν))
          ≤ ∫ p, Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2) *
              |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2|) ∂(ν.prod ν) := by
            refine integral_mono hsub_i (hi2.const_mul (Mψ ^ 2)) fun p => ?_
            have hle1 : g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2) ≤
                |g p.1| * |g p.2| * |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| := by
              calc g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)
                  ≤ |g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)| := le_abs_self _
                _ = |g p.1| * |g p.2| * |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| := by
                    rw [abs_mul, abs_mul]
            have hmul : |g p.1| * |g p.2| ≤ Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2)) := by
              have := mul_le_mul (hgb1 p.1) (hgb1 p.2) (abs_nonneg _) (by positivity)
              linarith
            calc g p.1 * g p.2 * (f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2)
                ≤ |g p.1| * |g p.2| * |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| := hle1
              _ ≤ (Mψ ^ 2 * ((1 + ‖p.1.2‖ ^ 2) * (1 + ‖p.2.2‖ ^ 2))) *
                    |f2 p - n tTilde p.1.1 p.1.2 * n tTilde p.2.1 p.2.2| :=
                  mul_le_mul_of_nonneg_right hmul (abs_nonneg _)
              _ = _ := by ring
        _ = Mψ ^ 2 * (∫ x1 in unitCube3, ∫ v1 : Vel, ∫ x2 in unitCube3, ∫ v2 : Vel,
              (1 + ‖v1‖ ^ 2) * (1 + ‖v2‖ ^ 2) * |f2 ((x1, v1), (x2, v2)) - n tTilde x1 v1 * n tTilde x2 v2|) := by
            rw [integral_const_mul, ← hiter_hi2]
        _ ≤ Mψ ^ 2 * (Cmom * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) :=
            mul_le_mul_of_nonneg_left hb2 (sq_nonneg _)
        _ = _ := by ring
    have hB3 : |2 * μ0 * (∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v))| ≤
        4 * Mψ ^ 2 * Cmom ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
      have hμ0_le : |μ0| ≤ Mψ * Cmom := by
        dsimp only [μ0]
        rw [← integral_prod _ hgn]
        calc |∫ p, g p * n tTilde p.1 p.2 ∂ν|
            ≤ ∫ p, |g p * n tTilde p.1 p.2| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ p, Mψ * ((1 + ‖p.2‖ ^ 2) * |n tTilde p.1 p.2|) ∂ν := by
              refine integral_mono hgn.abs (hin.const_mul Mψ) fun p => ?_
              rw [abs_mul]
              calc |g p| * |n tTilde p.1 p.2| ≤ (Mψ * (1 + ‖p.2‖ ^ 2)) * |n tTilde p.1 p.2| :=
                    mul_le_mul_of_nonneg_right (hgb1 p) (abs_nonneg _)
                _ = Mψ * ((1 + ‖p.2‖ ^ 2) * |n tTilde p.1 p.2|) := by ring
          _ = Mψ * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 2) * |n tTilde x v|) := by
              rw [integral_const_mul, integral_prod _ hin]
          _ ≤ Mψ * Cmom := mul_le_mul_of_nonneg_left hbn hMψ
      have hdiff_i : Integrable (fun p : Vel × Vel => g p * (f1 p - n tTilde p.1 p.2)) ν := by
        have h1 : Integrable (fun p : Vel × Vel => g p * f1 p) ν :=
          hgf1.mono' (hgm.mul hf1_m).aestronglyMeasurable (Filter.Eventually.of_forall fun p => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf1_nn p)])
        have heq : (fun p : Vel × Vel => g p * (f1 p - n tTilde p.1 p.2)) =
            fun p => g p * f1 p - g p * n tTilde p.1 p.2 := by ext p; ring
        rw [heq]; exact h1.sub hgn
      have hd_le : |∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v)| ≤
          Mψ * Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ := by
        rw [← integral_prod _ hdiff_i]
        calc |∫ p, g p * (f1 p - n tTilde p.1 p.2) ∂ν|
            ≤ ∫ p, |g p * (f1 p - n tTilde p.1 p.2)| ∂ν := abs_integral_le_integral_abs
          _ ≤ ∫ p, Mψ * ((1 + ‖p.2‖ ^ 2) * |f1 p - n tTilde p.1 p.2|) ∂ν := by
              refine integral_mono hdiff_i.abs (hi1.const_mul Mψ) fun p => ?_
              rw [abs_mul]
              calc |g p| * |f1 p - n tTilde p.1 p.2| ≤ (Mψ * (1 + ‖p.2‖ ^ 2)) * |f1 p - n tTilde p.1 p.2| :=
                    mul_le_mul_of_nonneg_right (hgb1 p) (abs_nonneg _)
                _ = Mψ * ((1 + ‖p.2‖ ^ 2) * |f1 p - n tTilde p.1 p.2|) := by ring
          _ = Mψ * (∫ x in unitCube3, ∫ v : Vel, (1 + ‖v‖ ^ 2) * |f1 (x, v) - n tTilde x v|) := by
              rw [integral_const_mul, integral_prod _ hi1]
          _ ≤ Mψ * (Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ) := mul_le_mul_of_nonneg_left hb1 hMψ
          _ = _ := by ring
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hprod := mul_le_mul hμ0_le hd_le (abs_nonneg _) (by positivity)
      have hεpow : 0 ≤ D.εHS ^ dhm.θ := Real.rpow_nonneg hε.le _
      calc 2 * |μ0| * |∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v)|
          ≤ 2 * (Mψ * Cmom * (Mψ * Cmom * |Real.log D.εHS| * D.εHS ^ dhm.θ)) := by linarith
        _ = 2 * Mψ ^ 2 * Cmom ^ 2 * |Real.log D.εHS| * D.εHS ^ dhm.θ := by ring
        _ ≤ 2 * Mψ ^ 2 * Cmom ^ 2 * (2 * |Real.log D.εHS| ^ 2) * D.εHS ^ dhm.θ := by
            have h1 : 0 ≤ 2 * Mψ ^ 2 * Cmom ^ 2 := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_sq h1) hεpow
        _ = _ := by ring
    have hRHS_le : (∫ samp, (X0 samp - μ0) ^ 2 ∂D.P) ≤
        (2 * Cmom + 4 * Cmom ^ 2) * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ := by
      have h3 : -(2 * μ0 * (∫ x in unitCube3, ∫ v : Vel, g (x, v) * (f1 (x, v) - n tTilde x v))) ≤
          4 * Mψ ^ 2 * Cmom ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ :=
        (neg_le_abs _).trans hB3
      linarith
    have hM2 : D.Mbar ^ 2 ≤ MbarMax ^ 2 := pow_le_pow_left₀ hMbar.le hMbar_le 2
    refine ⟨by rw [hX_scale]; exact measurable_const.mul hX0_m,
      by rw [hscale]; exact hX0_int.const_mul (D.Mbar ^ 2), ?_⟩
    rw [hscale, integral_const_mul]
    calc D.Mbar ^ 2 * (∫ samp, (X0 samp - μ0) ^ 2 ∂D.P)
        ≤ MbarMax ^ 2 * ((2 * Cmom + 4 * Cmom ^ 2) * Mψ ^ 2 * |Real.log D.εHS| ^ 2 * D.εHS ^ dhm.θ) :=
          mul_le_mul hM2 hRHS_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  -- Apply hcomp to ρ, m, E!
  have hψL_m : Measurable (fun p : Vel × Vel => ψ (D.L • p.1)) :=
    hψm.comp (measurable_fst.const_smul D.L)
  have hρ := hcomp (fun p => ψ (D.L • p.1)) hψL_m
    (fun p => by
      calc |ψ (D.L • p.1)| ≤ Mψ := hψb _
        _ ≤ Mψ * (1 + ‖p.2‖ ^ 2) := by nlinarith [sq_nonneg ‖p.2‖])
    (fun p => by
      calc ψ (D.L • p.1) ^ 2 = |ψ (D.L • p.1)| ^ 2 := (sq_abs _).symm
        _ ≤ Mψ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hψb _) 2
        _ ≤ Mψ ^ 2 * (1 + ‖p.2‖ ^ 4) := by nlinarith [pow_nonneg (norm_nonneg p.2) 4])
  have hm := hcomp (fun p => ψ (D.L • p.1) * p.2 0)
    (hψL_m.mul ((EuclideanSpace.proj 0).continuous.measurable.comp measurable_snd))
    (fun p => by
      rw [abs_mul]
      have hv0 : |p.2 0| ≤ ‖p.2‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 0
      have hv : |p.2 0| ≤ 1 + ‖p.2‖ ^ 2 := by nlinarith [sq_nonneg (‖p.2‖ - 1)]
      exact mul_le_mul (hψb _) hv (abs_nonneg _) hMψ)
    (fun p => by
      rw [mul_pow]
      have hv0 : |p.2 0| ≤ ‖p.2‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le p.2 0
      have hv2 : (p.2 0) ^ 2 ≤ ‖p.2‖ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv0 2
      have hv4 : (p.2 0) ^ 2 ≤ 1 + ‖p.2‖ ^ 4 := by nlinarith [sq_nonneg (‖p.2‖ ^ 2 - 1)]
      have hψ2 : ψ (D.L • p.1) ^ 2 ≤ Mψ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψb _) 2
      exact mul_le_mul hψ2 hv4 (sq_nonneg _) (sq_nonneg _))
  have hE := hcomp (fun p => ψ (D.L • p.1) * ((1 / 2 : ℝ) * ‖p.2‖ ^ 2))
    (hψL_m.mul (measurable_const.mul (measurable_snd.norm.pow_const 2)))
    (fun p => by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖p.2‖ ^ 2)]
      exact mul_le_mul (hψb _) (by nlinarith [sq_nonneg ‖p.2‖]) (by positivity) hMψ)
    (fun p => by
      rw [mul_pow]
      have hψ2 : ψ (D.L • p.1) ^ 2 ≤ Mψ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hψb _) 2
      have hv4 : ((1 / 2 : ℝ) * ‖p.2‖ ^ 2) ^ 2 ≤ 1 + ‖p.2‖ ^ 4 := by
        nlinarith [pow_nonneg (norm_nonneg p.2) 4]
      exact mul_le_mul hψ2 hv4 (sq_nonneg _) (sq_nonneg _))
  dsimp only [HardSphereData.empFields]
  exact ⟨hρ.1, hm.1, hE.1, hρ.2.1, hm.2.1, hE.2.1, by linarith [hρ.2.2, hm.2.2, hE.2.2]⟩

/-- **Proposition 5.3(i) Chebyshev probability bound (eqs. 1.20 & 1.24).**
Converts genuine $L^2$ empirical variance against a Boltzmann average `μBoltz` plus a deterministic
hydrodynamic gap `(μBoltz - μTarget).norm` into an explicit probability bound under `P` for
`{(U samp - μTarget).norm > ζ}`. -/
theorem prop_emp_fields_chebyshev {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {U : Ω → EulerState} {μBoltz μTarget : EulerState} {V ζ : ℝ}
    (hζ : 0 < ζ) (hV : 0 ≤ V)
    (hmρ : Measurable (fun samp => (U samp).ρ))
    (hmm : Measurable (fun samp => (U samp).m))
    (hmE : Measurable (fun samp => (U samp).E))
    (hiρ : Integrable (fun samp => ((U samp).ρ - μBoltz.ρ) ^ 2) P)
    (him : Integrable (fun samp => ((U samp).m - μBoltz.m) ^ 2) P)
    (hiE : Integrable (fun samp => ((U samp).E - μBoltz.E) ^ 2) P)
    (hvar : (∫ samp, ((U samp).ρ - μBoltz.ρ) ^ 2 ∂P) +
            (∫ samp, ((U samp).m - μBoltz.m) ^ 2 ∂P) +
            (∫ samp, ((U samp).E - μBoltz.E) ^ 2 ∂P) ≤ V) :
    P {samp | ζ < (U samp - μTarget).norm} ≤
      ENNReal.ofReal (ζ⁻¹ ^ 2 * (6 * V + 2 * (μBoltz - μTarget).norm ^ 2)) := by
  let f : Ω → ℝ := fun samp => ((U samp - μTarget).norm) ^ 2
  have hfm : Measurable f := by
    have hnorm : Measurable (fun samp => (U samp - μTarget).norm) := by
      unfold EulerState.norm
      exact (((hmρ.sub measurable_const).abs).add ((hmm.sub measurable_const).abs)).add
        ((hmE.sub measurable_const).abs)
    exact hnorm.pow_const 2
  let g : Ω → ℝ := fun samp =>
    6 * (((U samp).ρ - μBoltz.ρ) ^ 2 + ((U samp).m - μBoltz.m) ^ 2 + ((U samp).E - μBoltz.E) ^ 2) +
    2 * (μBoltz - μTarget).norm ^ 2
  have hgi : Integrable g P :=
    (((hiρ.add him).add hiE).const_mul 6).add (integrable_const _)
  have hfg : ∀ samp, f samp ≤ g samp := fun samp => by
    dsimp only [f, g]
    have htri : (U samp - μTarget).norm ≤ (U samp - μBoltz).norm + (μBoltz - μTarget).norm := by
      change |(U samp).ρ - μTarget.ρ| + |(U samp).m - μTarget.m| + |(U samp).E - μTarget.E| ≤
        (|(U samp).ρ - μBoltz.ρ| + |(U samp).m - μBoltz.m| + |(U samp).E - μBoltz.E|) +
        (|μBoltz.ρ - μTarget.ρ| + |μBoltz.m - μTarget.m| + |μBoltz.E - μTarget.E|)
      have h1 : |(U samp).ρ - μTarget.ρ| ≤ |(U samp).ρ - μBoltz.ρ| + |μBoltz.ρ - μTarget.ρ| := by
        simpa only [sub_add_sub_cancel] using abs_add_le ((U samp).ρ - μBoltz.ρ) (μBoltz.ρ - μTarget.ρ)
      have h2 : |(U samp).m - μTarget.m| ≤ |(U samp).m - μBoltz.m| + |μBoltz.m - μTarget.m| := by
        simpa only [sub_add_sub_cancel] using abs_add_le ((U samp).m - μBoltz.m) (μBoltz.m - μTarget.m)
      have h3 : |(U samp).E - μTarget.E| ≤ |(U samp).E - μBoltz.E| + |μBoltz.E - μTarget.E| := by
        simpa only [sub_add_sub_cancel] using abs_add_le ((U samp).E - μBoltz.E) (μBoltz.E - μTarget.E)
      linarith
    have hnn : 0 ≤ (U samp - μTarget).norm := by
      unfold EulerState.norm; positivity
    have hsq1 : ((U samp - μTarget).norm) ^ 2 ≤
        2 * ((U samp - μBoltz).norm) ^ 2 + 2 * (μBoltz - μTarget).norm ^ 2 := by
      have h1 := pow_le_pow_left₀ hnn htri 2
      nlinarith [sq_nonneg ((U samp - μBoltz).norm - (μBoltz - μTarget).norm)]
    have hcs : ((U samp - μBoltz).norm) ^ 2 ≤
        3 * (((U samp).ρ - μBoltz.ρ) ^ 2 + ((U samp).m - μBoltz.m) ^ 2 + ((U samp).E - μBoltz.E) ^ 2) := by
      change (|(U samp).ρ - μBoltz.ρ| + |(U samp).m - μBoltz.m| + |(U samp).E - μBoltz.E|) ^ 2 ≤ _
      have ha : |(U samp).ρ - μBoltz.ρ| ^ 2 = ((U samp).ρ - μBoltz.ρ) ^ 2 := sq_abs _
      have hb : |(U samp).m - μBoltz.m| ^ 2 = ((U samp).m - μBoltz.m) ^ 2 := sq_abs _
      have hc : |(U samp).E - μBoltz.E| ^ 2 = ((U samp).E - μBoltz.E) ^ 2 := sq_abs _
      nlinarith [sq_nonneg (|(U samp).ρ - μBoltz.ρ| - |(U samp).m - μBoltz.m|),
        sq_nonneg (|(U samp).m - μBoltz.m| - |(U samp).E - μBoltz.E|),
        sq_nonneg (|(U samp).E - μBoltz.E| - |(U samp).ρ - μBoltz.ρ|)]
    linarith
  have hfi : Integrable f P :=
    hgi.mono' hfm.aestronglyMeasurable (Filter.Eventually.of_forall fun samp => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hfg samp)
  have hint_le : (∫ samp, f samp ∂P) ≤ 6 * V + 2 * (μBoltz - μTarget).norm ^ 2 := by
    have h1 : (∫ samp, f samp ∂P) ≤ ∫ samp, g samp ∂P := integral_mono hfi hgi hfg
    have hi12 : Integrable (fun samp => ((U samp).ρ - μBoltz.ρ) ^ 2 + ((U samp).m - μBoltz.m) ^ 2) P :=
      hiρ.add him
    have hi123 : Integrable (fun samp => ((U samp).ρ - μBoltz.ρ) ^ 2 + ((U samp).m - μBoltz.m) ^ 2 +
        ((U samp).E - μBoltz.E) ^ 2) P := hi12.add hiE
    have h2 : (∫ samp, g samp ∂P) =
        6 * ((∫ samp, ((U samp).ρ - μBoltz.ρ) ^ 2 ∂P) +
             (∫ samp, ((U samp).m - μBoltz.m) ^ 2 ∂P) +
             (∫ samp, ((U samp).E - μBoltz.E) ^ 2 ∂P)) +
        2 * (μBoltz - μTarget).norm ^ 2 := by
      dsimp only [g]
      rw [integral_add (hi123.const_mul 6) (integrable_const _),
        integral_const_mul, integral_add hi12 hiE, integral_add hiρ him, integral_const]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hsub : {samp | ζ < (U samp - μTarget).norm} ⊆ {samp | ENNReal.ofReal (ζ ^ 2) ≤ ENNReal.ofReal (f samp)} := by
    intro samp hs
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hζ.le (le_of_lt hs) 2)
  have hmarkov := mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp hfm).aemeasurable
    (ENNReal.ofReal (ζ ^ 2)) (μ := P)
  have hlint : (∫⁻ samp, ENNReal.ofReal (f samp) ∂P) = ENNReal.ofReal (∫ samp, f samp ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun _ => sq_nonneg _)).symm
  have hmul : ENNReal.ofReal (ζ ^ 2) * P {samp | ζ < (U samp - μTarget).norm} ≤
      ENNReal.ofReal (6 * V + 2 * (μBoltz - μTarget).norm ^ 2) := by
    calc ENNReal.ofReal (ζ ^ 2) * P {samp | ζ < (U samp - μTarget).norm}
        ≤ ENNReal.ofReal (ζ ^ 2) * P {samp | ENNReal.ofReal (ζ ^ 2) ≤ ENNReal.ofReal (f samp)} :=
          mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le
      _ ≤ ∫⁻ samp, ENNReal.ofReal (f samp) ∂P := hmarkov
      _ = ENNReal.ofReal (∫ samp, f samp ∂P) := hlint
      _ ≤ ENNReal.ofReal (6 * V + 2 * (μBoltz - μTarget).norm ^ 2) := ENNReal.ofReal_le_ofReal hint_le
  have hmul2 := mul_le_mul_of_nonneg_left hmul (zero_le (a := ENNReal.ofReal (ζ⁻¹ ^ 2)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg _),
    show ζ⁻¹ ^ 2 * ζ ^ 2 = 1 by field_simp [hζ.ne'], ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (sq_nonneg _)] at hmul2
  exact hmul2

end HardSphereEuler
