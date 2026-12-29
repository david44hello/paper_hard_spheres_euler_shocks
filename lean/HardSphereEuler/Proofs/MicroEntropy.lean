-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.EntropyTransfer
public import HardSphereEuler.Proofs.MaxwellianEntropy
public import HardSphereEuler.Proofs.MicroBridgeAndMoments
public import HardSphereEuler.Proofs.XLogXAndRH
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Section 5.3: Main Theorem 1.4 — Quantitative Analytical Core for Shock Entropy Production

Proves the quantitative analytical lemmas and bounds of Section 5.3:
- `heightTrunc_ceiling_and_L1`: Pointwise ceiling $0 \le \bar f_1^{(M_{\mathrm{tr}})} \le M_{\mathrm{tr}}$
  and $L^1$ contraction $|\bar f_1^{(M_{\mathrm{tr}})} - F| \le |F_1 - F|$ whenever $0 \le F \le M_{\mathrm{tr}}$.
- `coarseGrainedF1_ceiling`: $L^\infty$ ceiling $0 \le f_{1,\eta} \le 2 M_\mu$ for the
  untruncated phase-space coarse-grained density $f_{1,\eta} = \Phi_\eta *_{x_1,v} F_1$ of
  $L$-periodic densities ($2\eta \le L$) from $0 \le F \le \frac{3}{2} M_\mu$ and the periodic
  Young $L^\infty$-$L^1$ margin $\|\Phi_\eta\|_\infty \|F_1(t) - F(t)\|_{L^1([-L/2,L/2]\times\mathbb{R}^3)} \le \frac{1}{2} M_\mu$.
- `thm_micro_entropy_part1`: Quantitative $L^1([0, T] \times [-L/2, L/2])$ bound on
  $(\mathcal{H}_1[\widehat f_1] - \eta(U), \mathcal{J}_1[\widehat f_1] - q(U))$ in terms of the
  weighted $(1 + |v|^2) L^1$ distance $D$ and ceiling $M_0 \ge 1$ (wired via
  `boltzmannH_localMaxwellian` and `boltzmannJ_localMaxwellian`).
- `thm_micro_entropy_part2_explicit`: Quantitative convergence of the nonnegative regularized
  collision dissipation $\varepsilon^{-1} D_{H, R_{\mathrm{cut}}}^{(\lambda)}(\bar f_1^{(M_{\mathrm{tr}})})$
  to $\varepsilon^{-1} D_H(F^{\varepsilon,\mathrm{per}})$ under explicit scales
  $R_{\mathrm{cut}} = \sqrt{\frac{4}{q'}|\log \varepsilon|}$ and $\lambda = \varepsilon^{8 C_1 / q' + 2}$
  from a.e. two-sided Gaussian bounds (`lem_gauss_lower`) and an assumed $O(L \varepsilon_{\mathrm{HS}}^\theta)$
  $L^1$ proximity hypothesis between $F_1$ and $F^{\varepsilon,\mathrm{per}}$.
- `thm_micro_entropy_part3_portmanteau` & `cut_primitive_unif_bound`: Final Portmanteau squeeze
  (given the open/closed Portmanteau inequalities, no-atom condition, and uniform convergence
  $Y_n \to Y$) and uniform convergence of the cut primitive $Y_1 \to Y$ on $[0, T] \times [-L/2, L/2]$
  from $L^1$ density proximity.
-/

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology Classical

namespace HardSphereEuler

/-- **Height-truncation ceiling and $L^1$ contraction** (Proof of Thm 1.4(i)–(ii)).
Whenever $0 \le F_1$ and $0 \le F \le M_{\mathrm{tr}}$, the height-truncated density
`heightTrunc Mtr F1` satisfies $0 \le \bar f_1^{(M_{\mathrm{tr}})} \le M_{\mathrm{tr}}$ and
$|\bar f_1^{(M_{\mathrm{tr}})} - F| \le |F_1 - F|$ pointwise. -/
theorem heightTrunc_ceiling_and_L1 {Mtr : ℝ} (hMtr : 0 ≤ Mtr)
    {F1 F : ℝ → ℝ → Vel → ℝ} {t x : ℝ} {v : Vel}
    (hF1 : 0 ≤ F1 t x v) (hF_nn : 0 ≤ F t x v) (hF_le : F t x v ≤ Mtr) :
    0 ≤ heightTrunc Mtr F1 t x v ∧
    heightTrunc Mtr F1 t x v ≤ Mtr ∧
    |heightTrunc Mtr F1 t x v - F t x v| ≤ |F1 t x v - F t x v| := by
  unfold heightTrunc
  refine ⟨le_min hF1 hMtr, min_le_right _ _, ?_⟩
  rcases le_total (F1 t x v) Mtr with hle | hge
  · rw [min_eq_left hle]
  · rw [min_eq_right hge, abs_of_nonneg (sub_nonneg.mpr hF_le),
        abs_of_nonneg (sub_nonneg.mpr (le_trans hF_le hge))]
    linarith

/-- **$L^\infty$ ceiling for untruncated coarse-grained $f_{1,\eta}$ on periodic domains** (Proof of Thm 1.4(i)).
Assumes $L$-periodicity of $F_1, F$, coarse-graining scale $0 < \eta \le L/2$, $0 \le F_1$,
the pointwise ceiling $F \le \frac{3}{2} M_\mu$, the integrability hypotheses (`hIntDiff`, `hInt1`,
`hIntF`), that $\Phi_\eta$ has integral $1$ (`hIntPhi`), and the one-period Young $L^\infty$-$L^1$
margin $\|\Phi_\eta\|_\infty \|F_1(t) - F(t)\|_{L^1([-L/2,L/2]\times\mathbb{R}^3)} \le \frac{1}{2} M_\mu$.
Concludes $0 \le f_{1,\eta}(t, x, v) \le 2 M_\mu$ without height truncation. -/
theorem coarseGrainedF1_ceiling {φ : ℝ → ℝ} (hφ : ValidMollifier φ)
    {L η Mφ Mμ : ℝ} (hL : 0 < L) (hη : 0 < η) (h2η : 2 * η ≤ L) (hMφ : 0 ≤ Mφ) (hMμ : 0 ≤ Mμ)
    (hφ_le : ∀ z, φ z ≤ Mφ)
    {F1 F : ℝ → ℝ → Vel → ℝ} {t x : ℝ} {v : Vel}
    (hper1 : IsSpatiallyPeriodic L F1) (hperF : IsSpatiallyPeriodic L F)
    (hF1_nn : ∀ y w, 0 ≤ F1 t y w)
    (hF_le : ∀ y w, F t y w ≤ (3 / 2 : ℝ) * Mμ)
    (hIntDiff : Integrable (fun p : ℝ × Vel => |F1 t p.1 p.2 - F t p.1 p.2|)
      ((volume.restrict (Set.Icc (-(L / 2)) (L / 2))).prod volume))
    (hInt1 : Integrable (fun p : ℝ × Vel => phaseMollifier φ η (x - p.1) (v - p.2) * F1 t p.1 p.2))
    (hIntF : Integrable (fun p : ℝ × Vel => phaseMollifier φ η (x - p.1) (v - p.2) * F t p.1 p.2))
    (hIntPhi : (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w)) = 1)
    (hMargin : η ^ (-(4 : ℤ)) * Mφ ^ 4 *
      (∫ y in Set.Icc (-(L / 2)) (L / 2), ∫ w : Vel, |F1 t y w - F t y w|) ≤ (1 / 2 : ℝ) * Mμ) :
    0 ≤ coarseGrainedF1 φ η F1 t x v ∧ coarseGrainedF1 φ η F1 t x v ≤ 2 * Mμ := by
  have hPhi_nn : ∀ y w, 0 ≤ phaseMollifier φ η y w := by
    intro y w
    unfold phaseMollifier
    have hη4 : 0 ≤ η ^ (-(4 : ℤ)) := zpow_nonneg hη.le _
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hη4 (hφ.nonneg _)) (hφ.nonneg _))
      (hφ.nonneg _)) (hφ.nonneg _)
  have hPhi_le : ∀ y w, phaseMollifier φ η y w ≤ η ^ (-(4 : ℤ)) * Mφ ^ 4 := by
    intro y w
    unfold phaseMollifier
    have hη4 : 0 ≤ η ^ (-(4 : ℤ)) := zpow_nonneg hη.le _
    have h1 : φ (y / η) ≤ Mφ := hφ_le _
    have h2 : φ (w 0 / η) ≤ Mφ := hφ_le _
    have h3 : φ (w 1 / η) ≤ Mφ := hφ_le _
    have h4 : φ (w 2 / η) ≤ Mφ := hφ_le _
    have hp : φ (y / η) * φ (w 0 / η) * φ (w 1 / η) * φ (w 2 / η) ≤ Mφ ^ 4 := by
      have p12 : φ (y / η) * φ (w 0 / η) ≤ Mφ * Mφ :=
        mul_le_mul h1 h2 (hφ.nonneg _) hMφ
      have p123 : φ (y / η) * φ (w 0 / η) * φ (w 1 / η) ≤ Mφ * Mφ * Mφ :=
        mul_le_mul p12 h3 (hφ.nonneg _) (by positivity)
      have p1234 : φ (y / η) * φ (w 0 / η) * φ (w 1 / η) * φ (w 2 / η) ≤ Mφ * Mφ * Mφ * Mφ :=
        mul_le_mul p123 h4 (hφ.nonneg _) (by positivity)
      simpa [pow_succ, mul_assoc] using p1234
    calc η ^ (-(4 : ℤ)) * φ (y / η) * φ (w 0 / η) * φ (w 1 / η) * φ (w 2 / η)
        = η ^ (-(4 : ℤ)) * (φ (y / η) * φ (w 0 / η) * φ (w 1 / η) * φ (w 2 / η)) := by ring
      _ ≤ η ^ (-(4 : ℤ)) * Mφ ^ 4 := mul_le_mul_of_nonneg_left hp hη4
  have hPhi_zero_outside : ∀ y : ℝ, y ∉ Set.Icc (x - η) (x + η) → ∀ w : Vel,
      phaseMollifier φ η (x - y) (v - w) = 0 := by
    intro y hy w
    have hgt : 1 < |(x - y) / η| := by
      rw [abs_div, abs_of_pos hη, one_lt_div hη]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
      rcases hy with hlt | hgt'
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    unfold phaseMollifier
    rw [hφ.supp _ hgt]; ring
  unfold coarseGrainedF1
  constructor
  · exact integral_nonneg fun y => integral_nonneg fun w => mul_nonneg (hPhi_nn _ _) (hF1_nn y w)
  · have hF_bound : (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w) ≤
        (3 / 2 : ℝ) * Mμ := by
      have hIntPhiProd : Integrable (fun p : ℝ × Vel => phaseMollifier φ η (x - p.1) (v - p.2)) := by
        have hcont : Continuous (fun p : ℝ × Vel => phaseMollifier φ η (x - p.1) (v - p.2)) := by
          unfold phaseMollifier
          have hc0 : Continuous (fun p : ℝ × Vel => φ ((x - p.1) / η)) :=
            hφ.smooth.continuous.comp ((continuous_const.sub continuous_fst).div_const η)
          have hc1 : Continuous (fun p : ℝ × Vel => φ ((v - p.2) 0 / η)) :=
            hφ.smooth.continuous.comp
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).comp
                (continuous_const.sub continuous_snd)).div_const η)
          have hc2 : Continuous (fun p : ℝ × Vel => φ ((v - p.2) 1 / η)) :=
            hφ.smooth.continuous.comp
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp
                (continuous_const.sub continuous_snd)).div_const η)
          have hc3 : Continuous (fun p : ℝ × Vel => φ ((v - p.2) 2 / η)) :=
            hφ.smooth.continuous.comp
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
                (continuous_const.sub continuous_snd)).div_const η)
          exact (((continuous_const.mul hc0).mul hc1).mul hc2).mul hc3
        have hsupp : HasCompactSupport (fun p : ℝ × Vel => phaseMollifier φ η (x - p.1) (v - p.2)) := by
          refine HasCompactSupport.of_support_subset_isCompact
            ((isCompact_Icc (a := x - η) (b := x + η)).prod (isCompact_closedBall v (2 * η))) ?_
          intro p hp
          rw [Function.mem_support] at hp
          have hbound : ∀ z : ℝ, φ (z / η) ≠ 0 → |z| ≤ η := by
            intro z hz
            have hle : |z / η| ≤ 1 := by
              by_contra hgt; push Not at hgt; exact hz (hφ.supp _ hgt)
            rwa [abs_div, abs_of_pos hη, div_le_one hη] at hle
          have hne0 : φ ((x - p.1) / η) ≠ 0 := fun h => hp (by unfold phaseMollifier; rw [h]; ring)
          have hne1 : φ ((v - p.2) 0 / η) ≠ 0 := fun h => hp (by unfold phaseMollifier; rw [h]; ring)
          have hne2 : φ ((v - p.2) 1 / η) ≠ 0 := fun h => hp (by unfold phaseMollifier; rw [h]; ring)
          have hne3 : φ ((v - p.2) 2 / η) ≠ 0 := fun h => hp (by unfold phaseMollifier; rw [h]; ring)
          have hb0 := abs_le.mp (hbound _ hne0)
          have hb1 := hbound _ hne1
          have hb2 := hbound _ hne2
          have hb3 := hbound _ hne3
          refine ⟨⟨by linarith, by linarith⟩, ?_⟩
          rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          have hsq : ‖v - p.2‖ ^ 2 ≤ (2 * η) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
            simp only [Real.norm_eq_abs]
            nlinarith [abs_nonneg ((v - p.2) 0), abs_nonneg ((v - p.2) 1), abs_nonneg ((v - p.2) 2)]
          nlinarith [norm_nonneg (v - p.2)]
        exact hcont.integrable_of_hasCompactSupport hsupp
      calc (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w)
          = ∫ p : ℝ × Vel, phaseMollifier φ η (x - p.1) (v - p.2) * F t p.1 p.2 := by
            rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hIntF]
        _ ≤ ∫ p : ℝ × Vel, ((3 / 2 : ℝ) * Mμ) * phaseMollifier φ η (x - p.1) (v - p.2) := by
            refine integral_mono hIntF (hIntPhiProd.const_mul _) fun p => ?_
            calc phaseMollifier φ η (x - p.1) (v - p.2) * F t p.1 p.2
                ≤ phaseMollifier φ η (x - p.1) (v - p.2) * ((3 / 2 : ℝ) * Mμ) :=
                  mul_le_mul_of_nonneg_left (hF_le p.1 p.2) (hPhi_nn _ _)
              _ = ((3 / 2 : ℝ) * Mμ) * phaseMollifier φ η (x - p.1) (v - p.2) := by ring
        _ = ((3 / 2 : ℝ) * Mμ) * ∫ p : ℝ × Vel, phaseMollifier φ η (x - p.1) (v - p.2) :=
            integral_const_mul _ _
        _ = ((3 / 2 : ℝ) * Mμ) * (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w)) := by
            rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hIntPhiProd]
        _ = (3 / 2 : ℝ) * Mμ := by rw [hIntPhi, mul_one]
    have hDiff_bound : (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F1 t y w) -
        (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w) ≤
        (1 / 2 : ℝ) * Mμ := by
      let g : ℝ → ℝ := fun y => ∫ w : Vel, |F1 t y w - F t y w|
      have hg_nn : ∀ y, 0 ≤ g y := fun y => integral_nonneg fun w => abs_nonneg _
      have hg_per : Function.Periodic g L := by
        intro y
        dsimp only [g]
        simp_rw [hper1 t y, hperF t y]
      have hg_int_base : IntegrableOn g (Set.Icc (-(L / 2)) (L / 2)) :=
        hIntDiff.integral_prod_left
      have hg_int_k : ∀ k : ℤ,
          IntegrableOn g (Set.Icc (-(L / 2) + (k : ℝ) * L) (L / 2 + (k : ℝ) * L)) := by
        intro k
        have hind : Integrable ((Set.Icc (-(L / 2)) (L / 2)).indicator g) volume :=
          (integrable_indicator_iff measurableSet_Icc).mpr hg_int_base
        have hmp := MeasureTheory.measurePreserving_add_right volume (-(k : ℝ) * L)
        have hshift : Integrable (fun y => (Set.Icc (-(L / 2)) (L / 2)).indicator g (y + -(k : ℝ) * L)) volume :=
          (hmp.integrable_comp_emb (measurableEmbedding_addRight _)).mpr hind
        refine (integrable_indicator_iff measurableSet_Icc).mp ?_
        refine hshift.congr (Filter.Eventually.of_forall fun y => ?_)
        dsimp only
        by_cases hy : y ∈ Set.Icc (-(L / 2) + (k : ℝ) * L) (L / 2 + (k : ℝ) * L)
        · have hy' : y + -(k : ℝ) * L ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
          have hadd : y + -(k : ℝ) * L + (k : ℝ) * L = y := by ring
          simpa [hadd] using (hg_per.int_mul k (y + -(k : ℝ) * L)).symm
        · have hy' : y + -(k : ℝ) * L ∉ Set.Icc (-(L / 2)) (L / 2) := fun h =>
            hy ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy']
      set k0 : ℤ := Int.floor ((x - η + L / 2) / L)
      have hk0_le : -(L / 2) + (k0 : ℝ) * L ≤ x - η := by
        have hfl : (k0 : ℝ) ≤ (x - η + L / 2) / L := Int.floor_le _
        have hmul : (k0 : ℝ) * L ≤ x - η + L / 2 := (le_div_iff₀ hL).mp hfl
        linarith
      have hk0_lt : x - η < L / 2 + (k0 : ℝ) * L := by
        have hfl : (x - η + L / 2) / L < (k0 : ℝ) + 1 := Int.lt_floor_add_one _
        have hmul : x - η + L / 2 < ((k0 : ℝ) + 1) * L := (div_lt_iff₀ hL).mp hfl
        linarith
      have hsub_union : Set.Icc (x - η) (x - η + L) ⊆
          Set.Icc (-(L / 2) + (k0 : ℝ) * L) (L / 2 + (k0 : ℝ) * L) ∪
          Set.Icc (-(L / 2) + ((k0 + 1 : ℤ) : ℝ) * L) (L / 2 + ((k0 + 1 : ℤ) : ℝ) * L) := by
        intro y hy
        rcases le_or_gt y (L / 2 + (k0 : ℝ) * L) with hle | hgt
        · exact Or.inl ⟨by linarith [hy.1], hle⟩
        · exact Or.inr ⟨by push_cast; linarith, by push_cast; linarith [hy.2]⟩
      have hg_int_shift : IntegrableOn g (Set.Icc (x - η) (x - η + L)) :=
        ((hg_int_k k0).union (hg_int_k (k0 + 1))).mono_set hsub_union
      have hSub : Integrable (fun p : ℝ × Vel =>
          phaseMollifier φ η (x - p.1) (v - p.2) * (F1 t p.1 p.2 - F t p.1 p.2)) :=
        (hInt1.sub hIntF).congr (Filter.Eventually.of_forall fun p => by dsimp only [Pi.sub_apply]; ring)
      have hae_w_base : ∀ᵐ y ∂(volume.restrict (Set.Icc (-(L / 2)) (L / 2))),
          Integrable (fun w : Vel => |F1 t y w - F t y w|) :=
        hIntDiff.prod_right_ae
      have hae_w_k : ∀ k : ℤ,
          ∀ᵐ y ∂(volume.restrict (Set.Icc (-(L / 2) + (k : ℝ) * L) (L / 2 + (k : ℝ) * L))),
          Integrable (fun w : Vel => |F1 t y w - F t y w|) := by
        intro k
        have hB0 : volume ({y : ℝ | ¬ Integrable (fun w : Vel => |F1 t y w - F t y w|)} ∩
            Set.Icc (-(L / 2)) (L / 2)) = 0 := by
          rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hae_w_base
          convert hae_w_base using 2
          ext y
          simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_Icc, not_imp]
          tauto
        have hper_set : ∀ y : ℝ,
            Integrable (fun w : Vel => |F1 t (y + (k : ℝ) * L) w - F t (y + (k : ℝ) * L) w|) ↔
            Integrable (fun w : Vel => |F1 t y w - F t y w|) := by
          intro y
          have h1 : ∀ w, F1 t (y + (k : ℝ) * L) w = F1 t y w := fun w => by
            have hp : Function.Periodic (fun z => F1 t z w) L := fun z => hper1 t z w
            exact hp.int_mul k y
          have h2 : ∀ w, F t (y + (k : ℝ) * L) w = F t y w := fun w => by
            have hp : Function.Periodic (fun z => F t z w) L := fun z => hperF t z w
            exact hp.int_mul k y
          simp_rw [h1, h2]
        rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
        have hEqSet : {y : ℝ | ¬ (y ∈ Set.Icc (-(L / 2) + (k : ℝ) * L) (L / 2 + (k : ℝ) * L) →
            Integrable (fun w : Vel => |F1 t y w - F t y w|))} =
            (fun y => y + (-(k : ℝ) * L)) ⁻¹'
              ({y : ℝ | ¬ Integrable (fun w : Vel => |F1 t y w - F t y w|)} ∩
                Set.Icc (-(L / 2)) (L / 2)) := by
          ext y
          simp only [Set.mem_setOf_eq, not_imp, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hni⟩
            refine ⟨?_, by linarith, by linarith⟩
            intro hi
            apply hni
            have := (hper_set (y + -(k : ℝ) * L)).mpr hi
            have hadd : y + -(k : ℝ) * L + (k : ℝ) * L = y := by ring
            simpa [hadd] using this
          · rintro ⟨hni, h1, h2⟩
            refine ⟨⟨by linarith, by linarith⟩, fun hi => hni ?_⟩
            have hadd : y + -(k : ℝ) * L + (k : ℝ) * L = y := by ring
            exact (hper_set (y + -(k : ℝ) * L)).mp (by simpa [hadd] using hi)
        rw [hEqSet, MeasureTheory.measure_preimage_add_right, hB0]
      have hae_w_shift : ∀ᵐ y ∂(volume.restrict (Set.Icc (x - η) (x + η))),
          Integrable (fun w : Vel => |F1 t y w - F t y w|) := by
        have hk0_null := hae_w_k k0
        have hk1_null := hae_w_k (k0 + 1)
        rw [ae_restrict_iff' measurableSet_Icc, ae_iff] at hk0_null hk1_null
        rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
        refine measure_mono_null (t :=
          {a : ℝ | ¬(a ∈ Set.Icc (-(L / 2) + (k0 : ℝ) * L) (L / 2 + (k0 : ℝ) * L) →
            Integrable (fun w : Vel => |F1 t a w - F t a w|))} ∪
          {a : ℝ | ¬(a ∈ Set.Icc (-(L / 2) + ((k0 + 1 : ℤ) : ℝ) * L) (L / 2 + ((k0 + 1 : ℤ) : ℝ) * L) →
            Integrable (fun w : Vel => |F1 t a w - F t a w|))}) ?_
          (measure_union_null hk0_null hk1_null)
        intro y hy
        simp only [Set.mem_setOf_eq, not_imp] at hy
        have hmem := hsub_union (Set.Icc_subset_Icc_right (by linarith) hy.1)
        rcases hmem with hmem | hmem
        · exact Or.inl (by simp only [Set.mem_setOf_eq, not_imp]; exact ⟨hmem, hy.2⟩)
        · exact Or.inr (by simp only [Set.mem_setOf_eq, not_imp]; exact ⟨hmem, hy.2⟩)
      have hae_sub_w : ∀ᵐ y ∂(volume.restrict (Set.Icc (x - η) (x + η))),
          Integrable (fun w : Vel =>
            phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w)) :=
        ae_restrict_of_ae hSub.prod_right_ae
      have hH_eq : (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F1 t y w) -
          (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w) =
          ∫ y in Set.Icc (x - η) (x + η),
            ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w) := by
        calc (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F1 t y w) -
              (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w)
            = (∫ p : ℝ × Vel, phaseMollifier φ η (x - p.1) (v - p.2) * F1 t p.1 p.2) -
              (∫ p : ℝ × Vel, phaseMollifier φ η (x - p.1) (v - p.2) * F t p.1 p.2) := by
              rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hInt1,
                  MeasureTheory.integral_prod _ hIntF]
          _ = ∫ p : ℝ × Vel,
                phaseMollifier φ η (x - p.1) (v - p.2) * (F1 t p.1 p.2 - F t p.1 p.2) := by
              rw [← integral_sub hInt1 hIntF]; congr 1; ext p; ring
          _ = ∫ y : ℝ, ∫ w : Vel,
                phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w) := by
              rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hSub]
          _ = ∫ y in Set.Icc (x - η) (x + η),
                ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w) := by
              symm
              refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_
              simp_rw [hPhi_zero_outside y hy, zero_mul, integral_zero]
      have hInt_Icc_le : (∫ y in Set.Icc (x - η) (x + η), g y) ≤
          ∫ y in Set.Icc (-(L / 2)) (L / 2), g y := by
        set c : ℝ := L / 2 + (k0 : ℝ) * L with hc_def
        have hI1 : IntervalIntegrable g volume (x - η) c := by
          have h : IntegrableOn g (Set.uIcc (x - η) c) := by
            rw [Set.uIcc_of_le (by linarith [hk0_lt, hc_def])]
            exact hg_int_shift.mono_set (Set.Icc_subset_Icc_right (by linarith [hk0_le, hc_def]))
          exact h.intervalIntegrable
        have hI2 : IntervalIntegrable g volume c (x - η + L) := by
          have h : IntegrableOn g (Set.uIcc c (x - η + L)) := by
            rw [Set.uIcc_of_le (by linarith [hk0_le, hc_def])]
            exact hg_int_shift.mono_set (Set.Icc_subset_Icc_left (by linarith [hk0_lt, hc_def]))
          exact h.intervalIntegrable
        have hpart1 : (∫ y in (x - η)..c, g y) = ∫ y in (x - η - (k0 : ℝ) * L)..(L / 2), g y := by
          have hsh := intervalIntegral.integral_comp_add_right (f := g) (a := x - η - (k0 : ℝ) * L)
            (b := L / 2) ((k0 : ℝ) * L)
          have heq : (fun y => g (y + (k0 : ℝ) * L)) = g := funext fun y => hg_per.int_mul k0 y
          rw [heq] at hsh
          have ha : x - η - (k0 : ℝ) * L + (k0 : ℝ) * L = x - η := by ring
          have hb : L / 2 + (k0 : ℝ) * L = c := rfl
          rw [ha, hb] at hsh
          exact hsh.symm
        have hpart2 : (∫ y in c..(x - η + L), g y) = ∫ y in (-(L / 2))..(x - η - (k0 : ℝ) * L), g y := by
          have hsh := intervalIntegral.integral_comp_add_right (f := g) (a := -(L / 2))
            (b := x - η - (k0 : ℝ) * L) (((k0 + 1 : ℤ) : ℝ) * L)
          have heq : (fun y => g (y + ((k0 + 1 : ℤ) : ℝ) * L)) = g :=
            funext fun y => hg_per.int_mul (k0 + 1) y
          rw [heq] at hsh
          have ha : -(L / 2) + ((k0 + 1 : ℤ) : ℝ) * L = c := by rw [hc_def]; push_cast; ring
          have hb : x - η - (k0 : ℝ) * L + ((k0 + 1 : ℤ) : ℝ) * L = x - η + L := by push_cast; ring
          rw [ha, hb] at hsh
          exact hsh.symm
        have hBase1 : IntervalIntegrable g volume (-(L / 2)) (x - η - (k0 : ℝ) * L) := by
          have h : IntegrableOn g (Set.uIcc (-(L / 2)) (x - η - (k0 : ℝ) * L)) := by
            rw [Set.uIcc_of_le (by linarith [hk0_le])]
            exact hg_int_base.mono_set (Set.Icc_subset_Icc_right (by linarith [hk0_lt]))
          exact h.intervalIntegrable
        have hBase2 : IntervalIntegrable g volume (x - η - (k0 : ℝ) * L) (L / 2) := by
          have h : IntegrableOn g (Set.uIcc (x - η - (k0 : ℝ) * L) (L / 2)) := by
            rw [Set.uIcc_of_le (by linarith [hk0_lt])]
            exact hg_int_base.mono_set (Set.Icc_subset_Icc_left (by linarith [hk0_le]))
          exact h.intervalIntegrable
        calc (∫ y in Set.Icc (x - η) (x + η), g y)
            ≤ ∫ y in Set.Icc (x - η) (x - η + L), g y := by
              refine setIntegral_mono_set hg_int_shift (Filter.Eventually.of_forall hg_nn)
                (Filter.Eventually.of_forall (Set.Icc_subset_Icc_right (by linarith)))
          _ = ∫ y in (x - η)..(x - η + L), g y := by
              rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
                  ← intervalIntegral.integral_of_le (by linarith)]
          _ = (∫ y in (x - η)..c, g y) + ∫ y in c..(x - η + L), g y :=
              (intervalIntegral.integral_add_adjacent_intervals hI1 hI2).symm
          _ = (∫ y in (-(L / 2))..(x - η - (k0 : ℝ) * L), g y) +
              ∫ y in (x - η - (k0 : ℝ) * L)..(L / 2), g y := by
              rw [hpart1, hpart2, add_comm]
          _ = ∫ y in (-(L / 2))..(L / 2), g y :=
              intervalIntegral.integral_add_adjacent_intervals hBase1 hBase2
          _ = ∫ y in Set.Icc (-(L / 2)) (L / 2), g y := by
              rw [intervalIntegral.integral_of_le (by linarith),
                  ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      calc (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F1 t y w) -
            (∫ y : ℝ, ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * F t y w)
          = ∫ y in Set.Icc (x - η) (x + η),
              ∫ w : Vel, phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w) := hH_eq
        _ ≤ ∫ y in Set.Icc (x - η) (x + η), (η ^ (-(4 : ℤ)) * Mφ ^ 4) * g y := by
            refine integral_mono_ae hSub.integral_prod_left.integrableOn
              ((hg_int_shift.mono_set (Set.Icc_subset_Icc_right (by linarith))).const_mul _) ?_
            filter_upwards [hae_sub_w, hae_w_shift] with y hy1 hy2
            dsimp only [g]
            rw [← integral_const_mul]
            refine integral_mono hy1 (hy2.const_mul _) fun w => ?_
            calc phaseMollifier φ η (x - y) (v - w) * (F1 t y w - F t y w)
                ≤ phaseMollifier φ η (x - y) (v - w) * |F1 t y w - F t y w| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (hPhi_nn _ _)
              _ ≤ (η ^ (-(4 : ℤ)) * Mφ ^ 4) * |F1 t y w - F t y w| :=
                  mul_le_mul_of_nonneg_right (hPhi_le _ _) (abs_nonneg _)
        _ = (η ^ (-(4 : ℤ)) * Mφ ^ 4) * ∫ y in Set.Icc (x - η) (x + η), g y :=
            integral_const_mul _ _
        _ ≤ (η ^ (-(4 : ℤ)) * Mφ ^ 4) * ∫ y in Set.Icc (-(L / 2)) (L / 2), g y :=
            mul_le_mul_of_nonneg_left hInt_Icc_le (by positivity)
        _ ≤ (1 / 2 : ℝ) * Mμ := hMargin
    linarith

private lemma abs_coord_le_norm (v : Vel) (i : Fin 3) : |v i| ≤ ‖v‖ := by
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hle := Finset.single_le_sum (f := fun j : Fin 3 => ‖v j‖ ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs] using hle
  nlinarith [norm_nonneg v, abs_nonneg (v i)]

private lemma abs_xlogx_sub_le_of_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    |xlogx y - xlogx x| ≤ (y - x) * (1 + |Real.log y|) := by
  unfold xlogx
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp only [zero_mul, sub_zero, abs_mul, abs_of_nonneg hxy]
    nlinarith [abs_nonneg (Real.log y)]
  · have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
    have hdiv_pos : 0 < y / x := div_pos hy_pos hx_pos
    have hdiv_ge : 1 ≤ y / x := (one_le_div hx_pos).mpr hxy
    have hlog_nn : 0 ≤ Real.log (y / x) := Real.log_nonneg hdiv_ge
    have hlog_le : Real.log (y / x) ≤ y / x - 1 := Real.log_le_sub_one_of_pos hdiv_pos
    have hsplit : y * Real.log y - x * Real.log x =
        (y - x) * Real.log y + x * Real.log (y / x) := by
      rw [Real.log_div hy_pos.ne' hx_pos.ne']; ring
    have hmul : x * (y / x - 1) = y - x := by
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm x y, mul_div_assoc,
        div_self hx_pos.ne', mul_one]
    rw [hsplit]
    calc |(y - x) * Real.log y + x * Real.log (y / x)|
        ≤ |(y - x) * Real.log y| + |x * Real.log (y / x)| := abs_add_le _ _
      _ = (y - x) * |Real.log y| + x * Real.log (y / x) := by
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy),
            abs_of_nonneg (mul_nonneg hx_pos.le hlog_nn)]
      _ ≤ (y - x) * |Real.log y| + x * (y / x - 1) := by gcongr
      _ = (y - x) * (1 + |Real.log y|) := by rw [hmul]; ring

private lemma abs_xlogx_sub_le_split {M0 δ x y : ℝ}
    (hM0 : 1 ≤ M0) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx0 : 0 ≤ x) (hxM : x ≤ M0) (hy0 : 0 ≤ y) (hyM : y ≤ M0) :
    |xlogx x - xlogx y| ≤
      (1 + |Real.log δ| + Real.log M0) * |x - y| + δ * (2 + |Real.log δ|) := by
  suffices h : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M0 →
      |xlogx b - xlogx a| ≤
        (1 + |Real.log δ| + Real.log M0) * (b - a) + δ * (2 + |Real.log δ|) by
    rcases le_total x y with hxy | hyx
    · rw [abs_sub_comm (xlogx x) (xlogx y), abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact h x y hx0 hxy hyM
    · rw [abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact h y x hy0 hyx hxM
  intro a b ha hab hbM
  have hbase := abs_xlogx_sub_le_of_le ha hab
  have hlogM0 : 0 ≤ Real.log M0 := Real.log_nonneg hM0
  have hlogδ_np : Real.log δ ≤ 0 := Real.log_nonpos hδ0.le hδ1
  have hlogδ_abs : |Real.log δ| = -Real.log δ := abs_of_nonpos hlogδ_np
  rcases le_or_gt δ b with hδb | hbδ
  · have h1 : Real.log δ ≤ Real.log b := Real.log_le_log hδ0 hδb
    have h2 : Real.log b ≤ Real.log M0 := Real.log_le_log (lt_of_lt_of_le hδ0 hδb) hbM
    have h3 : |Real.log b| ≤ |Real.log δ| + Real.log M0 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have h4 : (b - a) * (1 + |Real.log b|) ≤ (1 + |Real.log δ| + Real.log M0) * (b - a) := by
      nlinarith [sub_nonneg.mpr hab]
    have h5 : 0 ≤ δ * (2 + |Real.log δ|) :=
      mul_nonneg hδ0.le (by linarith [abs_nonneg (Real.log δ)])
    linarith
  · have hterm1 : 0 ≤ (1 + |Real.log δ| + Real.log M0) * (b - a) :=
      mul_nonneg (by linarith [abs_nonneg (Real.log δ)]) (sub_nonneg.mpr hab)
    have hblog : b * |Real.log b| ≤ δ * (1 + |Real.log δ|) := by
      rcases eq_or_lt_of_le (le_trans ha hab) with rfl | hb_pos
      · simp only [zero_mul]
        exact mul_nonneg hδ0.le (by linarith [abs_nonneg (Real.log δ)])
      · have hlogb_np : Real.log b ≤ 0 := Real.log_nonpos hb_pos.le (le_trans hbδ.le hδ1)
        rw [abs_of_nonpos hlogb_np]
        have hdiv : -Real.log b = Real.log (δ / b) - Real.log δ := by
          rw [Real.log_div hδ0.ne' hb_pos.ne']; ring
        have hle : Real.log (δ / b) ≤ δ / b - 1 :=
          Real.log_le_sub_one_of_pos (div_pos hδ0 hb_pos)
        have hmul : b * (δ / b - 1) = δ - b := by
          rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm b δ, mul_div_assoc,
            div_self hb_pos.ne', mul_one]
        have hb1 : b * Real.log (δ / b) ≤ δ - b := by
          linarith [mul_le_mul_of_nonneg_left hle hb_pos.le]
        have hb2 : b * (-Real.log δ) ≤ δ * (-Real.log δ) :=
          mul_le_mul_of_nonneg_right hbδ.le (by linarith)
        have hsplit_b : b * (-Real.log b) = b * Real.log (δ / b) + b * (-Real.log δ) := by
          rw [hdiv]; ring
        have hrhs : δ * (1 + |Real.log δ|) = δ + δ * (-Real.log δ) := by
          rw [hlogδ_abs]; ring
        linarith
    have hba : (b - a) * (1 + |Real.log b|) ≤ b * (1 + |Real.log b|) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith [abs_nonneg (Real.log b)])
    linarith

private lemma integrable_exp_neg_mul_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : ℝ => Real.exp (-(c * |x|))) := by
  have hcont : Continuous (fun x : ℝ => Real.exp (-(c * |x|))) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_abs).neg
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ => Real.exp_nonneg _)]
  set r : ℝ≥0∞ := ENNReal.ofReal (Real.exp (-c))
  have hcover : (Set.univ : Set ℝ) ⊆
      (⋃ n : ℕ, Set.Icc (n : ℝ) ((n : ℝ) + 1)) ∪
      (⋃ n : ℕ, Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ))) := by
    intro x _
    rcases le_total 0 x with hx | hx
    · refine Or.inl (Set.mem_iUnion.mpr ⟨⌊x⌋₊, Nat.floor_le hx, (Nat.lt_floor_add_one x).le⟩)
    · refine Or.inr (Set.mem_iUnion.mpr ⟨⌊-x⌋₊, ?_, ?_⟩)
      · have h1 := (Nat.lt_floor_add_one (-x)).le; linarith
      · have h2 := Nat.floor_le (neg_nonneg.mpr hx); linarith
  have hbound_pos : ∀ n : ℕ,
      (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-(c * |x|)))) ≤ r ^ n := by
    intro n
    have hpt : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1),
        ENNReal.ofReal (Real.exp (-(c * |x|))) ≤ r ^ n := by
      intro x hx
      dsimp only [r]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have habs : (n : ℝ) ≤ |x| := le_trans hx.1 (le_abs_self x)
      nlinarith
    calc (∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1), ENNReal.ofReal (Real.exp (-(c * |x|))))
        ≤ ∫⁻ _ in Set.Icc (n : ℝ) ((n : ℝ) + 1), r ^ n :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpt)
      _ = r ^ n * volume (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := setLIntegral_const _ _
      _ = r ^ n := by
          rw [Real.volume_Icc, show (n : ℝ) + 1 - (n : ℝ) = 1 by ring, ENNReal.ofReal_one, mul_one]
  have hbound_neg : ∀ n : ℕ,
      (∫⁻ x in Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)),
        ENNReal.ofReal (Real.exp (-(c * |x|)))) ≤ r ^ n := by
    intro n
    have hpt : ∀ x ∈ Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)),
        ENNReal.ofReal (Real.exp (-(c * |x|))) ≤ r ^ n := by
      intro x hx
      dsimp only [r]
      rw [← ENNReal.ofReal_pow (Real.exp_nonneg _), ← Real.exp_nat_mul]
      apply ENNReal.ofReal_le_ofReal
      apply Real.exp_le_exp.mpr
      have habs : (n : ℝ) ≤ |x| := le_trans (by linarith [hx.2]) (neg_le_abs x)
      nlinarith
    calc (∫⁻ x in Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)), ENNReal.ofReal (Real.exp (-(c * |x|))))
        ≤ ∫⁻ _ in Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)), r ^ n :=
          lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Icc hpt)
      _ = r ^ n * volume (Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ))) := setLIntegral_const _ _
      _ = r ^ n := by
          rw [Real.volume_Icc, show -(n : ℝ) - -((n : ℝ) + 1) = 1 by ring,
            ENNReal.ofReal_one, mul_one]
  have hgeom_fin : ∀ N : ℕ,
      (1 - Real.exp (-c)) * ∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k =
        1 - (Real.exp (-c)) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  have hsum_le : (∑' n : ℕ, r ^ n) ≤ ENNReal.ofReal ((1 - Real.exp (-c))⁻¹) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    set N : ℕ := s.sup id + 1
    have hsub : s ⊆ Finset.range N := fun k hk =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
    have h1 : (∑ k ∈ s, r ^ k) ≤ ∑ k ∈ Finset.range N, r ^ k :=
      Finset.sum_le_sum_of_subset hsub
    have h2 : (∑ k ∈ Finset.range N, r ^ k) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => pow_nonneg (Real.exp_nonneg _) k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (ENNReal.ofReal_pow (Real.exp_nonneg _) k).symm
    have h3 : (∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k) ≤ (1 - Real.exp (-c))⁻¹ := by
      have hpos : 0 < 1 - Real.exp (-c) :=
        sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
      have hmul : (1 - Real.exp (-c)) * (∑ k ∈ Finset.range N, (Real.exp (-c)) ^ k) ≤ 1 := by
        rw [hgeom_fin N]
        linarith [pow_nonneg (Real.exp_nonneg (-c)) N]
      have h4 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, mul_one] at h4
    exact le_trans h1 (by rw [h2]; exact ENNReal.ofReal_le_ofReal h3)
  have hsum_lt : (∑' n : ℕ, r ^ n) < ⊤ := lt_of_le_of_lt hsum_le ENNReal.ofReal_lt_top
  calc (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-(c * |x|))))
      = ∫⁻ x in (Set.univ : Set ℝ), ENNReal.ofReal (Real.exp (-(c * |x|))) := by
          rw [Measure.restrict_univ]
    _ ≤ ∫⁻ x in (⋃ n : ℕ, Set.Icc (n : ℝ) ((n : ℝ) + 1)) ∪
          (⋃ n : ℕ, Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ))),
          ENNReal.ofReal (Real.exp (-(c * |x|))) :=
        lintegral_mono_set hcover
    _ ≤ (∫⁻ x in ⋃ n : ℕ, Set.Icc (n : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-(c * |x|)))) +
        (∫⁻ x in ⋃ n : ℕ, Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)),
          ENNReal.ofReal (Real.exp (-(c * |x|)))) :=
        lintegral_union_le _ _ _
    _ ≤ (∑' n : ℕ, ∫⁻ x in Set.Icc (n : ℝ) ((n : ℝ) + 1),
          ENNReal.ofReal (Real.exp (-(c * |x|)))) +
        (∑' n : ℕ, ∫⁻ x in Set.Icc (-((n : ℝ) + 1)) (-(n : ℝ)),
          ENNReal.ofReal (Real.exp (-(c * |x|)))) :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
    _ ≤ (∑' n : ℕ, r ^ n) + (∑' n : ℕ, r ^ n) :=
        add_le_add (ENNReal.tsum_le_tsum hbound_pos) (ENNReal.tsum_le_tsum hbound_neg)
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hsum_lt, hsum_lt⟩

private lemma integrable_vel_exp_neg_norm :
    Integrable (fun v : Vel => (1 + ‖v‖) * (2 + ‖v‖) * Real.exp (-‖v‖)) := by
  have hcont : Continuous (fun v : Vel => (1 + ‖v‖) * (2 + ‖v‖) * Real.exp (-‖v‖)) :=
    ((continuous_const.add continuous_norm).mul (continuous_const.add continuous_norm)).mul
      (Real.continuous_exp.comp continuous_norm.neg)
  have h1D : Integrable (fun x : ℝ => Real.exp (-((1 / 6 : ℝ) * |x|))) :=
    integrable_exp_neg_mul_abs (by norm_num)
  have hdom : Integrable (fun v : Vel => (32 : ℝ) *
      (Real.exp (-((1 / 6 : ℝ) * |v 0|)) *
       Real.exp (-((1 / 6 : ℝ) * |v 1|)) *
       Real.exp (-((1 / 6 : ℝ) * |v 2|)))) :=
    (integrable_vel_separable h1D h1D h1D).const_mul 32
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hr : 0 ≤ ‖v‖ := norm_nonneg v
  have hexp1 : 1 + ‖v‖ / 4 ≤ Real.exp (‖v‖ / 4) := by linarith [Real.add_one_le_exp (‖v‖ / 4)]
  have hexp2 : (1 + ‖v‖ / 4) ^ 2 ≤ Real.exp (‖v‖ / 2) := by
    have hsq := mul_le_mul hexp1 hexp1 (by positivity) (Real.exp_nonneg _)
    rw [← Real.exp_add, show ‖v‖ / 4 + ‖v‖ / 4 = ‖v‖ / 2 by ring] at hsq
    linarith [show (1 + ‖v‖ / 4) * (1 + ‖v‖ / 4) = (1 + ‖v‖ / 4) ^ 2 by ring]
  have hpoly : (1 + ‖v‖) * (2 + ‖v‖) ≤ 32 * (1 + ‖v‖ / 4) ^ 2 := by nlinarith
  have hstep1 : (1 + ‖v‖) * (2 + ‖v‖) * Real.exp (-‖v‖) ≤ 32 * Real.exp (-(‖v‖ / 2)) := by
    calc (1 + ‖v‖) * (2 + ‖v‖) * Real.exp (-‖v‖)
        ≤ (32 * (1 + ‖v‖ / 4) ^ 2) * Real.exp (-‖v‖) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_nonneg _)
      _ ≤ (32 * Real.exp (‖v‖ / 2)) * Real.exp (-‖v‖) := by gcongr
      _ = 32 * (Real.exp (‖v‖ / 2) * Real.exp (-‖v‖)) := by ring
      _ = 32 * Real.exp (-(‖v‖ / 2)) := by rw [← Real.exp_add]; congr 2; ring
  have hstep2 : Real.exp (-(‖v‖ / 2)) ≤
      Real.exp (-((1 / 6 : ℝ) * |v 0|)) *
      Real.exp (-((1 / 6 : ℝ) * |v 1|)) *
      Real.exp (-((1 / 6 : ℝ) * |v 2|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [abs_coord_le_norm v 0, abs_coord_le_norm v 1, abs_coord_le_norm v 2]
  exact le_trans hstep1 (mul_le_mul_of_nonneg_left hstep2 (by norm_num))

private lemma integrable_xlogx_localMaxwellian {U : EulerState} (hU : U.IsPhysical) :
    Integrable (fun v : Vel => xlogx (localMaxwellian U v)) ∧
    Integrable (fun v : Vel => v 0 * xlogx (localMaxwellian U v)) := by
  have hρ : 0 < U.ρ := hU.1
  set θ : ℝ := U.temp
  set u : ℝ := U.bulkVel
  have hθ : 0 < θ := div_pos (sub_pos.mpr hU.2) (by positivity)
  set c : ℝ := U.ρ / (2 * Real.pi * θ) ^ ((3 : ℝ) / 2)
  have hc : 0 < c := div_pos hρ (Real.rpow_pos_of_pos (by positivity) _)
  set b : ℝ := (2 * θ)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  set a : ℝ := b / 2
  have ha : 0 < a := half_pos hb
  have hM_eq : ∀ v : Vel, localMaxwellian U v = c * Real.exp (-(b * ‖v - u • e1‖ ^ 2)) := by
    intro v
    unfold localMaxwellian
    simp only [c, b, θ, u]
    congr 2
    rw [div_eq_mul_inv]
    ring
  have hM_pos : ∀ v : Vel, 0 < localMaxwellian U v := fun v => by
    rw [hM_eq]; exact mul_pos hc (Real.exp_pos _)
  have hM_cont : Continuous (localMaxwellian U) := by
    have hfun : localMaxwellian U = fun v : Vel => c * Real.exp (-(b * ‖v - u • e1‖ ^ 2)) :=
      funext hM_eq
    rw [hfun]
    exact continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).neg)
  have hX_cont : Continuous (fun v : Vel => xlogx (localMaxwellian U v)) :=
    hM_cont.mul (hM_cont.log fun v => (hM_pos v).ne')
  have hJ_cont : Continuous (fun v : Vel => v 0 * xlogx (localMaxwellian U v)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).mul hX_cont
  set K : ℝ := ‖u • e1‖ ^ 2
  have hK : 0 ≤ K := sq_nonneg _
  set C0 : ℝ := c * Real.exp (b * K) * (|Real.log c| + 2 * b * K + 2 * b)
  have hC0 : 0 ≤ C0 := by simp only [C0]; positivity
  have h1D : Integrable (fun x : ℝ => (1 + x ^ 2) ^ 2 * Real.exp (-a * x ^ 2)) := by
    have heq : (fun x : ℝ => (1 + x ^ 2) ^ 2 * Real.exp (-a * x ^ 2)) =
        fun x : ℝ =>
          (x ^ 0 * Real.exp (-a * x ^ 2)) +
          2 * (x ^ 2 * Real.exp (-a * x ^ 2)) +
          (x ^ 4 * Real.exp (-a * x ^ 2)) := by
      ext x; ring
    rw [heq]
    exact ((integrable_pow_mul_exp_neg_mul_sq ha 0).add
      ((integrable_pow_mul_exp_neg_mul_sq ha 2).const_mul 2)).add
      (integrable_pow_mul_exp_neg_mul_sq ha 4)
  have hDom : Integrable (fun v : Vel =>
      C0 * (((1 + (v 0) ^ 2) ^ 2 * Real.exp (-a * (v 0) ^ 2)) *
            ((1 + (v 1) ^ 2) ^ 2 * Real.exp (-a * (v 1) ^ 2)) *
            ((1 + (v 2) ^ 2) ^ 2 * Real.exp (-a * (v 2) ^ 2)))) :=
    (integrable_vel_separable h1D h1D h1D).const_mul C0
  have hpt : ∀ v : Vel,
      (1 + ‖v‖ ^ 2) * |xlogx (localMaxwellian U v)| ≤
        C0 * (((1 + (v 0) ^ 2) ^ 2 * Real.exp (-a * (v 0) ^ 2)) *
              ((1 + (v 1) ^ 2) ^ 2 * Real.exp (-a * (v 1) ^ 2)) *
              ((1 + (v 2) ^ 2) ^ 2 * Real.exp (-a * (v 2) ^ 2))) := by
    intro v
    have htri1 : ‖v‖ ≤ ‖v - u • e1‖ + ‖u • e1‖ := by
      simpa only [sub_add_cancel] using norm_add_le (v - u • e1) (u • e1)
    have htri2 : ‖v - u • e1‖ ≤ ‖v‖ + ‖u • e1‖ := norm_sub_le v (u • e1)
    have hsq1 : ‖v‖ ^ 2 ≤ 2 * ‖v - u • e1‖ ^ 2 + 2 * K := by
      simp only [K]
      nlinarith [sq_nonneg (‖v - u • e1‖ - ‖u • e1‖), norm_nonneg v,
        norm_nonneg (v - u • e1), norm_nonneg (u • e1)]
    have hsq2 : ‖v - u • e1‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 + 2 * K := by
      simp only [K]
      nlinarith [sq_nonneg (‖v‖ - ‖u • e1‖), norm_nonneg v,
        norm_nonneg (v - u • e1), norm_nonneg (u • e1)]
    have hM_le : localMaxwellian U v ≤ c * Real.exp (b * K) * Real.exp (-a * ‖v‖ ^ 2) := by
      rw [hM_eq, mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ hc.le
      apply Real.exp_le_exp.mpr
      have ha2 : 2 * a = b := by simp only [a]; ring
      nlinarith
    have hlog_le : |Real.log (localMaxwellian U v)| ≤
        (|Real.log c| + 2 * b * K + 2 * b) * (1 + ‖v‖ ^ 2) := by
      rw [hM_eq, Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
      have h1 : |Real.log c + -(b * ‖v - u • e1‖ ^ 2)| ≤
          |Real.log c| + b * ‖v - u • e1‖ ^ 2 := by
        calc |Real.log c + -(b * ‖v - u • e1‖ ^ 2)|
            ≤ |Real.log c| + |-(b * ‖v - u • e1‖ ^ 2)| := abs_add_le _ _
          _ = |Real.log c| + b * ‖v - u • e1‖ ^ 2 := by
              congr 1
              rw [abs_neg, abs_of_nonneg (mul_nonneg hb.le (sq_nonneg _))]
      have h2 : |Real.log c| + b * ‖v - u • e1‖ ^ 2 ≤
          |Real.log c| + 2 * b * K + 2 * b * ‖v‖ ^ 2 := by nlinarith
      have h3 : 0 ≤ (|Real.log c| + 2 * b * K) * ‖v‖ ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      have h4 : (|Real.log c| + 2 * b * K + 2 * b) * (1 + ‖v‖ ^ 2) =
          (|Real.log c| + 2 * b * K + 2 * b * ‖v‖ ^ 2) +
          2 * b + (|Real.log c| + 2 * b * K) * ‖v‖ ^ 2 := by ring
      linarith
    have hX_le : |xlogx (localMaxwellian U v)| ≤
        C0 * (1 + ‖v‖ ^ 2) * Real.exp (-a * ‖v‖ ^ 2) := by
      unfold xlogx
      rw [abs_mul, abs_of_pos (hM_pos v)]
      calc localMaxwellian U v * |Real.log (localMaxwellian U v)|
          ≤ (c * Real.exp (b * K) * Real.exp (-a * ‖v‖ ^ 2)) *
            ((|Real.log c| + 2 * b * K + 2 * b) * (1 + ‖v‖ ^ 2)) :=
            mul_le_mul hM_le hlog_le (abs_nonneg _) (by positivity)
        _ = C0 * (1 + ‖v‖ ^ 2) * Real.exp (-a * ‖v‖ ^ 2) := by simp only [C0]; ring
    have hnorm3 : ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
    have hpoly : 1 + ‖v‖ ^ 2 ≤ (1 + (v 0) ^ 2) * (1 + (v 1) ^ 2) * (1 + (v 2) ^ 2) := by
      rw [hnorm3]
      have h01 : 0 ≤ (v 0) ^ 2 * (v 1) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h02 : 0 ≤ (v 0) ^ 2 * (v 2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h12 : 0 ≤ (v 1) ^ 2 * (v 2) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h012 : 0 ≤ (v 0) ^ 2 * (v 1) ^ 2 * (v 2) ^ 2 := mul_nonneg h01 (sq_nonneg _)
      have hexp : (1 + (v 0) ^ 2) * (1 + (v 1) ^ 2) * (1 + (v 2) ^ 2) =
          1 + (v 0) ^ 2 + (v 1) ^ 2 + (v 2) ^ 2 +
          (v 0) ^ 2 * (v 1) ^ 2 + (v 0) ^ 2 * (v 2) ^ 2 +
          (v 1) ^ 2 * (v 2) ^ 2 + (v 0) ^ 2 * (v 1) ^ 2 * (v 2) ^ 2 := by ring
      linarith
    have hpoly_sq : (1 + ‖v‖ ^ 2) ^ 2 ≤
        (1 + (v 0) ^ 2) ^ 2 * (1 + (v 1) ^ 2) ^ 2 * (1 + (v 2) ^ 2) ^ 2 := by
      have hsq := mul_le_mul hpoly hpoly (by positivity) (by positivity)
      linarith [show ((1 + (v 0) ^ 2) * (1 + (v 1) ^ 2) * (1 + (v 2) ^ 2)) *
          ((1 + (v 0) ^ 2) * (1 + (v 1) ^ 2) * (1 + (v 2) ^ 2)) =
          (1 + (v 0) ^ 2) ^ 2 * (1 + (v 1) ^ 2) ^ 2 * (1 + (v 2) ^ 2) ^ 2 by ring,
        show (1 + ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2) = (1 + ‖v‖ ^ 2) ^ 2 by ring]
    have hexp_split : Real.exp (-a * ‖v‖ ^ 2) =
        Real.exp (-a * (v 0) ^ 2) * Real.exp (-a * (v 1) ^ 2) * Real.exp (-a * (v 2) ^ 2) := by
      rw [hnorm3, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc (1 + ‖v‖ ^ 2) * |xlogx (localMaxwellian U v)|
        ≤ (1 + ‖v‖ ^ 2) * (C0 * (1 + ‖v‖ ^ 2) * Real.exp (-a * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hX_le (by positivity)
      _ = C0 * ((1 + ‖v‖ ^ 2) ^ 2 * Real.exp (-a * ‖v‖ ^ 2)) := by ring
      _ ≤ C0 * (((1 + (v 0) ^ 2) ^ 2 * (1 + (v 1) ^ 2) ^ 2 * (1 + (v 2) ^ 2) ^ 2) *
            Real.exp (-a * ‖v‖ ^ 2)) := by gcongr
      _ = C0 * (((1 + (v 0) ^ 2) ^ 2 * Real.exp (-a * (v 0) ^ 2)) *
                ((1 + (v 1) ^ 2) ^ 2 * Real.exp (-a * (v 1) ^ 2)) *
                ((1 + (v 2) ^ 2) ^ 2 * Real.exp (-a * (v 2) ^ 2))) := by
          rw [hexp_split]; ring
  constructor
  · refine hDom.mono' hX_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs]
    calc |xlogx (localMaxwellian U v)|
        ≤ (1 + ‖v‖ ^ 2) * |xlogx (localMaxwellian U v)| := by
          nlinarith [sq_nonneg ‖v‖, abs_nonneg (xlogx (localMaxwellian U v))]
      _ ≤ _ := hpt v
  · refine hDom.mono' hJ_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hv0 : |v 0| ≤ 1 + ‖v‖ ^ 2 := by
      have h1 := abs_coord_le_norm v 0
      nlinarith [sq_nonneg (‖v‖ - 1)]
    calc |v 0| * |xlogx (localMaxwellian U v)|
        ≤ (1 + ‖v‖ ^ 2) * |xlogx (localMaxwellian U v)| :=
          mul_le_mul_of_nonneg_right hv0 (abs_nonneg _)
      _ ≤ _ := hpt v

/-- **Main Theorem 1.4(i): Quantitative $L^1$ convergence of $(\mathcal{H}_1[\widehat f_1], \mathcal{J}_1[\widehat f_1])$
directly to the Euler entropy–flux pair $(\eta(U), q(U))$ from $(1 + |v|^2) L^1$ proximity and ceiling $M_0 \ge 1$.
Wired to `boltzmannH_localMaxwellian` and `boltzmannJ_localMaxwellian`. -/
theorem thm_micro_entropy_part1 {T L M0 : ℝ} (hT : 0 < T) (hL : 0 < L) (hM0 : 1 ≤ M0) :
    ∃ C > 0, ∀ (fHat : ℝ → ℝ → Vel → ℝ) (U : ℝ → ℝ → EulerState),
      Measurable (fun p : (ℝ × ℝ) × Vel => fHat p.1.1 p.1.2 p.2) →
      Measurable (fun p : (ℝ × ℝ) × Vel => localMaxwellian (U p.1.1 p.1.2) p.2) →
      (∀ t x v, 0 ≤ fHat t x v ∧ fHat t x v ≤ M0) →
      (∀ t x v, 0 ≤ localMaxwellian (U t x) v ∧ localMaxwellian (U t x) v ≤ M0) →
      (∀ t ∈ Set.Icc 0 T, ∀ x ∈ Set.Icc (-(L / 2)) (L / 2), (U t x).IsPhysical) →
      let μΩ := (volume.restrict (Set.Icc 0 T)).prod (volume.restrict (Set.Icc (-(L / 2)) (L / 2)))
      Integrable (fun p : (ℝ × ℝ) × Vel =>
        (1 + ‖p.2‖ ^ 2) * |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2|)
        (μΩ.prod volume) →
      let D := ∫ p : (ℝ × ℝ) × Vel,
        (1 + ‖p.2‖ ^ 2) * |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2|
        ∂(μΩ.prod volume)
      let σ := min (Real.exp (-1)) D
      (∫ p : ℝ × ℝ,
        (|boltzmannH (fHat p.1 p.2) - eulerEntropy (U p.1 p.2)| +
         |boltzmannJ (fHat p.1 p.2) - eulerEntropyFlux (U p.1 p.2)|) ∂μΩ) ≤
        C * (D * (1 + |Real.log D|) + T * L * σ * (1 + |Real.log σ|)) := by
  set μ1 : Measure ℝ := volume.restrict (Set.Icc 0 T)
  set μ2 : Measure ℝ := volume.restrict (Set.Icc (-(L / 2)) (L / 2))
  haveI : IsFiniteMeasure μ1 := ⟨by
    simp only [μ1, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure μ2 := ⟨by
    simp only [μ2, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  set μΩ : Measure (ℝ × ℝ) := μ1.prod μ2
  haveI : IsFiniteMeasure μΩ := ⟨by
    rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
      Measure.prod_prod]
    exact ENNReal.mul_lt_top (measure_lt_top μ1 _) (measure_lt_top μ2 _)⟩
  have hμΩ_univ : (μΩ Set.univ).toReal = T * L := by
    rw [show (Set.univ : Set (ℝ × ℝ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
      Measure.prod_prod]
    simp only [μ1, μ2, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]
    rw [show L / 2 - -(L / 2) = L by ring, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hT.le, ENNReal.toReal_ofReal hL.le]
  obtain ⟨C, hC_pos, hStab⟩ := lem_xlogx_stab μΩ hM0
  refine ⟨C, hC_pos, fun fHat U hfMeas hMMeas hfBdd hMBdd hUPhys hInt => ?_⟩
  dsimp only
  have hStab_app := hStab (fun p v => fHat p.1 p.2 v) (fun p v => localMaxwellian (U p.1 p.2) v)
    hfMeas hMMeas (fun p v => hfBdd p.1 p.2 v) (fun p v => hMBdd p.1 p.2 v) hInt
  dsimp only at hStab_app
  rw [hμΩ_univ] at hStab_app
  have hxlogx_meas : Measurable xlogx := measurable_id.mul Real.measurable_log
  have hMeasXlogX : Measurable (fun p : (ℝ × ℝ) × Vel =>
      (1 + ‖p.2‖) * |xlogx (fHat p.1.1 p.1.2 p.2) -
        xlogx (localMaxwellian (U p.1.1 p.1.2) p.2)|) :=
    (measurable_const.add (continuous_norm.measurable.comp measurable_snd)).mul
      (continuous_abs.measurable.comp ((hxlogx_meas.comp hfMeas).sub (hxlogx_meas.comp hMMeas)))
  have hIntExpProd : Integrable
      (fun p : (ℝ × ℝ) × Vel => (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖))
      (μΩ.prod volume) := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × Vel =>
        (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖)) :=
      (((continuous_const.add (continuous_norm.comp continuous_snd)).mul
        (continuous_const.add (continuous_norm.comp continuous_snd))).mul
        (Real.continuous_exp.comp (continuous_norm.comp continuous_snd).neg))
    rw [MeasureTheory.integrable_prod_iff hcont.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun _ => integrable_vel_exp_neg_norm, ?_⟩
    dsimp only
    exact integrable_const (∫ y : Vel, ‖(1 + ‖y‖) * (2 + ‖y‖) * Real.exp (-‖y‖)‖)
  have hIntXlogX : Integrable (fun p : (ℝ × ℝ) × Vel =>
      (1 + ‖p.2‖) * |xlogx (fHat p.1.1 p.1.2 p.2) -
        xlogx (localMaxwellian (U p.1.1 p.1.2) p.2)|)
      (μΩ.prod volume) := by
    have hdom : Integrable (fun p : (ℝ × ℝ) × Vel =>
        (2 * (1 + Real.log M0)) * ((1 + ‖p.2‖ ^ 2) *
          |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2|) +
        (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖)) (μΩ.prod volume) :=
      (hInt.const_mul _).add hIntExpProd
    refine hdom.mono' hMeasXlogX.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
    have hsplit := abs_xlogx_sub_le_split hM0 (Real.exp_pos (-‖p.2‖))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (norm_nonneg _)))
      (hfBdd p.1.1 p.1.2 p.2).1 (hfBdd p.1.1 p.1.2 p.2).2
      (hMBdd p.1.1 p.1.2 p.2).1 (hMBdd p.1.1 p.1.2 p.2).2
    rw [Real.log_exp, abs_neg, abs_of_nonneg (norm_nonneg p.2)] at hsplit
    have hlogM0 : 0 ≤ Real.log M0 := Real.log_nonneg hM0
    have h1 : (1 + ‖p.2‖) * (1 + ‖p.2‖ + Real.log M0) ≤
        2 * (1 + Real.log M0) * (1 + ‖p.2‖ ^ 2) := by
      have hid : 2 * (1 + Real.log M0) * (1 + ‖p.2‖ ^ 2) -
          (1 + ‖p.2‖) * (1 + ‖p.2‖ + Real.log M0) =
          (‖p.2‖ - 1) ^ 2 + Real.log M0 * (‖p.2‖ - 1) ^ 2 +
          Real.log M0 * ‖p.2‖ + Real.log M0 * ‖p.2‖ ^ 2 := by ring
      linarith [sq_nonneg (‖p.2‖ - 1), mul_nonneg hlogM0 (sq_nonneg (‖p.2‖ - 1)),
        mul_nonneg hlogM0 (norm_nonneg p.2), mul_nonneg hlogM0 (sq_nonneg ‖p.2‖)]
    calc (1 + ‖p.2‖) * |xlogx (fHat p.1.1 p.1.2 p.2) -
            xlogx (localMaxwellian (U p.1.1 p.1.2) p.2)|
        ≤ (1 + ‖p.2‖) * ((1 + ‖p.2‖ + Real.log M0) *
            |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2| +
            Real.exp (-‖p.2‖) * (2 + ‖p.2‖)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = (1 + ‖p.2‖) * (1 + ‖p.2‖ + Real.log M0) *
            |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2| +
            (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖) := by ring
      _ ≤ (2 * (1 + Real.log M0) * (1 + ‖p.2‖ ^ 2)) *
            |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2| +
            (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖) := by gcongr
      _ = 2 * (1 + Real.log M0) * ((1 + ‖p.2‖ ^ 2) *
            |fHat p.1.1 p.1.2 p.2 - localMaxwellian (U p.1.1 p.1.2) p.2|) +
            (1 + ‖p.2‖) * (2 + ‖p.2‖) * Real.exp (-‖p.2‖) := by ring
  have hProdSplit := (MeasureTheory.integrable_prod_iff hIntXlogX.aestronglyMeasurable).mp hIntXlogX
  have hSlice : ∀ᵐ p ∂μΩ, Integrable (fun v : Vel =>
      (1 + ‖v‖) * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) :=
    hProdSplit.1
  have hOuterInt : Integrable (fun p : ℝ × ℝ =>
      ∫ v : Vel, (1 + ‖v‖) * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|)
      μΩ := by
    refine hProdSplit.2.congr (Filter.Eventually.of_forall fun p => ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    exact Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
  have hMem : ∀ᵐ p ∂μΩ, p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc (-(L / 2)) (L / 2) := by
    rw [ae_iff]
    have hsub : {p : ℝ × ℝ | ¬(p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ Set.Icc (-(L / 2)) (L / 2))} ⊆
        ((Set.Icc 0 T)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.Icc (-(L / 2)) (L / 2))ᶜ) := by
      intro p hp
      by_cases h1 : p.1 ∈ Set.Icc 0 T
      · exact Or.inr ⟨trivial, fun h2 => hp ⟨h1, h2⟩⟩
      · exact Or.inl ⟨h1, trivial⟩
    refine measure_mono_null hsub (measure_union_null ?_ ?_)
    · rw [Measure.prod_prod]
      dsimp only [μ1]
      rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
        measure_empty, zero_mul]
    · rw [Measure.prod_prod]
      dsimp only [μ2]
      rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self,
        measure_empty, mul_zero]
  have hPointwise : ∀ᵐ p ∂μΩ,
      |boltzmannH (fHat p.1 p.2) - eulerEntropy (U p.1 p.2)| +
      |boltzmannJ (fHat p.1 p.2) - eulerEntropyFlux (U p.1 p.2)| ≤
        ∫ v : Vel, (1 + ‖v‖) * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| := by
    filter_upwards [hMem, hSlice] with p hp hsp
    have hPhys : (U p.1 p.2).IsPhysical := hUPhys p.1 hp.1 p.2 hp.2
    rw [← boltzmannH_localMaxwellian hPhys, ← boltzmannJ_localMaxwellian hPhys]
    obtain ⟨hIntMH, hIntMJ⟩ := integrable_xlogx_localMaxwellian hPhys
    have hf_v : Measurable (fun v : Vel => fHat p.1 p.2 v) :=
      hfMeas.comp measurable_prodMk_left
    have hM_v : Measurable (fun v : Vel => localMaxwellian (U p.1 p.2) v) :=
      hMMeas.comp measurable_prodMk_left
    have hv0_meas : Measurable (fun v : Vel => v 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
    have hDiffH_int : Integrable (fun v : Vel =>
        xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)) := by
      refine hsp.mono' ((hxlogx_meas.comp hf_v).sub (hxlogx_meas.comp hM_v)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs]
      have h1 : (1 : ℝ) ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hDiffJ_int : Integrable (fun v : Vel =>
        v 0 * (xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v))) := by
      refine hsp.mono'
        (hv0_meas.mul ((hxlogx_meas.comp hf_v).sub (hxlogx_meas.comp hM_v))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      have h1 : |v 0| ≤ 1 + ‖v‖ := le_trans (abs_coord_le_norm v 0) (by linarith [norm_nonneg v])
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hfH_int : Integrable (fun v : Vel => xlogx (fHat p.1 p.2 v)) := by
      have heq : (fun v : Vel => xlogx (fHat p.1 p.2 v)) =
          fun v : Vel => (xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)) +
            xlogx (localMaxwellian (U p.1 p.2) v) := by
        ext v; ring
      rw [heq]
      exact hDiffH_int.add hIntMH
    have hfJ_int : Integrable (fun v : Vel => v 0 * xlogx (fHat p.1 p.2 v)) := by
      have heq : (fun v : Vel => v 0 * xlogx (fHat p.1 p.2 v)) =
          fun v : Vel => v 0 * (xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)) +
            v 0 * xlogx (localMaxwellian (U p.1 p.2) v) := by
        ext v; ring
      rw [heq]
      exact hDiffJ_int.add hIntMJ
    have hAbs_int : Integrable (fun v : Vel =>
        |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) := hDiffH_int.abs
    have hNormAbs_int : Integrable (fun v : Vel =>
        ‖v‖ * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) := by
      refine hsp.mono' (continuous_norm.measurable.mul
        (continuous_abs.measurable.comp
          ((hxlogx_meas.comp hf_v).sub (hxlogx_meas.comp hM_v)))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_right (by linarith [norm_nonneg v]) (abs_nonneg _)
    have hH_le : |boltzmannH (fHat p.1 p.2) - boltzmannH (localMaxwellian (U p.1 p.2))| ≤
        ∫ v : Vel, |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| := by
      unfold boltzmannH
      rw [← integral_sub hfH_int hIntMH]
      exact MeasureTheory.abs_integral_le_integral_abs
    have hJ_le : |boltzmannJ (fHat p.1 p.2) - boltzmannJ (localMaxwellian (U p.1 p.2))| ≤
        ∫ v : Vel, ‖v‖ * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| := by
      unfold boltzmannJ
      rw [← integral_sub hfJ_int hIntMJ]
      calc |∫ v : Vel, (v 0 * xlogx (fHat p.1 p.2 v) -
              v 0 * xlogx (localMaxwellian (U p.1 p.2) v))|
          ≤ ∫ v : Vel, |v 0 * xlogx (fHat p.1 p.2 v) -
              v 0 * xlogx (localMaxwellian (U p.1 p.2) v)| :=
            MeasureTheory.abs_integral_le_integral_abs
        _ ≤ ∫ v : Vel, ‖v‖ * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| := by
            refine integral_mono ?_ hNormAbs_int fun v => ?_
            · have heq : (fun v : Vel => |v 0 * xlogx (fHat p.1 p.2 v) -
                  v 0 * xlogx (localMaxwellian (U p.1 p.2) v)|) =
                  fun v : Vel => |v 0 * (xlogx (fHat p.1 p.2 v) -
                    xlogx (localMaxwellian (U p.1 p.2) v))| := by
                ext v; congr 1; ring
              rw [heq]; exact hDiffJ_int.abs
            · rw [show v 0 * xlogx (fHat p.1 p.2 v) -
                v 0 * xlogx (localMaxwellian (U p.1 p.2) v) =
                v 0 * (xlogx (fHat p.1 p.2 v) -
                  xlogx (localMaxwellian (U p.1 p.2) v)) by ring, abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_coord_le_norm v 0) (abs_nonneg _)
    calc |boltzmannH (fHat p.1 p.2) - boltzmannH (localMaxwellian (U p.1 p.2))| +
          |boltzmannJ (fHat p.1 p.2) - boltzmannJ (localMaxwellian (U p.1 p.2))|
        ≤ (∫ v : Vel, |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) +
          (∫ v : Vel, ‖v‖ * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) :=
          add_le_add hH_le hJ_le
      _ = ∫ v : Vel, (|xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| +
            ‖v‖ * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) :=
          (integral_add hAbs_int hNormAbs_int).symm
      _ = ∫ v : Vel, (1 + ‖v‖) *
            |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)| := by
          congr 1; ext v; ring
  have hfH_sm : StronglyMeasurable (fun p : ℝ × ℝ => boltzmannH (fHat p.1 p.2)) := by
    have h : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (v : Vel) =>
        xlogx (fHat p.1 p.2 v)) := (hxlogx_meas.comp hfMeas).stronglyMeasurable
    exact h.integral_prod_right
  have hMH_sm : StronglyMeasurable (fun p : ℝ × ℝ => boltzmannH (localMaxwellian (U p.1 p.2))) := by
    have h : StronglyMeasurable (Function.uncurry fun (p : ℝ × ℝ) (v : Vel) =>
        xlogx (localMaxwellian (U p.1 p.2) v)) := (hxlogx_meas.comp hMMeas).stronglyMeasurable
    exact h.integral_prod_right
  have hv0_snd : Measurable (fun p : (ℝ × ℝ) × Vel => p.2 0) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable.comp measurable_snd
  have hfJ_sm : StronglyMeasurable (fun p : ℝ × ℝ => boltzmannJ (fHat p.1 p.2)) :=
    (hv0_snd.mul (hxlogx_meas.comp hfMeas)).stronglyMeasurable.integral_prod_right
  have hMJ_sm : StronglyMeasurable (fun p : ℝ × ℝ => boltzmannJ (localMaxwellian (U p.1 p.2))) :=
    (hv0_snd.mul (hxlogx_meas.comp hMMeas)).stronglyMeasurable.integral_prod_right
  have hLHS_sm : StronglyMeasurable (fun p : ℝ × ℝ =>
      |boltzmannH (fHat p.1 p.2) - boltzmannH (localMaxwellian (U p.1 p.2))| +
      |boltzmannJ (fHat p.1 p.2) - boltzmannJ (localMaxwellian (U p.1 p.2))|) :=
    (continuous_abs.comp_stronglyMeasurable (hfH_sm.sub hMH_sm)).add
      (continuous_abs.comp_stronglyMeasurable (hfJ_sm.sub hMJ_sm))
  have hLHS_eq : (fun p : ℝ × ℝ =>
      |boltzmannH (fHat p.1 p.2) - boltzmannH (localMaxwellian (U p.1 p.2))| +
      |boltzmannJ (fHat p.1 p.2) - boltzmannJ (localMaxwellian (U p.1 p.2))|) =ᵐ[μΩ]
      fun p : ℝ × ℝ =>
        |boltzmannH (fHat p.1 p.2) - eulerEntropy (U p.1 p.2)| +
        |boltzmannJ (fHat p.1 p.2) - eulerEntropyFlux (U p.1 p.2)| := by
    filter_upwards [hMem] with p hp
    have hPhys : (U p.1 p.2).IsPhysical := hUPhys p.1 hp.1 p.2 hp.2
    rw [boltzmannH_localMaxwellian hPhys, boltzmannJ_localMaxwellian hPhys]
  have hLHS_int : Integrable (fun p : ℝ × ℝ =>
      |boltzmannH (fHat p.1 p.2) - eulerEntropy (U p.1 p.2)| +
      |boltzmannJ (fHat p.1 p.2) - eulerEntropyFlux (U p.1 p.2)|) μΩ := by
    refine hOuterInt.mono' (hLHS_sm.aestronglyMeasurable.congr hLHS_eq) ?_
    filter_upwards [hPointwise] with p hp
    rw [Real.norm_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
    exact hp
  refine le_trans ?_ hStab_app
  calc (∫ p : ℝ × ℝ,
        (|boltzmannH (fHat p.1 p.2) - eulerEntropy (U p.1 p.2)| +
         |boltzmannJ (fHat p.1 p.2) - eulerEntropyFlux (U p.1 p.2)|) ∂μΩ)
      ≤ ∫ p : ℝ × ℝ, (∫ v : Vel,
          (1 + ‖v‖) * |xlogx (fHat p.1 p.2 v) - xlogx (localMaxwellian (U p.1 p.2) v)|) ∂μΩ :=
        integral_mono_ae hLHS_int hOuterInt hPointwise
    _ = ∫ p : (ℝ × ℝ) × Vel,
          (1 + ‖p.2‖) * |xlogx (fHat p.1.1 p.1.2 p.2) -
            xlogx (localMaxwellian (U p.1.1 p.1.2) p.2)| ∂(μΩ.prod volume) :=
        (MeasureTheory.integral_prod _ hIntXlogX).symm

private lemma micro_surface_finite : IsFiniteMeasure (sphereSurfaceMeasure 3) := by
  first
  | infer_instance
  | unfold sphereSurfaceMeasure
    infer_instance

private lemma micro_surface_unit :
    ∀ᵐ σ : Vel ∂(sphereSurfaceMeasure 3), ‖σ‖ = 1 := by
  exact ae_norm_eq_one_sphereSurfaceMeasure (d := 3)

private lemma micro_prod_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (hm : MeasurableSet {z | P z})
    (h : (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, P (x, y)) ∨ (∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y))) :
    ∀ᵐ z ∂μ.prod ν, P z := by
  let f : α × β → ℝ≥0∞ := {z | P z}ᶜ.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hm.compl
  have hz : (∫⁻ z, f z ∂μ.prod ν) = 0 := by
    rcases h with h | h
    · rw [lintegral_prod f hf.aemeasurable]
      calc
        _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [h] with x hx
          calc
            _ = ∫⁻ _y, (0 : ℝ≥0∞) ∂ν := by
              apply lintegral_congr_ae
              filter_upwards [hx] with y hy
              simp [f, hy]
            _ = 0 := by simp
        _ = 0 := by simp
    · rw [lintegral_prod_symm f hf.aemeasurable]
      calc
        _ = ∫⁻ _y, (0 : ℝ≥0∞) ∂ν := by
          apply lintegral_congr_ae
          filter_upwards [h] with y hy
          calc
            _ = ∫⁻ _x, (0 : ℝ≥0∞) ∂μ := by
              apply lintegral_congr_ae
              filter_upwards [hy] with x hx
              simp [f, hx]
            _ = 0 := by simp
        _ = 0 := by simp
  filter_upwards [(lintegral_eq_zero_iff hf).mp hz] with z hz'
  by_contra hn
  simp [f, hn] at hz'

private lemma micro_translate_ae {P : Vel → Prop} (h : ∀ᵐ v : Vel, P v) (a : Vel) :
    ∀ᵐ v : Vel, P (v + a) := by
  rw [ae_iff] at h ⊢
  change volume ((fun v : Vel => v + a) ⁻¹' {v | ¬ P v}) = 0
  rw [MeasureTheory.measure_preimage_add_right, h]

private lemma micro_collision_ae {P : Vel → Prop} (h : ∀ᵐ v : Vel, P v) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ : Vel ∂(sphereSurfaceMeasure 3),
      ‖σ‖ = 1 ∧ P v ∧ P w ∧ P (elasticPostVel v w σ) ∧
        P (elasticPostVelStar v w σ) := by
  letI := micro_surface_finite
  let N := toMeasurable volume {v : Vel | ¬ P v}
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : volume N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp h
  have hn : ∀ᵐ v : Vel, v ∉ N := by
    simpa only [ae_iff, not_not, Set.setOf_mem_eq] using hN
  have hgood : ∀ v : Vel, v ∉ N → P v := by
    intro v hv
    by_contra hp
    exact hv (subset_toMeasurable volume {v : Vel | ¬ P v} hp)
  have hfixed (σ : Vel) : ∀ᵐ p ∂(volume.prod volume : Measure (Vel × Vel)),
      elasticPostVel p.1 p.2 σ ∉ N ∧ elasticPostVelStar p.1 p.2 σ ∉ N := by
    have hdiff : ∀ᵐ p ∂(volume.prod volume : Measure (Vel × Vel)),
        elasticPostVel p.1 (p.1 + p.2) σ ∉ N ∧
        elasticPostVelStar p.1 (p.1 + p.2) σ ∉ N := by
      refine micro_prod_ae ?_ (Or.inr (Eventually.of_forall fun d => ?_))
      · exact (hNm.compl.preimage (show Measurable (fun p : Vel × Vel =>
            elasticPostVel p.1 (p.1 + p.2) σ) by unfold elasticPostVel; fun_prop)).inter
          (hNm.compl.preimage (show Measurable (fun p : Vel × Vel =>
            elasticPostVelStar p.1 (p.1 + p.2) σ) by unfold elasticPostVelStar; fun_prop))
      · filter_upwards [micro_translate_ae hn (elasticPostVel 0 d σ),
          micro_translate_ae hn (elasticPostVelStar 0 d σ)] with v hv hw
        have hd : v - (v + d) = (0 : Vel) - d := by abel
        have he : elasticPostVel v (v + d) σ = v + elasticPostVel 0 d σ := by
          unfold elasticPostVel
          rw [hd]
          abel
        have he' : elasticPostVelStar v (v + d) σ = v + elasticPostVelStar 0 d σ := by
          unfold elasticPostVelStar
          rw [hd]
          abel
        exact ⟨he.symm ▸ hv, he'.symm ▸ hw⟩
    refine micro_prod_ae ?_ (Or.inl ?_)
    · exact (hNm.compl.preimage (show Measurable (fun p : Vel × Vel =>
          elasticPostVel p.1 p.2 σ) by unfold elasticPostVel; fun_prop)).inter
        (hNm.compl.preimage (show Measurable (fun p : Vel × Vel =>
          elasticPostVelStar p.1 p.2 σ) by unfold elasticPostVelStar; fun_prop))
    · filter_upwards [Measure.ae_ae_of_ae_prod hdiff] with v hv
      filter_upwards [micro_translate_ae hv (-v)] with w hw
      have he : v + (w + -v) = w := by abel
      simpa only [he] using hw
  have hall : ∀ᵐ p ∂((volume.prod volume : Measure (Vel × Vel)).prod
      (sphereSurfaceMeasure 3)),
      elasticPostVel p.1.1 p.1.2 p.2 ∉ N ∧ elasticPostVelStar p.1.1 p.1.2 p.2 ∉ N := by
    refine micro_prod_ae ?_ (Or.inr (Eventually.of_forall hfixed))
    exact (hNm.compl.preimage (show Measurable (fun p : (Vel × Vel) × Vel =>
        elasticPostVel p.1.1 p.1.2 p.2) by unfold elasticPostVel; fun_prop)).inter
      (hNm.compl.preimage (show Measurable (fun p : (Vel × Vel) × Vel =>
        elasticPostVelStar p.1.1 p.1.2 p.2) by unfold elasticPostVelStar; fun_prop))
  filter_upwards [h, Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hall)] with v hv hv'
  filter_upwards [h, hv'] with w hw hw'
  filter_upwards [micro_surface_unit, hw'] with σ hσ hσ'
  exact ⟨hσ, hv, hw, hgood _ hσ'.1, hgood _ hσ'.2⟩

private lemma micro_reg_congr {f g : Vel → ℝ} (h : f =ᵐ[volume] g) (R l : ℝ) :
    regCollisionDissipation R l f = regCollisionDissipation R l g := by
  unfold regCollisionDissipation
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (micro_collision_ae (P := fun v => f v = g v) h)]
    with v hv
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hv] with w hw
  apply integral_congr_ae
  filter_upwards [hw] with σ hσ
  rcases hσ with ⟨_, hv', hw', hp, hp'⟩
  rw [hv', hw', hp, hp']

private def MicroEstimate (δ d r e : ℝ) (i : ℝ≥0∞) : Prop :=
  i = ENNReal.ofReal e ∧ 0 ≤ e ∧ e ≤ d ∧ |r - e| ≤ δ * d

private lemma micro_integrate {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} {d r e : α → ℝ} {i : α → ℝ≥0∞}
    (hd : Integrable d μ) (hr : Measurable r) (he : Measurable e)
    (h : ∀ᵐ x ∂μ, MicroEstimate δ (d x) (r x) (e x) (i x)) :
    MicroEstimate δ (∫ x, d x ∂μ) (∫ x, r x ∂μ) (∫ x, e x ∂μ)
      (∫⁻ x, i x ∂μ) := by
  have hn : ∀ᵐ x ∂μ, 0 ≤ e x := h.mono fun _ hx => hx.2.1
  have hei : Integrable e μ := by
    refine hd.mono' he.aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_of_nonneg hx.2.1]
    exact hx.2.2.1
  have hdi : Integrable (fun x => r x - e x) μ := by
    refine (hd.const_mul δ).mono' (hr.sub he).aestronglyMeasurable ?_
    filter_upwards [h] with x hx
    rw [Real.norm_eq_abs]
    exact hx.2.2.2
  have hri : Integrable r μ := by
    refine (hdi.add hei).congr (Eventually.of_forall fun x => ?_)
    exact sub_add_cancel _ _
  refine ⟨?_, integral_nonneg_of_ae hn, integral_mono_ae hei hd
    (h.mono fun _ hx => hx.2.2.1), ?_⟩
  · rw [ofReal_integral_eq_lintegral_ofReal hei hn]
    exact lintegral_congr_ae (h.mono fun _ hx => hx.1)
  · rw [← integral_sub hri hei, ← integral_const_mul]
    exact le_trans MeasureTheory.abs_integral_le_integral_abs
      (integral_mono_ae hdi.abs (hd.const_mul δ) (h.mono fun _ hx => hx.2.2.2))

private noncomputable def microH (c C M : ℝ) : ℝ :=
  |Real.log (M ^ 2)| + |Real.log (c ^ 2)| + C + 1 / c ^ 2

private noncomputable def microK (q c C M : ℝ) : ℝ :=
  2 * M ^ 2 * microH c C M * (1 + 8 / q) ^ 2

private noncomputable def microG (q : ℝ) (v : Vel) : ℝ :=
  Real.exp (-(q / 4 * ‖v‖ ^ 2))

private lemma microG_int {q : ℝ} (hq : 0 < q) : Integrable (microG q) := by
  have hi : Integrable (fun x : ℝ => Real.exp (-(q / 4) * x ^ 2)) := by
    simpa only [pow_zero, one_mul] using
      integrable_pow_mul_exp_neg_mul_sq (show 0 < q / 4 by positivity) 0
  refine (integrable_vel_separable hi hi hi).congr (Eventually.of_forall fun v => ?_)
  unfold microG
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs, ← Real.exp_add]
  congr 1
  ring

private lemma micro_floor_log {a c C q ε E R : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hq : 0 < q) (hε : 0 < ε) (hε1 : ε < 1)
    (hR : R ^ 2 = 4 / q * |Real.log ε|) (hE : E ≤ 2 * R ^ 2)
    (ha : c ^ 2 * Real.exp (-(C * E)) ≤ a) :
    0 ≤ Real.log (a + ε ^ (8 * C / q + 2)) - Real.log a ∧
    Real.log (a + ε ^ (8 * C / q + 2)) - Real.log a ≤ ε ^ 2 / c ^ 2 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hl : 0 < ε ^ (8 * C / q + 2) := Real.rpow_pos_of_pos hε _
  have hlow : c ^ 2 * ε ^ (8 * C / q) ≤ a := by
    refine le_trans ?_ ha
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [Real.rpow_def_of_pos hε]
    apply Real.exp_le_exp.mpr
    rw [hR, abs_of_neg (Real.log_neg hε hε1)] at hE
    calc
      Real.log ε * (8 * C / q) = -(C * (2 * (4 / q * -Real.log ε))) := by ring
      _ ≤ -(C * E) := neg_le_neg (mul_le_mul_of_nonneg_left hE hC.le)
  refine ⟨sub_nonneg.mpr (Real.log_le_log ha0 (le_add_of_nonneg_right hl.le)), ?_⟩
  rw [← Real.log_div (add_pos ha0 hl).ne' ha0.ne']
  refine le_trans (Real.log_le_sub_one_of_pos (div_pos (add_pos ha0 hl) ha0)) ?_
  rw [add_div, div_self ha0.ne', add_sub_cancel_left]
  rw [div_le_div_iff₀ ha0 (by positivity), Real.rpow_add hε]
  have htwo : ε ^ (2 : ℝ) = ε ^ (2 : ℕ) := by norm_cast
  rw [htwo]
  calc
    ε ^ (8 * C / q) * ε ^ 2 * c ^ 2 = ε ^ 2 * (c ^ 2 * ε ^ (8 * C / q)) := by ring
    _ ≤ ε ^ 2 * a := mul_le_mul_of_nonneg_left hlow (sq_nonneg _)

private lemma micro_scalar {q c C M ε E R B a b : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hε : 0 < ε) (hε1 : ε < 1) (hR : R ^ 2 = 4 / q * |Real.log ε|)
    (hE : 0 ≤ E) (hB : 0 ≤ B) (hB' : B ≤ 2 * (1 + E))
    (ha : c ^ 2 * Real.exp (-(C * E)) ≤ a)
    (hb : c ^ 2 * Real.exp (-(C * E)) ≤ b)
    (ha' : a ≤ M ^ 2 * Real.exp (-(q * E)))
    (hb' : b ≤ M ^ 2 * Real.exp (-(q * E)))
    (inside : Prop) [Decidable inside]
    (hin : inside → E ≤ 2 * R ^ 2) (hout : ¬inside → R ^ 2 ≤ E) :
    MicroEstimate (ε ^ 2) (microK q c C M * Real.exp (-(q / 4 * E)))
      (if inside then B * phiLambda (ε ^ (8 * C / q + 2)) a b else 0)
      (B * phiLambda 0 a b) (ENNReal.ofReal B * phiZero a b) := by
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) hb
  have hH : 0 ≤ microH c C M := by unfold microH; positivity
  have hH' : 1 / c ^ 2 ≤ microH c C M := by
    unfold microH
    exact le_add_of_nonneg_left (by positivity)
  have hdiff : |a - b| ≤ M ^ 2 * Real.exp (-(q * E)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hlog (x : ℝ) (hx : c ^ 2 * Real.exp (-(C * E)) ≤ x)
      (hx' : x ≤ M ^ 2 * Real.exp (-(q * E))) :
      Real.log (c ^ 2) - C * E ≤ Real.log x ∧ Real.log x ≤ Real.log (M ^ 2) := by
    constructor
    · have ht := Real.log_le_log (show 0 < c ^ 2 * Real.exp (-(C * E)) by positivity) hx
      rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
        ← sub_eq_add_neg] at ht
    · apply Real.log_le_log (lt_of_lt_of_le (by positivity) hx)
      exact hx'.trans (mul_le_of_le_one_right (sq_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le hE))))
  obtain ⟨hal, hau⟩ := hlog a ha ha'
  obtain ⟨hbl, hbu⟩ := hlog b hb hb'
  have hlogab : |Real.log (a / b)| ≤ microH c C M * (1 + E) := by
    rw [Real.log_div ha0.ne' hb0.ne']
    have haux : Real.log (M ^ 2) - (Real.log (c ^ 2) - C * E) ≤
        microH c C M * (1 + E) := by
      have hCE : C ≤ microH c C M := by
        unfold microH
        linarith [abs_nonneg (Real.log (M ^ 2)), abs_nonneg (Real.log (c ^ 2)),
          show 0 ≤ 1 / c ^ 2 by positivity]
      have hbase : Real.log (M ^ 2) - Real.log (c ^ 2) ≤ microH c C M := by
        unfold microH
        linarith [le_abs_self (Real.log (M ^ 2)), neg_le_abs (Real.log (c ^ 2)),
          show 0 ≤ 1 / c ^ 2 by positivity]
      linarith [mul_le_mul_of_nonneg_right hCE hE]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hphi : 0 ≤ phiLambda 0 a b := by
    simp only [phiLambda, add_zero, Real.log_div ha0.ne' hb0.ne']
    rcases le_total a b with hab | hba
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hab)
        (sub_nonpos.mpr (Real.log_le_log ha0 hab))
    · exact mul_nonneg (sub_nonneg.mpr hba) (sub_nonneg.mpr (Real.log_le_log hb0 hba))
  have hpoly : (1 + E) ^ 2 ≤ (1 + 8 / q) ^ 2 * Real.exp (q / 4 * E) := by
    have hlin : 1 + E ≤ (1 + 8 / q) * Real.exp (q / 8 * E) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by positivity))
      have he : 8 / q * (q / 8 * E) = E := by field_simp
      have h1 : 0 ≤ q / 8 * E := by positivity
      have h2 : 0 ≤ 8 / q := by positivity
      linarith
    have hs := mul_le_mul hlin hlin (by positivity) (by positivity)
    rw [mul_mul_mul_comm (1 + 8 / q) _ (1 + 8 / q),
      ← Real.exp_add, show q / 8 * E + q / 8 * E = q / 4 * E by ring] at hs
    simpa only [sq] using hs
  have hdom (t z : ℝ) (ht : 0 ≤ t)
      (hz : Real.exp (-(q * E)) * |z| ≤
        t * (Real.exp (-(q / 2 * E)) * (microH c C M * (1 + E)))) :
      |B * ((a - b) * z)| ≤ t * (microK q c C M * Real.exp (-(q / 4 * E))) := by
    rw [abs_mul, abs_of_nonneg hB, abs_mul]
    calc
      _ ≤ (2 * (1 + E)) * ((M ^ 2 * Real.exp (-(q * E))) * |z|) :=
        mul_le_mul hB' (mul_le_mul_of_nonneg_right hdiff (abs_nonneg _))
          (by positivity) (by positivity)
      _ = 2 * (1 + E) * M ^ 2 * (Real.exp (-(q * E)) * |z|) := by ring
      _ ≤ 2 * (1 + E) * M ^ 2 *
          (t * (Real.exp (-(q / 2 * E)) * (microH c C M * (1 + E)))) :=
        mul_le_mul_of_nonneg_left hz (by positivity)
      _ = t * (2 * M ^ 2 * microH c C M) * (1 + E) ^ 2 *
          Real.exp (-(q / 2 * E)) := by ring
      _ ≤ t * (2 * M ^ 2 * microH c C M) *
          ((1 + 8 / q) ^ 2 * Real.exp (q / 4 * E)) * Real.exp (-(q / 2 * E)) := by
        gcongr
      _ = t * (microK q c C M * Real.exp (-(q / 4 * E))) := by
        have he : Real.exp (q / 4 * E) * Real.exp (-(q / 2 * E)) =
            Real.exp (-(q / 4 * E)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        unfold microK
        rw [← he]
        ring
  have hexp : Real.exp (-(q * E)) ≤ Real.exp (-(q / 2 * E)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hplain : |B * phiLambda 0 a b| ≤ microK q c C M * Real.exp (-(q / 4 * E)) := by
    have hd := hdom 1 (Real.log (a / b)) (by norm_num)
      (by rw [one_mul]; exact mul_le_mul hexp hlogab (abs_nonneg _) (Real.exp_nonneg _))
    simpa only [one_mul, phiLambda, add_zero] using hd
  refine ⟨?_, mul_nonneg hB hphi, (le_abs_self _).trans hplain, ?_⟩
  · rw [ENNReal.ofReal_mul hB]
    simp [phiZero, phiLambda, ha0.ne', hb0.ne']
  · by_cases hi : inside
    · rw [if_pos hi]
      let l := ε ^ (8 * C / q + 2)
      have hl : 0 < l := Real.rpow_pos_of_pos hε _
      obtain ⟨ha1, ha2⟩ := micro_floor_log hc hC hq hε hε1 hR (hin hi) ha
      obtain ⟨hb1, hb2⟩ := micro_floor_log hc hC hq hε hε1 hR (hin hi) hb
      have hfl : |Real.log ((a + l) / (b + l)) - Real.log (a / b)| ≤ ε ^ 2 / c ^ 2 := by
        rw [Real.log_div (add_pos ha0 hl).ne' (add_pos hb0 hl).ne',
          Real.log_div ha0.ne' hb0.ne']
        unfold l
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hfl' : |Real.log ((a + l) / (b + l)) - Real.log (a / b)| ≤
          ε ^ 2 * (microH c C M * (1 + E)) := by
        refine hfl.trans ?_
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (hH'.trans (le_mul_of_one_le_right hH (by linarith))) (sq_nonneg _)
      simp only [phiLambda, add_zero, ← mul_sub]
      apply hdom (ε ^ 2) _ (sq_nonneg _)
      calc
        _ ≤ Real.exp (-(q / 2 * E)) * (ε ^ 2 * (microH c C M * (1 + E))) :=
          mul_le_mul hexp hfl' (abs_nonneg _) (Real.exp_nonneg _)
        _ = _ := by ring
    · rw [if_neg hi, zero_sub, abs_neg]
      have htail : Real.exp (-(q * E)) ≤ ε ^ 2 * Real.exp (-(q / 2 * E)) := by
        have ht := mul_le_mul_of_nonneg_left (hout hi) hq.le
        rw [hR, abs_of_neg (Real.log_neg hε hε1)] at ht
        have he : q * (4 / q * -Real.log ε) = -4 * Real.log ε := by
          field_simp
          <;> ring
        rw [he] at ht
        have he2 : ε ^ 2 = Real.exp (2 * Real.log ε) := by
          rw [two_mul, Real.exp_add, Real.exp_log hε, sq]
        rw [he2, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      simp only [phiLambda, add_zero]
      apply hdom (ε ^ 2) _ (sq_nonneg _)
      calc
        _ ≤ (ε ^ 2 * Real.exp (-(q / 2 * E))) * (microH c C M * (1 + E)) :=
          mul_le_mul htail hlogab (abs_nonneg _) (by positivity)
        _ = _ := by ring

private noncomputable def microKernel (f : Vel → ℝ) (l : ℝ) (v w σ : Vel) : ℝ :=
  |inner ℝ (v - w) σ| * phiLambda l
    (f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)) (f v * f w)

private noncomputable def microCut (f : Vel → ℝ) (R l : ℝ) (v w σ : Vel) : ℝ :=
  if v ∈ Metric.closedBall (0 : Vel) R ∧ w ∈ Metric.closedBall (0 : Vel) R
  then microKernel f l v w σ else 0

private lemma microKernel_meas {f : Vel → ℝ} (hf : Measurable f) (l : ℝ) :
    Measurable (fun p : (Vel × Vel) × Vel => microKernel f l p.1.1 p.1.2 p.2) := by
  have hp : Measurable (fun p : (Vel × Vel) × Vel =>
      f (elasticPostVel p.1.1 p.1.2 p.2)) :=
    hf.comp (by unfold elasticPostVel; fun_prop)
  have hp' : Measurable (fun p : (Vel × Vel) × Vel =>
      f (elasticPostVelStar p.1.1 p.1.2 p.2)) :=
    hf.comp (by unfold elasticPostVelStar; fun_prop)
  have ha := hp.mul hp'
  have hb : Measurable (fun p : (Vel × Vel) × Vel => f p.1.1 * f p.1.2) :=
    (hf.comp (measurable_fst.comp measurable_fst)).mul
      (hf.comp (measurable_snd.comp measurable_fst))
  have hB : Measurable (fun p : (Vel × Vel) × Vel =>
      |inner ℝ (p.1.1 - p.1.2) p.2|) := by fun_prop
  exact hB.mul ((ha.sub hb).mul (Real.measurable_log.comp
    ((ha.add measurable_const).div (hb.add measurable_const))))

private lemma microCut_meas {f : Vel → ℝ} (hf : Measurable f) (R l : ℝ) :
    Measurable (fun p : (Vel × Vel) × Vel => microCut f R l p.1.1 p.1.2 p.2) := by
  have hs : MeasurableSet {p : (Vel × Vel) × Vel |
      p.1.1 ∈ Metric.closedBall (0 : Vel) R ∧ p.1.2 ∈ Metric.closedBall (0 : Vel) R} :=
    (measurableSet_closedBall.preimage (measurable_fst.comp measurable_fst)).inter
      (measurableSet_closedBall.preimage (measurable_snd.comp measurable_fst))
  exact Measurable.ite hs (microKernel_meas hf l) measurable_const

private lemma micro_reg_eq (f : Vel → ℝ) (R l : ℝ) :
    regCollisionDissipation R l f =
      (1 / 8 : ℝ) * ∫ v : Vel, ∫ w : Vel, ∫ σ : Vel,
        microCut f R l v w σ ∂(sphereSurfaceMeasure 3) := by
  unfold regCollisionDissipation
  congr 1
  rw [← integral_indicator measurableSet_closedBall]
  apply integral_congr_ae
  filter_upwards with v
  by_cases hv : v ∈ Metric.closedBall (0 : Vel) R
  · rw [Set.indicator_of_mem hv, ← integral_indicator measurableSet_closedBall]
    apply integral_congr_ae
    filter_upwards with w
    by_cases hw : w ∈ Metric.closedBall (0 : Vel) R
    · rw [Set.indicator_of_mem hw]
      simp only [microCut, hv, hw, and_self, if_true, microKernel]
    · rw [Set.indicator_of_notMem hw]
      simp [microCut, hw]
  · rw [Set.indicator_of_notMem hv]
    simp [microCut, hv]

private lemma micro_energy (v w σ : Vel) (hσ : ‖σ‖ = 1) :
    ‖elasticPostVel v w σ‖ ^ 2 + ‖elasticPostVelStar v w σ‖ ^ 2 =
      ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  have h := weightQ_mul_elasticPostVel 1 0 v w hσ
  simp only [weightQ, zero_smul, sub_zero, one_mul, ← Real.exp_add] at h
  exact Real.exp_injective h

private lemma micro_gauss_pair {f : Vel → ℝ} {q c C M : ℝ} (hc : 0 < c)
    (hM : 0 < M) {v w : Vel}
    (hv : c * Real.exp (-(C * ‖v‖ ^ 2)) ≤ f v ∧
      f v ≤ M * Real.exp (-(q * ‖v‖ ^ 2)))
    (hw : c * Real.exp (-(C * ‖w‖ ^ 2)) ≤ f w ∧
      f w ≤ M * Real.exp (-(q * ‖w‖ ^ 2))) :
    c ^ 2 * Real.exp (-(C * (‖v‖ ^ 2 + ‖w‖ ^ 2))) ≤ f v * f w ∧
    f v * f w ≤ M ^ 2 * Real.exp (-(q * (‖v‖ ^ 2 + ‖w‖ ^ 2))) := by
  have hv0 : 0 ≤ f v := le_trans (by positivity) hv.1
  have hw0 : 0 ≤ f w := le_trans (by positivity) hw.1
  constructor
  · refine le_trans ?_ (mul_le_mul hv.1 hw.1 (by positivity) hv0)
    rw [mul_mul_mul_comm c _ c, ← Real.exp_add, mul_add, neg_add, sq]
  · refine le_trans (mul_le_mul hv.2 hw.2 hw0 (by positivity)) ?_
    rw [mul_mul_mul_comm M _ M, ← Real.exp_add, mul_add, neg_add, sq M]

private lemma micro_pointwise {q c C M ε R : ℝ} {f : Vel → ℝ}
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M)
    (hε : 0 < ε) (hε1 : ε < 1) (hR0 : 0 < R)
    (hR : R ^ 2 = 4 / q * |Real.log ε|)
    (hf : ∀ᵐ v : Vel, c * Real.exp (-(C * ‖v‖ ^ 2)) ≤ f v ∧
      f v ≤ M * Real.exp (-(q * ‖v‖ ^ 2))) :
    ∀ᵐ v : Vel, ∀ᵐ w : Vel, ∀ᵐ σ : Vel ∂(sphereSurfaceMeasure 3),
      MicroEstimate (ε ^ 2) (microK q c C M * microG q v * microG q w)
        (microCut f R (ε ^ (8 * C / q + 2)) v w σ) (microKernel f 0 v w σ)
        (ENNReal.ofReal |inner ℝ (v - w) σ| *
          phiZero (f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)) (f v * f w)) := by
  filter_upwards [micro_collision_ae hf] with v hv
  filter_upwards [hv] with w hw
  filter_upwards [hw] with σ hσ
  rcases hσ with ⟨hu, h₁, h₂, h₃, h₄⟩
  obtain ⟨ha, ha'⟩ := micro_gauss_pair hc hM h₃ h₄
  obtain ⟨hb, hb'⟩ := micro_gauss_pair hc hM h₁ h₂
  rw [micro_energy v w σ hu] at ha ha'
  have hB : |inner ℝ (v - w) σ| ≤ 2 * (1 + (‖v‖ ^ 2 + ‖w‖ ^ 2)) := by
    calc
      _ ≤ ‖v - w‖ * ‖σ‖ := abs_real_inner_le_norm _ _
      _ = ‖v - w‖ := by rw [hu, mul_one]
      _ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ _ := by nlinarith [sq_nonneg (‖v‖ - 1), sq_nonneg (‖w‖ - 1)]
  have hG : microK q c C M * microG q v * microG q w =
      microK q c C M * Real.exp (-(q / 4 * (‖v‖ ^ 2 + ‖w‖ ^ 2))) := by
    unfold microG
    rw [mul_assoc, ← Real.exp_add, mul_add, neg_add]
  rw [hG]
  unfold microCut microKernel
  refine micro_scalar hq hc hC hM hε hε1 hR (by positivity) (abs_nonneg _)
    hB ha hb ha' hb' _ ?_ ?_
  · intro h
    simp only [Metric.mem_closedBall, dist_zero_right] at h
    nlinarith [h.1, h.2, norm_nonneg v, norm_nonneg w]
  · intro h
    simp only [Metric.mem_closedBall, dist_zero_right, not_and_or, not_le] at h
    rcases h with h | h
    · nlinarith [sq_nonneg ‖w‖]
    · nlinarith [sq_nonneg ‖v‖]

private lemma micro_section_meas {α : Type*} [MeasurableSpace α]
    (k : α → Vel → ℝ)
    (hk : Measurable (fun p : α × Vel => k p.1 p.2)) (a : α) :
    Measurable (k a) := by
  have ha : Measurable (fun v : Vel => (a, v)) := measurable_prodMk_left
  have h := hk.comp ha
  exact h

set_option maxHeartbeats 1000000 in
private lemma micro_approx {q c C M : ℝ}
    (hq : 0 < q) (hc : 0 < c) (hC : 0 < C) (hM : 0 < M) :
    ∃ D > 0, ∀ {ε R : ℝ} {f : Vel → ℝ},
      0 < ε → ε < 1 → 0 < R → R ^ 2 = 4 / q * |Real.log ε| →
      Measurable f →
      (∀ᵐ v : Vel, c * Real.exp (-(C * ‖v‖ ^ 2)) ≤ f v ∧
        f v ≤ M * Real.exp (-(q * ‖v‖ ^ 2))) →
      |regCollisionDissipation R (ε ^ (8 * C / q + 2)) f -
        (exactCollisionDissipation f).toReal| ≤ D * ε ^ 2 := by
  letI := micro_surface_finite
  let m := (sphereSurfaceMeasure 3 Set.univ).toReal
  let K := microK q c C M
  let J := ∫ v : Vel, microG q v
  let A := m * (K * J * J)
  have hK : 0 ≤ K := by unfold K microK microH; positivity
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  have hJ : 0 ≤ J := integral_nonneg fun _ => Real.exp_nonneg _
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨1 + (1 / 8 : ℝ) * A, by positivity, ?_⟩
  intro ε R f hε hε1 hR0 hR hf hgauss
  let l := ε ^ (8 * C / q + 2)
  let r := microCut f R l
  let e := microKernel f 0
  let i := fun v w σ : Vel => ENNReal.ofReal |inner ℝ (v - w) σ| *
    phiZero (f (elasticPostVel v w σ) * f (elasticPostVelStar v w σ)) (f v * f w)
  have hr : Measurable (fun p : (Vel × Vel) × Vel => r p.1.1 p.1.2 p.2) :=
    microCut_meas hf R l
  have he : Measurable (fun p : (Vel × Vel) × Vel => e p.1.1 p.1.2 p.2) :=
    microKernel_meas hf 0
  let r₁ := fun v w : Vel => ∫ σ, r v w σ ∂(sphereSurfaceMeasure 3)
  let e₁ := fun v w : Vel => ∫ σ, e v w σ ∂(sphereSurfaceMeasure 3)
  let i₁ := fun v w : Vel => ∫⁻ σ, i v w σ ∂(sphereSurfaceMeasure 3)
  have hr₁ : Measurable (fun p : Vel × Vel => r₁ p.1 p.2) :=
    hr.stronglyMeasurable.integral_prod_right.measurable
  have he₁ : Measurable (fun p : Vel × Vel => e₁ p.1 p.2) :=
    he.stronglyMeasurable.integral_prod_right.measurable
  have h₁ : ∀ᵐ v : Vel, ∀ᵐ w : Vel,
      MicroEstimate (ε ^ 2) (m * (K * microG q v * microG q w))
        (r₁ v w) (e₁ v w) (i₁ v w) := by
    filter_upwards [micro_pointwise hq hc hC hM hε hε1 hR0 hR hgauss] with v hv
    filter_upwards [hv] with w hw
    have hrw := micro_section_meas (fun p : Vel × Vel => r p.1 p.2) hr (v, w)
    have hew := micro_section_meas (fun p : Vel × Vel => e p.1 p.2) he (v, w)
    have h := micro_integrate (μ := sphereSurfaceMeasure 3) (δ := ε ^ 2)
      (d := fun _ : Vel => K * microG q v * microG q w)
      (r := r v w) (e := e v w) (i := i v w)
      (integrable_const (K * microG q v * microG q w))
      hrw hew hw
    rw [integral_const, smul_eq_mul] at h
    exact h
  let r₂ := fun v : Vel => ∫ w, r₁ v w
  let e₂ := fun v : Vel => ∫ w, e₁ v w
  let i₂ := fun v : Vel => ∫⁻ w, i₁ v w
  have hr₂ : Measurable r₂ := hr₁.stronglyMeasurable.integral_prod_right.measurable
  have he₂ : Measurable e₂ := he₁.stronglyMeasurable.integral_prod_right.measurable
  have hG := microG_int hq
  have h₂ : ∀ᵐ v : Vel, MicroEstimate (ε ^ 2) (m * (K * microG q v * J))
      (r₂ v) (e₂ v) (i₂ v) := by
    filter_upwards [h₁] with v hv
    have hrv := micro_section_meas r₁ hr₁ v
    have hev := micro_section_meas e₁ he₁ v
    have h := micro_integrate (μ := volume) (δ := ε ^ 2)
      (d := fun w : Vel => m * (K * microG q v * microG q w))
      (r := r₁ v) (e := e₁ v) (i := i₁ v)
      ((hG.const_mul (K * microG q v)).const_mul m)
      hrv hev hv
    rw [integral_const_mul, integral_const_mul] at h
    exact h
  have h₃ : MicroEstimate (ε ^ 2) A (∫ v, r₂ v) (∫ v, e₂ v) (∫⁻ v, i₂ v) := by
    have h := micro_integrate (μ := volume) (δ := ε ^ 2)
      (d := fun v : Vel => m * (K * microG q v * J))
      (r := r₂) (e := e₂) (i := i₂)
      (((hG.const_mul K).mul_const J).const_mul m) hr₂ he₂ h₂
    rw [integral_const_mul, integral_mul_const, integral_const_mul] at h
    exact h
  rw [micro_reg_eq, exactCollisionDissipation, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 8)]
  change |(1 / 8 : ℝ) * (∫ v, r₂ v) - (1 / 8 : ℝ) * (∫⁻ v, i₂ v).toReal| ≤ _
  rw [h₃.1, ENNReal.toReal_ofReal h₃.2.1, ← mul_sub, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
  calc
    _ ≤ (1 / 8 : ℝ) * (ε ^ 2 * A) :=
      mul_le_mul_of_nonneg_left h₃.2.2.2 (by norm_num)
    _ ≤ (1 + (1 / 8 : ℝ) * A) * ε ^ 2 := by nlinarith [sq_nonneg ε]

private lemma micro_lip_velocity {M : ℝ} (hM : 1 ≤ M) :
    ∃ B > 0, ∀ {R l ε : ℝ} {f g : Vel → ℝ},
      0 < R → 0 < l → 0 < ε → Measurable f → Measurable g →
      (∀ v, 0 ≤ f v ∧ f v ≤ M) → (∀ v, 0 ≤ g v ∧ g v ≤ M) →
      Integrable (fun v => |f v - g v|) →
      ε⁻¹ * |regCollisionDissipation R l f - regCollisionDissipation R l g| ≤
        B * (R ^ 4 / (ε * l)) * ∫ v, |f v - g v| := by
  obtain ⟨B, hB, hLip⟩ := regDH_lipschitz hM
  refine ⟨B, hB, ?_⟩
  intro R l ε f g hR hl hε hf hg hfb hgb hi
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  haveI : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hm : Measurable (fun p : ℝ × Vel => |f p.2 - g p.2|) :=
    continuous_abs.measurable.comp ((hf.comp measurable_snd).sub (hg.comp measurable_snd))
  have hp : Integrable (fun p : ℝ × Vel => |f p.2 - g p.2|) (μ.prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun _ => hi, ?_⟩
    exact integrable_const (μ := μ) (∫ y : Vel, ‖|f y - g y|‖)
  have h := hLip (S := Set.Icc 0 1) (g1 := fun _ => f) (g2 := fun _ => g)
    hR hl hε measurableSet_Icc (hf.comp measurable_snd) (hg.comp measurable_snd)
    (fun _ => hfb) (fun _ => hgb) hp
  rw [MeasureTheory.integral_prod _ hp] at h
  simpa [integral_const, Measure.real, Measure.restrict_apply_univ,
    Real.volume_Icc, smul_eq_mul, μ] using h

private lemma micro_mono {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hg : Integrable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (h : ∀ᵐ x ∂μ, f x ≤ g x) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  by_cases hi : Integrable f μ
  · exact integral_mono_ae hi hg h
  · rw [integral_undef hi]
    exact integral_nonneg_of_ae hn

private lemma micro_scale {q C ε R : ℝ} (hε : 0 < ε)
    (hR : R ^ 2 = 4 / q * |Real.log ε|) :
    R ^ 4 / (ε * ε ^ (8 * C / q + 2)) =
      (4 / q) ^ 2 * |Real.log ε| ^ 2 * ε ^ (-(8 * C / q + 3)) := by
  have hr4 : R ^ 4 = (4 / q) ^ 2 * |Real.log ε| ^ 2 := by
    rw [show R ^ 4 = (R ^ 2) ^ 2 by ring, hR, mul_pow]
  have hl : ε * ε ^ (8 * C / q + 2) = ε ^ (8 * C / q + 3) := by
    calc
      _ = ε ^ (1 : ℝ) * ε ^ (8 * C / q + 2) := by rw [Real.rpow_one]
      _ = ε ^ (1 + (8 * C / q + 2)) := (Real.rpow_add hε _ _).symm
      _ = _ := by congr 1; ring
  rw [hr4, hl, Real.rpow_neg hε.le, div_eq_mul_inv]

/-- **Main Theorem 1.4(ii): Explicit-window quantitative convergence of regularized collision
dissipation $\varepsilon^{-1} D_{H, R_{\mathrm{cut}}}^{(\lambda)}(\bar f_1^{(M_{\mathrm{tr}})})$
to $\varepsilon^{-1} D_H(F^{\varepsilon,\mathrm{per}})$, accepting a.e. two-sided
Gaussian bounds matching `lem_gauss_lower`, height-truncated `heightTrunc Mtr F1`, and an
assumed $O(L \varepsilon_{\mathrm{HS}}^\theta)$ $L^1$ proximity hypothesis between $F_1$ and
$F^{\varepsilon,\mathrm{per}}$. -/
theorem thm_micro_entropy_part2_explicit {q' c1 C1 C2' Mtr : ℝ}
    (hq' : 0 < q') (hc1 : 0 < c1) (hC1 : 0 < C1) (hC2' : 0 < C2') (hMtr : 1 ≤ Mtr) :
    ∃ C > 0, ∀ {T L ε εHS θ : ℝ} {Fper F1 : ℝ → ℝ → Vel → ℝ},
      0 < T → 0 < L → 0 < ε → ε < 1 / 2 → 0 < εHS → εHS < 1 / 2 → 0 < θ →
      let Rcut := Real.sqrt (4 / q' * |Real.log ε|)
      let lam := ε ^ (8 * C1 / q' + 2)
      let fBar := heightTrunc Mtr F1
      Measurable (fun p : ℝ × ℝ × Vel => Fper p.1 p.2.1 p.2.2) →
      Measurable (fun p : ℝ × ℝ × Vel => F1 p.1 p.2.1 p.2.2) →
      (∀ t ∈ Set.Icc 0 T, ∀ᵐ p : ℝ × Vel, p.1 ∈ Set.Icc (-(L / 2)) (L / 2) →
        c1 * Real.exp (-(C1 * ‖p.2‖ ^ 2)) ≤ Fper t p.1 p.2 ∧
        Fper t p.1 p.2 ≤ C2' * Real.exp (-(q' * ‖p.2‖ ^ 2)) ∧
        Fper t p.1 p.2 ≤ Mtr ∧ 0 ≤ F1 t p.1 p.2) →
      (∀ t ∈ Set.Icc 0 T,
        Integrable (fun p : ℝ × Vel => |F1 t p.1 p.2 - Fper t p.1 p.2|)
          ((volume.restrict (Set.Icc (-(L / 2)) (L / 2))).prod volume) ∧
        (∫ x in Set.Icc (-(L / 2)) (L / 2), ∫ v : Vel, |F1 t x v - Fper t x v|) ≤
          C2' * L * εHS ^ θ) →
      (∫ t in Set.Icc 0 T, ∫ x in Set.Icc (-(L / 2)) (L / 2),
        ε⁻¹ * |regCollisionDissipation Rcut lam (fBar t x) -
          (exactCollisionDissipation (Fper t x)).toReal|) ≤
        C * (T * L * ε +
          T * L * |Real.log ε| ^ 2 * ε ^ (-(8 * C1 / q' + 3)) * εHS ^ θ) := by
  obtain ⟨D, hD, hApprox⟩ := micro_approx hq' hc1 hC1 hC2'
  obtain ⟨B, hB, hLip⟩ := micro_lip_velocity hMtr
  let P := B * (4 / q') ^ 2 * C2'
  have hP : 0 < P := by unfold P; positivity
  refine ⟨D + P, by positivity, ?_⟩
  intro T L ε εHS θ Fper F1 hT hL hε hεhalf hHS _hHShalf _hθ
  dsimp only
  intro hper h1 hbounds hL1
  let R := Real.sqrt (4 / q' * |Real.log ε|)
  let l := ε ^ (8 * C1 / q' + 2)
  let S := Set.Icc (-(L / 2)) (L / 2)
  let W := |Real.log ε| ^ 2 * ε ^ (-(8 * C1 / q' + 3))
  have hε1 : ε < 1 := by linarith
  have hlog : 0 < |Real.log ε| := abs_pos.mpr (Real.log_neg hε hε1).ne
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hRsq : R ^ 2 = 4 / q' * |Real.log ε| :=
    Real.sq_sqrt (by positivity)
  have hl : 0 < l := Real.rpow_pos_of_pos hε _
  have hW : 0 ≤ W := by unfold W; positivity
  have hM : 0 ≤ Mtr := by linarith
  have hscale : B * (R ^ 4 / (ε * l)) * (C2' * L * εHS ^ θ) =
      P * L * W * εHS ^ θ := by
    unfold l P W
    rw [micro_scale (C := C1) hε hRsq]
    ring
  let A := B * (R ^ 4 / (ε * l))
  have hA : 0 ≤ A := by unfold A; positivity
  let Z := D * L * ε + P * L * W * εHS ^ θ
  have hZ : 0 ≤ Z := by unfold Z; positivity
  have htime : ∀ t ∈ Set.Icc 0 T,
      (∫ x in S, ε⁻¹ * |regCollisionDissipation R l (heightTrunc Mtr F1 t x) -
        (exactCollisionDissipation (Fper t x)).toReal|) ≤ Z := by
    intro t ht
    obtain ⟨hint, hdist⟩ := hL1 t ht
    have hbound := hbounds t ht
    rw [Measure.volume_eq_prod] at hbound
    have hslice := Measure.ae_ae_of_ae_prod hbound
    let d := fun x : ℝ => ∫ v : Vel, |F1 t x v - Fper t x v|
    have hd : Integrable d (volume.restrict S) := hint.integral_prod_left
    have hd0 : ∀ x, 0 ≤ d x := fun _ => integral_nonneg fun _ => abs_nonneg _
    have hpoint : ∀ᵐ x ∂volume.restrict S,
        ε⁻¹ * |regCollisionDissipation R l (heightTrunc Mtr F1 t x) -
          (exactCollisionDissipation (Fper t x)).toReal| ≤ A * d x + D * ε := by
      rw [ae_restrict_iff' (show MeasurableSet S from measurableSet_Icc)]
      have hsliceInt : ∀ᵐ x : ℝ, x ∈ S →
          Integrable (fun v : Vel => |F1 t x v - Fper t x v|) :=
        (ae_restrict_iff' (show MeasurableSet S from measurableSet_Icc)).mp hint.prod_right_ae
      filter_upwards [hslice, hsliceInt] with x hx hxi
      intro hxS
      have hv : ∀ᵐ v : Vel,
          c1 * Real.exp (-(C1 * ‖v‖ ^ 2)) ≤ Fper t x v ∧
          Fper t x v ≤ C2' * Real.exp (-(q' * ‖v‖ ^ 2)) ∧
          Fper t x v ≤ Mtr ∧ 0 ≤ F1 t x v :=
        hx.mono fun _ h => h hxS
      have hfm : Measurable (Fper t x) :=
        (hper.comp (measurable_prodMk_left (x := t))).comp measurable_prodMk_left
      have hgm : Measurable (F1 t x) :=
        (h1.comp (measurable_prodMk_left (x := t))).comp measurable_prodMk_left
      let f := fun v => max 0 (heightTrunc Mtr F1 t x v)
      let g := fun v => max 0 (min (Fper t x v) Mtr)
      have hfm' : Measurable f := measurable_const.max (hgm.min measurable_const)
      have hgm' : Measurable g := measurable_const.max (hfm.min measurable_const)
      have hfb : ∀ v, 0 ≤ f v ∧ f v ≤ Mtr := fun v =>
        ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩
      have hgb : ∀ v, 0 ≤ g v ∧ g v ≤ Mtr := fun v =>
        ⟨le_max_left _ _, max_le hM (min_le_right _ _)⟩
      have heq : ∀ᵐ v : Vel, f v = heightTrunc Mtr F1 t x v ∧
          g v = Fper t x v ∧ |f v - g v| ≤ |F1 t x v - Fper t x v| := by
        filter_upwards [hv] with v hv'
        have hp : 0 ≤ Fper t x v := le_trans (by positivity) hv'.1
        obtain ⟨ht0, _, htL⟩ := heightTrunc_ceiling_and_L1 hM hv'.2.2.2 hp hv'.2.2.1
        have hef : f v = heightTrunc Mtr F1 t x v := max_eq_right ht0
        have heg : g v = Fper t x v := by
          unfold g
          rw [min_eq_left hv'.2.2.1, max_eq_right hp]
        exact ⟨hef, heg, by rw [hef, heg]; exact htL⟩
      have hi : Integrable (fun v => |f v - g v|) := by
        refine (hxi hxS).mono'
          (continuous_abs.measurable.comp (hfm'.sub hgm')).aestronglyMeasurable ?_
        filter_upwards [heq] with v hve
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hve.2.2
      have hdi : (∫ v, |f v - g v|) ≤ d x :=
        integral_mono_ae hi (hxi hxS) (heq.mono fun _ h => h.2.2)
      have hfreg := micro_reg_congr (f := f) (g := heightTrunc Mtr F1 t x)
        (heq.mono fun _ h => h.1) R l
      have hgreg := micro_reg_congr (f := g) (g := Fper t x)
        (heq.mono fun _ h => h.2.1) R l
      have hlip : ε⁻¹ * |regCollisionDissipation R l (heightTrunc Mtr F1 t x) -
          regCollisionDissipation R l (Fper t x)| ≤ A * d x := by
        rw [← hfreg, ← hgreg]
        exact (hLip hR hl hε hfm' hgm' hfb hgb hi).trans
          (mul_le_mul_of_nonneg_left hdi hA)
      have happ : |regCollisionDissipation R l (Fper t x) -
          (exactCollisionDissipation (Fper t x)).toReal| ≤ D * ε ^ 2 :=
        hApprox hε hε1 hR hRsq hfm (hv.mono fun _ h => ⟨h.1, h.2.1⟩)
      have happ' : ε⁻¹ * |regCollisionDissipation R l (Fper t x) -
          (exactCollisionDissipation (Fper t x)).toReal| ≤ D * ε := by
        calc
          _ ≤ ε⁻¹ * (D * ε ^ 2) := mul_le_mul_of_nonneg_left happ (by positivity)
          _ = D * ε := by field_simp
      calc
        _ ≤ ε⁻¹ * (|regCollisionDissipation R l (heightTrunc Mtr F1 t x) -
              regCollisionDissipation R l (Fper t x)| +
            |regCollisionDissipation R l (Fper t x) -
              (exactCollisionDissipation (Fper t x)).toReal|) :=
          mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
        _ ≤ A * d x + D * ε := by rw [mul_add]; exact add_le_add hlip happ'
    haveI : IsFiniteMeasure (volume.restrict S) := ⟨by
      rw [Measure.restrict_apply_univ]
      unfold S
      rw [Real.volume_Icc]
      exact ENNReal.ofReal_lt_top⟩
    have hconst : (∫ _x in S, D * ε) = L * (D * ε) := by
      rw [integral_const, smul_eq_mul]
      unfold Measure.real S
      rw [Measure.restrict_apply_univ, Real.volume_Icc,
        show L / 2 - -(L / 2) = L by ring, ENNReal.toReal_ofReal hL.le]
    calc
      _ ≤ ∫ x in S, A * d x + D * ε := by
        refine micro_mono ((hd.const_mul A).add (integrable_const _)) ?_ hpoint
        exact Eventually.of_forall fun x => add_nonneg (mul_nonneg hA (hd0 x)) (by positivity)
      _ = A * (∫ x in S, d x) + L * (D * ε) := by
        rw [integral_add (hd.const_mul A) (integrable_const _), integral_const_mul, hconst]
      _ ≤ A * (C2' * L * εHS ^ θ) + L * (D * ε) :=
        add_le_add_left (mul_le_mul_of_nonneg_left hdist hA) _
      _ = Z := by
        unfold A Z
        rw [hscale]
        ring
  haveI : IsFiniteMeasure (volume.restrict (Set.Icc 0 T)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have hconst : (∫ _t in Set.Icc 0 T, Z) = T * Z := by
    rw [integral_const, smul_eq_mul]
    unfold Measure.real
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hT.le]
  calc
    _ ≤ ∫ _t in Set.Icc 0 T, Z :=
      micro_mono (integrable_const Z) (Eventually.of_forall fun _ => hZ)
        (ae_restrict_of_forall_mem measurableSet_Icc htime)
    _ = T * Z := hconst
    _ = D * (T * L * ε) + P * (T * L * W * εHS ^ θ) := by unfold Z; ring
    _ ≤ (D + P) * (T * L * ε) + (D + P) * (T * L * W * εHS ^ θ) :=
      add_le_add
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP.le) (by positivity))
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) (by positivity))
    _ = _ := by unfold W; ring

/-- **Main Theorem 1.4(iii) (Final Portmanteau squeeze lemma for Lagrangian mass-tube dissipation).**
Assumes the open and closed Portmanteau inequalities (`hPortOpen`, `hPortClosed`), the no-atom
condition (`hNoAtom`), and uniform convergence `Yn → Y` (`hUnif`), and deduces convergence of
the tube masses `μn n {a ≤ Yn n ≤ b}`. -/
theorem thm_micro_entropy_part3_portmanteau
    {K : Type*} [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
    (μn : ℕ → Measure K) (μlim : Measure K) [IsFiniteMeasure μlim]
    (Y : K → ℝ) (Yn : ℕ → K → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hY_cont : Continuous Y)
    (hUnif : ∀ ε : ℝ, 0 < ε → ∀ᶠ (n : ℕ) in atTop, ∀ p : K, |Yn n p - Y p| < ε)
    (hPortOpen : ∀ a' b' : ℝ,
      μlim {p | a' < Y p ∧ Y p < b'} ≤ liminf (fun n => μn n {p | a' < Y p ∧ Y p < b'}) atTop)
    (hPortClosed : ∀ a' b' : ℝ,
      limsup (fun n => μn n {p | a' ≤ Y p ∧ Y p ≤ b'}) atTop ≤ μlim {p | a' ≤ Y p ∧ Y p ≤ b'})
    (hNoAtom : ∀ c : ℝ, μlim {p | Y p = c} = 0) :
    Tendsto (fun n => μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b})
      atTop (𝓝 (μlim {p | a ≤ Y p ∧ Y p ≤ b})) := by
  have hUpper : limsup (fun n => μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b}) atTop ≤
      μlim {p | a ≤ Y p ∧ Y p ≤ b} := by
    have hstep : ∀ k : ℕ,
        limsup (fun n => μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b}) atTop ≤
        μlim {p | a - (1 : ℝ) / ((k : ℝ) + 1) ≤ Y p ∧ Y p ≤ b + (1 : ℝ) / ((k : ℝ) + 1)} := by
      intro k
      set η : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
      have hη : 0 < η := by positivity
      have hev : ∀ᶠ (n : ℕ) in atTop,
          μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b} ≤ μn n {p | a - η ≤ Y p ∧ Y p ≤ b + η} := by
        filter_upwards [hUnif η hη] with n hn
        apply measure_mono
        intro p hp
        have hd := abs_lt.mp (hn p)
        exact ⟨by linarith [hp.1, hd.2], by linarith [hp.2, hd.1]⟩
      exact le_trans (limsup_le_limsup hev) (hPortClosed (a - η) (b + η))
    have hTendstoOuter : Tendsto
        (fun k : ℕ => μlim {p | a - (1 : ℝ) / ((k : ℝ) + 1) ≤ Y p ∧ Y p ≤ b + (1 : ℝ) / ((k : ℝ) + 1)})
        atTop (𝓝 (μlim {p | a ≤ Y p ∧ Y p ≤ b})) := by
      have hInter : (⋂ k : ℕ, {p : K | a - (1 : ℝ) / ((k : ℝ) + 1) ≤ Y p ∧
          Y p ≤ b + (1 : ℝ) / ((k : ℝ) + 1)}) = {p : K | a ≤ Y p ∧ Y p ≤ b} := by
        ext p
        simp only [Set.mem_iInter, Set.mem_setOf_eq]
        constructor
        · intro h
          constructor
          · by_contra hlt
            push_neg at hlt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hk1 := (h k).1
            linarith
          · by_contra hlt
            push_neg at hlt
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
            have hk2 := (h k).2
            linarith
        · intro hp k
          have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
          exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      rw [← hInter]
      refine MeasureTheory.tendsto_measure_iInter_atTop
        (fun k => ((isClosed_Icc.preimage hY_cont).measurableSet).nullMeasurableSet)
        ?_ ⟨0, measure_ne_top μlim _⟩
      intro i j hij p hp
      have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ (1 : ℝ) / ((i : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    exact ge_of_tendsto hTendstoOuter (Filter.Eventually.of_forall hstep)
  have hLower : μlim {p | a ≤ Y p ∧ Y p ≤ b} ≤
      liminf (fun n => μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b}) atTop := by
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · have hsub : {p : K | a ≤ Y p ∧ Y p ≤ a} ⊆ {p : K | Y p = a} := fun p hp =>
        le_antisymm hp.2 hp.1
      have hzero : μlim {p : K | a ≤ Y p ∧ Y p ≤ a} = 0 :=
        measure_mono_null hsub (hNoAtom a)
      rw [hzero]
      exact zero_le
    · have hEqOpen : μlim {p : K | a < Y p ∧ Y p < b} = μlim {p : K | a ≤ Y p ∧ Y p ≤ b} := by
        apply le_antisymm
        · exact measure_mono (fun p hp => ⟨hp.1.le, hp.2.le⟩)
        · have hsub : {p : K | a ≤ Y p ∧ Y p ≤ b} ⊆
              {p : K | a < Y p ∧ Y p < b} ∪ ({p : K | Y p = a} ∪ {p : K | Y p = b}) := by
            intro p hp
            rcases eq_or_lt_of_le hp.1 with ha | ha
            · exact Or.inr (Or.inl ha.symm)
            · rcases eq_or_lt_of_le hp.2 with hb | hb
              · exact Or.inr (Or.inr hb)
              · exact Or.inl ⟨ha, hb⟩
          calc μlim {p : K | a ≤ Y p ∧ Y p ≤ b}
              ≤ μlim ({p : K | a < Y p ∧ Y p < b} ∪ ({p : K | Y p = a} ∪ {p : K | Y p = b})) :=
                measure_mono hsub
            _ ≤ μlim {p : K | a < Y p ∧ Y p < b} + μlim ({p : K | Y p = a} ∪ {p : K | Y p = b}) :=
                measure_union_le _ _
            _ ≤ μlim {p : K | a < Y p ∧ Y p < b} + (μlim {p : K | Y p = a} + μlim {p : K | Y p = b}) := by
                gcongr; exact measure_union_le _ _
            _ = μlim {p : K | a < Y p ∧ Y p < b} := by rw [hNoAtom a, hNoAtom b, add_zero, add_zero]
      rw [← hEqOpen]
      have hstep : ∀ k : ℕ,
          μlim {p | a + (1 : ℝ) / ((k : ℝ) + 1) < Y p ∧ Y p < b - (1 : ℝ) / ((k : ℝ) + 1)} ≤
          liminf (fun n => μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b}) atTop := by
        intro k
        set η : ℝ := (1 : ℝ) / ((k : ℝ) + 1)
        have hη : 0 < η := by positivity
        have hev : ∀ᶠ (n : ℕ) in atTop,
            μn n {p | a + η < Y p ∧ Y p < b - η} ≤ μn n {p | a ≤ Yn n p ∧ Yn n p ≤ b} := by
          filter_upwards [hUnif η hη] with n hn
          apply measure_mono
          intro p hp
          have hd := abs_lt.mp (hn p)
          exact ⟨by linarith [hp.1, hd.1], by linarith [hp.2, hd.2]⟩
        exact le_trans (hPortOpen (a + η) (b - η)) (liminf_le_liminf hev)
      have hTendstoInner : Tendsto
          (fun k : ℕ => μlim {p | a + (1 : ℝ) / ((k : ℝ) + 1) < Y p ∧ Y p < b - (1 : ℝ) / ((k : ℝ) + 1)})
          atTop (𝓝 (μlim {p | a < Y p ∧ Y p < b})) := by
        have hUnion : (⋃ k : ℕ, {p : K | a + (1 : ℝ) / ((k : ℝ) + 1) < Y p ∧
            Y p < b - (1 : ℝ) / ((k : ℝ) + 1)}) = {p : K | a < Y p ∧ Y p < b} := by
          ext p
          simp only [Set.mem_iUnion, Set.mem_setOf_eq]
          constructor
          · rintro ⟨k, hk1, hk2⟩
            have hpos : (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 1) := by positivity
            exact ⟨by linarith, by linarith⟩
          · intro hp
            obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.mpr hp.1) (sub_pos.mpr hp.2))
            refine ⟨k, ?_, ?_⟩
            · linarith [lt_of_lt_of_le hk (min_le_left _ _)]
            · linarith [lt_of_lt_of_le hk (min_le_right _ _)]
        rw [← hUnion]
        refine MeasureTheory.tendsto_measure_iUnion_atTop ?_
        intro i j hij p hp
        have hle : (1 : ℝ) / ((j : ℝ) + 1) ≤ (1 : ℝ) / ((i : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
        exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
      exact le_of_tendsto hTendstoInner (Filter.Eventually.of_forall hstep)
  exact tendsto_of_le_liminf_of_limsup_le hLower hUpper

/-- **Cut-primitive uniform convergence** (Proof of Thm 1.4(iii)):
Derives uniform convergence `|Y1(t, x) - Y(t, x)| ≤ 2 * sup_t ∫_{-L/2}^{L/2} |ρ1(t, z) - ρ(t, z)| dz`
for the microscopic cut primitive $Y_1$ directly from $L^1$ density convergence. -/
theorem cut_primitive_unif_bound {T L : ℝ} (hT : 0 ≤ T) (hL : 0 < L)
    {ρ ρ1 : ℝ → ℝ → ℝ} {δ : ℝ}
    (hInt : ∀ t ∈ Set.Icc 0 T,
      IntegrableOn (fun z => ρ1 t z) (Set.Icc (-(L / 2)) (L / 2)) ∧
      IntegrableOn (fun z => ρ t z) (Set.Icc (-(L / 2)) (L / 2)))
    (hL1 : ∀ t ∈ Set.Icc 0 T,
      (∫ z in Set.Icc (-(L / 2)) (L / 2), |ρ1 t z - ρ t z|) ≤ δ)
    {t x : ℝ} (ht : t ∈ Set.Icc 0 T) (hx : x ∈ Set.Icc (-(L / 2)) (L / 2)) :
    let Y := fun s y => -(∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z) + ∫ z in (-(L / 2))..y, ρ s z
    let Y1 := fun s y => -(∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) + ∫ z in (-(L / 2))..y, ρ1 s z
    |Y1 t x - Y t x| ≤ 2 * δ := by
  dsimp only
  have hsub_bound : ∀ s ∈ Set.Icc 0 T, ∀ y ∈ Set.Icc (-(L / 2)) (L / 2),
      |(∫ z in (-(L / 2))..y, ρ1 s z) - (∫ z in (-(L / 2))..y, ρ s z)| ≤ δ := by
    intro s hs y hy
    have hle : -(L / 2) ≤ y := hy.1
    have hsub : Set.Ioc (-(L / 2)) y ⊆ Set.Icc (-(L / 2)) (L / 2) := fun z hz =>
      ⟨hz.1.le, le_trans hz.2 hy.2⟩
    have hi1 : IntervalIntegrable (ρ1 s) volume (-(L / 2)) y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr ((hInt s hs).1.mono_set hsub)
    have hi2 : IntervalIntegrable (ρ s) volume (-(L / 2)) y :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mpr ((hInt s hs).2.mono_set hsub)
    rw [← intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_of_le hle]
    calc |∫ z in Set.Ioc (-(L / 2)) y, (ρ1 s z - ρ s z)|
        ≤ ∫ z in Set.Ioc (-(L / 2)) y, |ρ1 s z - ρ s z| :=
          MeasureTheory.abs_integral_le_integral_abs
      _ ≤ ∫ z in Set.Icc (-(L / 2)) (L / 2), |ρ1 s z - ρ s z| := by
          refine MeasureTheory.setIntegral_mono_set ?_ (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (Filter.Eventually.of_forall hsub)
          exact ((hInt s hs).1.sub (hInt s hs).2).abs
      _ ≤ δ := hL1 s hs
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-(L / 2)) (L / 2) := ⟨by linarith, by linarith⟩
  have h0 := hsub_bound 0 ⟨le_rfl, hT⟩ 0 h0_mem
  have ht' := hsub_bound t ht x hx
  have htri : |(-(∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) + ∫ z in (-(L / 2))..x, ρ1 t z) -
      (-(∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z) + ∫ z in (-(L / 2))..x, ρ t z)| ≤
      |(∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) - (∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z)| +
      |(∫ z in (-(L / 2))..x, ρ1 t z) - (∫ z in (-(L / 2))..x, ρ t z)| := by
    have heq : (-(∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) + ∫ z in (-(L / 2))..x, ρ1 t z) -
        (-(∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z) + ∫ z in (-(L / 2))..x, ρ t z) =
        -((∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) - (∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z)) +
        ((∫ z in (-(L / 2))..x, ρ1 t z) - (∫ z in (-(L / 2))..x, ρ t z)) := by ring
    rw [heq]
    have htri' := abs_add_le
      (-((∫ z in (-(L / 2))..(0 : ℝ), ρ1 0 z) - (∫ z in (-(L / 2))..(0 : ℝ), ρ 0 z)))
      ((∫ z in (-(L / 2))..x, ρ1 t z) - (∫ z in (-(L / 2))..x, ρ t z))
    rwa [abs_neg] at htri'
  linarith

end HardSphereEuler
