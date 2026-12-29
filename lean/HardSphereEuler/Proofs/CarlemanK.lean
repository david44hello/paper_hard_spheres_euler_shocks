-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.Witness
public import HardSphereEuler.Proofs.CollFreqAndQBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Lemma 2.3: Weighted Carleman–Grad Bounds for the Linearized Operator $K_\mu$

Proves the four weighted Carleman–Grad bounds of Lemma 2.3 (eqs. 2.13–2.16) at $\bar u = 0$
for the Gaussian weight $w_q$:
- (i) Weighted Carleman integral bound for $2 Q^+(\mu, g)$ (for measurable $g$ with bounded $w_q g$).
- (ii) Pointwise decay bound $w_q(v) |K_\mu g(v)| \le C_K \langle v \rangle^{-1} \|w_q g\|_\infty$.
- (iii) Split Carleman bound $\|\nu^{-1} w_q K_\mu g\|_\infty \le C_{q,K} \|g\|_H + C_K' K^{-2} \|w_q g\|_\infty$.
- (iv) Direct one-step $H_{3\varrho/2} \to L^\infty_q$ upgrade when $\beta \le 3\varrho/2$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-! ### Analytic polar-coordinate and Gaussian identities -/

/-- Mathlib: `PiLp.volume_preserving_toLp (Fin 3)`. -/
private lemma box_toLp :
    MeasurePreserving (fun x : Fin 3 → ℝ => (WithLp.toLp 2 x : Vel)) volume volume :=
  PiLp.volume_preserving_toLp (Fin 3)

/-- Mathlib: `lintegral_comp_polarCoord_symm` and Tonelli. -/
private lemma box_polar2 (f : ℝ × ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p : ℝ × ℝ, f p =
      ∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r * f (r * Real.cos φ, r * Real.sin φ) := by
  have h1 := lintegral_comp_polarCoord_symm f
  have htarget : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [← h1, htarget, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (polarCoord.symm p)) :=
    (ENNReal.measurable_ofReal.comp measurable_fst).mul
      (hf.comp ((measurable_fst.mul (Real.continuous_cos.measurable.comp measurable_snd)).prodMk
        (measurable_fst.mul (Real.continuous_sin.measurable.comp measurable_snd))))
  simp_rw [smul_eq_mul]
  exact lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * f (polarCoord.symm p)) hm.aemeasurable

/-- Mathlib: `integral_gaussian`, `integrable_exp_neg_mul_sq`. -/
private lemma box_gauss (b : ℝ) (hb : 0 < b) :
    ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (-b * t ^ 2)) =
      ENNReal.ofReal (Real.sqrt (Real.pi / b)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian]

private lemma lintegral_Ioo_sq :
    ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal (r ^ 2) = ENNReal.ofReal (1 / 3 : ℝ) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ 2) (Ioo 0 1) volume :=
    ((continuous_pow 2).integrableOn_Icc : IntegrableOn (fun r : ℝ => r ^ 2) (Icc 0 1) volume).mono_set
      Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun r => sq_nonneg r)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ r ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ => x ^ 3 / 3) (r ^ 2) r := by
    intro r _
    refine ((hasDerivAt_pow 3 r).div_const 3).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_pow 2).intervalIntegrable 0 1)]
  norm_num

private lemma lintegral_vel_toSphere (f : Vel → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Vel, f x =
      ∫⁻ s : Metric.sphere (0 : Vel) 1,
        (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • s.1))
          ∂((volume : Measure Vel).toSphere) := by
  have hd : Module.finrank ℝ Vel - 1 = 2 := by
    have h : Module.finrank ℝ Vel = 3 := finrank_euclideanSpace_fin
    omega
  have MP : MeasurePreserving (homeomorphUnitSphereProd Vel)
      (Measure.comap Subtype.val (volume : Measure Vel))
      ((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
    simpa [hd] using h
  have hs : MeasurableSet ({(0 : Vel)}ᶜ : Set Vel) := (measurableSet_singleton (0 : Vel)).compl
  have h0 : (volume : Measure Vel).restrict ({(0 : Vel)}ᶜ : Set Vel) = volume :=
    Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (measure_singleton _))
  have hA : ∫⁻ x : Vel, f x =
      ∫⁻ x : ({(0 : Vel)}ᶜ : Set Vel), f x.1 ∂(Measure.comap Subtype.val (volume : Measure Vel)) := by
    calc ∫⁻ x : Vel, f x = ∫⁻ x in ({(0 : Vel)}ᶜ : Set Vel), f x := by rw [h0]
      _ = ∫⁻ x : ({(0 : Vel)}ᶜ : Set Vel), f x.1 ∂(Measure.comap Subtype.val (volume : Measure Vel)) :=
          (lintegral_subtype_comap hs f).symm
  have hfun : ∀ x : ({(0 : Vel)}ᶜ : Set Vel),
      f x.1 = f ((homeomorphUnitSphereProd Vel x).2.1 • (homeomorphUnitSphereProd Vel x).1.1) := by
    intro x
    congr 1
    have hx0 : ‖x.1‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    rw [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe,
      smul_smul, mul_inv_cancel₀ hx0, one_smul]
  have hmeas_g : Measurable (fun p : Metric.sphere (0 : Vel) 1 × Set.Ioi (0 : ℝ) =>
      f (p.2.1 • p.1.1)) :=
    hf.comp ((measurable_subtypeVal.comp measurable_snd).smul
      (measurable_subtypeVal.comp measurable_fst))
  rw [hA]
  calc ∫⁻ x : ({(0 : Vel)}ᶜ : Set Vel), f x.1 ∂(Measure.comap Subtype.val (volume : Measure Vel))
      = ∫⁻ x : ({(0 : Vel)}ᶜ : Set Vel),
          f ((homeomorphUnitSphereProd Vel x).2.1 • (homeomorphUnitSphereProd Vel x).1.1)
          ∂(Measure.comap Subtype.val (volume : Measure Vel)) := by
        refine lintegral_congr hfun
    _ = ∫⁻ p : Metric.sphere (0 : Vel) 1 × Set.Ioi (0 : ℝ), f (p.2.1 • p.1.1)
          ∂((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) :=
        MP.lintegral_comp hmeas_g
    _ = ∫⁻ s : Metric.sphere (0 : Vel) 1,
          (∫⁻ r : Set.Ioi (0 : ℝ), f (r.1 • s.1) ∂(Measure.volumeIoiPow 2))
            ∂((volume : Measure Vel).toSphere) :=
        lintegral_prod _ hmeas_g.aemeasurable
    _ = ∫⁻ s : Metric.sphere (0 : Vel) 1,
          (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • s.1))
            ∂((volume : Measure Vel).toSphere) := by
        refine lintegral_congr fun s => ?_
        have hdens : Measurable (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2)) :=
          ENNReal.measurable_ofReal.comp (measurable_subtypeVal.pow_const 2)
        have hf_r : Measurable (fun r : Set.Ioi (0 : ℝ) => f (r.1 • s.1)) :=
          hf.comp (measurable_subtypeVal.smul measurable_const)
        change ∫⁻ r : Set.Ioi (0 : ℝ), f (r.1 • s.1)
            ∂((Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
              (fun r : Set.Ioi (0 : ℝ) => ENNReal.ofReal (r.1 ^ 2))) = _
        rw [lintegral_withDensity_eq_lintegral_mul _ hdens hf_r]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun r : ℝ => ENNReal.ofReal (r ^ 2) * f (r • s.1))

private lemma sphereSurfaceMeasure_lintegral_eq_toSphere (h : Vel → ℝ≥0∞) (hh : Measurable h) :
    ∫⁻ σ : Vel, h σ ∂(sphereSurfaceMeasure 3) =
      ∫⁻ s : Metric.sphere (0 : Vel) 1, h s.1 ∂((volume : Measure Vel).toSphere) := by
  have hπ : Measurable (fun x : Vel => ‖x‖⁻¹ • x) := continuous_norm.measurable.inv.smul measurable_id
  have hms : MeasurableSet (puncturedUnitBall 3) := by
    rw [puncturedUnitBall_def]
    exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton (0 : Vel)).compl
  rw [sphereSurfaceMeasure_def, lintegral_smul_measure,
    lintegral_map hh hπ, smul_eq_mul, ← lintegral_indicator hms]
  have hF : Measurable ((puncturedUnitBall 3).indicator (fun x : Vel => h (‖x‖⁻¹ • x))) :=
    (hh.comp hπ).indicator hms
  rw [lintegral_vel_toSphere _ hF]
  have hinner : ∀ s : Metric.sphere (0 : Vel) 1,
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
        (puncturedUnitBall 3).indicator (fun x : Vel => h (‖x‖⁻¹ • x)) (r • s.1)) =
      ENNReal.ofReal (1 / 3 : ℝ) * h s.1 := by
    intro s
    have hs1 : ‖s.1‖ = 1 := by simpa using s.2
    have hpt : ∀ r ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ 2) *
          (puncturedUnitBall 3).indicator (fun x : Vel => h (‖x‖⁻¹ • x)) (r • s.1) =
        (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ 2) * h s.1) r := by
      intro r hr
      have hr0 : 0 < r := hr
      have hnorm : ‖r • s.1‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr0.le, hs1, mul_one]
      have hne : r • s.1 ≠ 0 := by
        intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this; linarith
      by_cases hlt : r < 1
      · have hmem : r • s.1 ∈ puncturedUnitBall 3 := mem_puncturedUnitBall.2 ⟨by rwa [hnorm], hne⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hlt, hnorm, smul_smul,
          inv_mul_cancel₀ hr0.ne', one_smul]
      · have hmem : r • s.1 ∉ puncturedUnitBall 3 := fun hm => hlt (by simpa [hnorm] using (mem_puncturedUnitBall.1 hm).1)
        rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hlt, mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hpt, setLIntegral_indicator measurableSet_Iio,
      inter_comm, Ioi_inter_Iio,
      lintegral_mul_const (h s.1) (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)),
      lintegral_Ioo_sq]
  simp_rw [hinner]
  rw [lintegral_const_mul (ENNReal.ofReal (1 / 3 : ℝ)) (f := fun s : Metric.sphere (0 : Vel) 1 => h s.1)
    (hh.comp measurable_subtypeVal), ← mul_assoc,
    Nat.cast_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Polar coordinates for `sphereSurfaceMeasure 3`
(Mathlib: `Measure.measurePreserving_homeomorphUnitSphereProd`). -/
private lemma box_polar3 (f : Vel → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x : Vel, f x =
      ∫⁻ σ : Vel, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • σ))
        ∂(sphereSurfaceMeasure 3) := by
  have hm : Measurable (fun σ : Vel => ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) * f (r • σ)) := by
    have hprod : Measurable (fun p : Vel × ℝ => ENNReal.ofReal (p.2 ^ 2) * f (p.2 • p.1)) :=
      (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
        (hf.comp (measurable_snd.smul measurable_fst))
    exact hprod.lintegral_prod_right'
  rw [sphereSurfaceMeasure_lintegral_eq_toSphere _ hm]
  exact lintegral_vel_toSphere f hf

private lemma sphere_marginal_e1 (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    ∫⁻ σ : Vel, G (σ 0) ∂(sphereSurfaceMeasure 3) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, G u := by
  have hπ : Measurable (fun x : Vel => ‖x‖⁻¹ • x) := continuous_norm.measurable.inv.smul measurable_id
  have hms : MeasurableSet (puncturedUnitBall 3) := by
    rw [puncturedUnitBall_def]
    exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton (0 : Vel)).compl
  have hG0 : Measurable (fun σ : Vel => G (σ 0)) :=
    hG.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable
  -- Step 1: Express `∫⁻ σ, G (σ 0) ∂sphereSurfaceMeasure 3` as `3 * ∫⁻ x in puncturedUnitBall 3, G ((‖x‖⁻¹ • x) 0)`
  rw [sphereSurfaceMeasure_def, lintegral_smul_measure, lintegral_map hG0 hπ, smul_eq_mul,
    ← lintegral_indicator hms]
  -- Step 2: Pull back via `box_toLp` and split `Fin 3 → ℝ` into `ℝ × (ℝ × ℝ)`
  let e3 : ℝ × (ℝ × ℝ) ≃ᵐ (Fin 3 → ℝ) :=
    { toFun := fun p => ![p.1, p.2.1, p.2.2]
      invFun := fun y => (y 0, (y 1, y 2))
      left_inv := fun ⟨a, b, c⟩ => rfl
      right_inv := fun y => by ext i; fin_cases i <;> rfl
      measurable_toFun := measurable_pi_iff.2 fun i => by
        fin_cases i
        · exact measurable_fst
        · exact measurable_fst.comp measurable_snd
        · exact measurable_snd.comp measurable_snd
      measurable_invFun := (measurable_pi_apply 0).prodMk
        ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)) }
  have hmp_e3 : MeasurePreserving e3 (volume.prod (volume.prod volume)) volume := by
    have h1 := (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
    have h2 := (volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
    have h3 : MeasurePreserving (fun c : ℝ => (fun _ : Fin 1 => c)) volume volume :=
      (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
    have hcomp := h1.comp ((MeasurePreserving.id volume).prod (h2.comp ((MeasurePreserving.id volume).prod h3)))
    have heq : (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm ∘
        Prod.map id (⇑(MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm ∘
          Prod.map id (fun c : ℝ => fun _ : Fin 1 => c))) = ⇑e3 := by
      funext ⟨a, b, c⟩
      ext i
      fin_cases i <;> rfl
    rwa [heq] at hcomp
  let Φ : Vel → ℝ≥0∞ := (puncturedUnitBall 3).indicator (fun x : Vel => G ((‖x‖⁻¹ • x) 0))
  have hΦ : Measurable Φ := (hG0.comp hπ).indicator hms
  have hstep2 : ∫⁻ x : Vel, Φ x =
      ∫⁻ x0 : ℝ, ∫⁻ p : ℝ × ℝ,
        Φ (WithLp.toLp 2 ![x0, p.1, p.2]) := by
    rw [← box_toLp.lintegral_comp hΦ]
    have hΦ' : Measurable (fun y : Fin 3 → ℝ => Φ (WithLp.toLp 2 y)) := hΦ.comp box_toLp.measurable
    rw [← hmp_e3.lintegral_comp hΦ']
    have hm' : Measurable (fun q : ℝ × (ℝ × ℝ) => Φ (WithLp.toLp 2 ![q.1, q.2.1, q.2.2])) :=
      hΦ.comp (box_toLp.measurable.comp e3.measurable)
    exact lintegral_prod _ hm'.aemeasurable
  -- Step 3: Evaluate `Φ (toLp 2 ![x0, p.1, p.2])` and apply `box_polar2` in `p`
  have hnorm3 : ∀ a b c : ℝ, ‖(WithLp.toLp 2 ![a, b, c] : Vel)‖ = Real.sqrt (a ^ 2 + b ^ 2 + c ^ 2) := by
    intro a b c
    have hsq : ‖(WithLp.toLp 2 ![a, b, c] : Vel)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hstep3 : ∀ x0 : ℝ,
      ∫⁻ p : ℝ × ℝ, Φ (WithLp.toLp 2 ![x0, p.1, p.2]) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
            (if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0) := by
    intro x0
    have hmp : Measurable (fun p : ℝ × ℝ => Φ (WithLp.toLp 2 ![x0, p.1, p.2])) :=
      hΦ.comp (box_toLp.measurable.comp (e3.measurable.comp (measurable_const.prodMk measurable_id)))
    rw [box_polar2 _ hmp]
    have hinner : ∀ ρ ∈ Ioi (0 : ℝ),
        (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal ρ * Φ (WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ])) =
        ENNReal.ofReal (2 * Real.pi) *
          (ENNReal.ofReal ρ *
            (if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0)) := by
      intro ρ hρ
      have hρ0 : 0 < ρ := hρ
      have hconst : ∀ φ : ℝ,
          Φ (WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ]) =
            if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0 := by
        intro φ
        have hsq : x0 ^ 2 + (ρ * Real.cos φ) ^ 2 + (ρ * Real.sin φ) ^ 2 = x0 ^ 2 + ρ ^ 2 := by
          have := Real.cos_sq_add_sin_sq φ
          nlinarith
        have hpos : 0 < x0 ^ 2 + ρ ^ 2 := by positivity
        have hnorm : ‖(WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ] : Vel)‖ =
            Real.sqrt (x0 ^ 2 + ρ ^ 2) := by
          rw [hnorm3, hsq]
        have hne : (WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ] : Vel) ≠ 0 := by
          intro h0; have := congrArg norm h0; rw [hnorm, norm_zero] at this
          exact (Real.sqrt_pos.2 hpos).ne' this
        have hlt_iff : Real.sqrt (x0 ^ 2 + ρ ^ 2) < 1 ↔ x0 ^ 2 + ρ ^ 2 < 1 := by
          constructor
          · intro h; nlinarith [Real.sq_sqrt hpos.le, Real.sqrt_nonneg (x0 ^ 2 + ρ ^ 2)]
          · intro h; exact (Real.sqrt_lt' zero_lt_one).2 (by linarith)
        by_cases hlt : x0 ^ 2 + ρ ^ 2 < 1
        · have hmem : (WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ] : Vel) ∈ puncturedUnitBall 3 :=
            mem_puncturedUnitBall.2 ⟨by rw [hnorm]; exact hlt_iff.2 hlt, hne⟩
          simp only [Φ, Set.indicator_of_mem hmem, if_pos hlt]
          congr 1
          rw [hnorm]
          change (Real.sqrt (x0 ^ 2 + ρ ^ 2))⁻¹ * x0 = x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)
          ring
        · have hmem : (WithLp.toLp 2 ![x0, ρ * Real.cos φ, ρ * Real.sin φ] : Vel) ∉ puncturedUnitBall 3 := by
            intro hm; exact hlt (hlt_iff.1 (by simpa [hnorm] using (mem_puncturedUnitBall.1 hm).1))
          simp only [Φ, Set.indicator_of_notMem hmem, if_neg hlt]
      simp_rw [hconst]
      rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [hlen, mul_comm]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hmρ : Measurable (fun ρ : ℝ => ENNReal.ofReal ρ *
        (if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0)) := by
      refine ENNReal.measurable_ofReal.mul (Measurable.ite ?_ ?_ measurable_const)
      · exact measurableSet_lt ((measurable_const.add (measurable_id.pow_const 2))) measurable_const
      · exact hG.comp (measurable_const.div (Real.continuous_sqrt.measurable.comp
          (measurable_const.add (measurable_id.pow_const 2))))
    exact lintegral_const_mul _ hmρ
  -- Step 4: Combine `(x0, ρ)` and apply `box_polar2` a second time!
  let Ψ : ℝ × ℝ → ℝ≥0∞ := fun q =>
    if 0 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 < 1 then
      ENNReal.ofReal q.2 * G (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2))
    else 0
  have hΨ : Measurable Ψ := by
    refine Measurable.ite ?_ ?_ measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const)
    · exact (ENNReal.measurable_ofReal.comp measurable_snd).mul
        (hG.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)))))
  have hstep4a : (∫⁻ x0 : ℝ, ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
        (if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0)) =
      ∫⁻ q : ℝ × ℝ, Ψ q := by
    rw [Measure.volume_eq_prod, lintegral_prod _ hΨ.aemeasurable]
    refine lintegral_congr fun x0 => ?_
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ => ?_
    by_cases hρ : 0 < ρ
    · rw [Set.indicator_of_mem hρ]
      by_cases hlt : x0 ^ 2 + ρ ^ 2 < 1
      · simp [Ψ, hρ, hlt]
      · simp [Ψ, hρ, hlt]
    · rw [Set.indicator_of_notMem hρ]
      simp [Ψ, hρ]
  have hstep4b : ∫⁻ q : ℝ × ℝ, Ψ q =
      ENNReal.ofReal (1 / 3 : ℝ) *
        ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * G (Real.cos θ) := by
    rw [box_polar2 Ψ hΨ]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        (∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r * Ψ (r * Real.cos θ, r * Real.sin θ)) =
        (Iio (1 : ℝ)).indicator (fun r => ENNReal.ofReal (r ^ 2) *
          ∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * G (Real.cos θ)) r := by
      intro r hr
      have hr0 : 0 < r := hr
      by_cases hlt : r < 1
      · rw [Set.indicator_of_mem hlt]
        have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r * Ψ (r * Real.cos θ, r * Real.sin θ) =
            (Ioi (0 : ℝ)).indicator (fun θ =>
              ENNReal.ofReal (r ^ 2) * (ENNReal.ofReal (Real.sin θ) * G (Real.cos θ))) θ := by
          intro θ hθ
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ; nlinarith
          have hr2_lt : r ^ 2 < 1 := by nlinarith
          by_cases hθ0 : 0 < θ
          · have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 hθ.2
            have hcond : 0 < r * Real.sin θ ∧ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1 :=
              ⟨mul_pos hr0 hsin, by rw [hsq]; exact hr2_lt⟩
            rw [Set.indicator_of_mem hθ0]
            simp only [Ψ, if_pos hcond, hsq, Real.sqrt_sq hr0.le]
            have hdiv : r * Real.cos θ / r = Real.cos θ := mul_div_cancel_left₀ _ hr0.ne'
            rw [hdiv, ← mul_assoc, ← ENNReal.ofReal_mul hr0.le,
              show r * (r * Real.sin θ) = r ^ 2 * Real.sin θ by ring,
              ENNReal.ofReal_mul (sq_nonneg r), mul_assoc]
          · have hsin : ¬ 0 < r * Real.sin θ := by
              have hle : Real.sin θ ≤ 0 := by
                rcases eq_or_lt_of_le (not_lt.1 hθ0) with rfl | hneg
                · simp
                · have := Real.sin_pos_of_pos_of_lt_pi (neg_pos.2 hneg) (by linarith [hθ.1])
                  rw [Real.sin_neg] at this; linarith
              nlinarith
            rw [Set.indicator_of_notMem hθ0]
            have hneg_cond : ¬ (0 < r * Real.sin θ ∧ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1) :=
              fun h => hsin h.1
            simp only [Ψ, hneg_cond, ↓reduceIte, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt, setLIntegral_indicator measurableSet_Ioi]
        have hset : Ioi (0 : ℝ) ∩ Ioo (-Real.pi) Real.pi = Ioo 0 Real.pi := by
          ext θ; simp only [mem_inter_iff, mem_Ioo, mem_Ioi]; constructor
          · rintro ⟨h3, ⟨_, h2⟩⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨by linarith [Real.pi_pos], h2⟩⟩
        rw [hset, lintegral_const_mul (ENNReal.ofReal (r ^ 2))
          (f := fun θ : ℝ => ENNReal.ofReal (Real.sin θ) * G (Real.cos θ))
          ((ENNReal.measurable_ofReal.comp Real.continuous_sin.measurable).mul
            (hG.comp Real.continuous_cos.measurable))]
      · rw [Set.indicator_of_notMem hlt]
        have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r * Ψ (r * Real.cos θ, r * Real.sin θ) = 0 := by
          intro θ _
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have := Real.cos_sq_add_sin_sq θ; nlinarith
          have hge : ¬ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1 := by
            rw [hsq]; nlinarith [not_lt.1 hlt]
          have hneg_cond : ¬ (0 < r * Real.sin θ ∧ (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 1) :=
            fun h => hge h.2
          simp only [Ψ, hneg_cond, ↓reduceIte, mul_zero]
        rw [setLIntegral_congr_fun measurableSet_Ioo hpt, lintegral_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner, setLIntegral_indicator measurableSet_Iio,
      inter_comm, Ioi_inter_Iio,
      lintegral_mul_const _ (f := fun r : ℝ => ENNReal.ofReal (r ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)),
      lintegral_Ioo_sq]
  -- Step 5: 1D substitution `u = cos θ` on `(0, π)`
  have hstep5 : (∫⁻ θ in Ioo (0 : ℝ) Real.pi, ENNReal.ofReal (Real.sin θ) * G (Real.cos θ)) =
      ∫⁻ u in Ioo (-1 : ℝ) 1, G u := by
    have himg : Real.cos '' Ioo (0 : ℝ) Real.pi = Ioo (-1 : ℝ) 1 := by
      ext u
      simp only [mem_image, mem_Ioo]
      constructor
      · rintro ⟨θ, ⟨h1, h2⟩, rfl⟩
        exact ⟨by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi h1.le le_rfl h2, Real.cos_pi],
               by linarith [Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2.le h1, Real.cos_zero]⟩
      · rintro ⟨h1, h2⟩
        refine ⟨Real.arccos u, ⟨?_, ?_⟩, Real.cos_arccos h1.le h2.le⟩
        · exact Real.arccos_pos.2 h2
        · exact Real.arccos_lt_pi.2 h1
    have hinj : Set.InjOn Real.cos (Ioo (0 : ℝ) Real.pi) :=
      Real.strictAntiOn_cos.injOn.mono Ioo_subset_Icc_self
    have hderiv : ∀ θ ∈ Ioo (0 : ℝ) Real.pi, HasDerivWithinAt Real.cos (-Real.sin θ) (Ioo 0 Real.pi) θ :=
      fun θ _ => (Real.hasDerivAt_cos θ).hasDerivWithinAt
    rw [← himg, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj G]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    rw [abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)]
  -- Assemble Steps 1–5
  rw [hstep2]
  simp_rw [hstep3]
  have hm_x0 : Measurable (fun x0 : ℝ => ∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal ρ *
      (if x0 ^ 2 + ρ ^ 2 < 1 then G (x0 / Real.sqrt (x0 ^ 2 + ρ ^ 2)) else 0)) := by
    have hm' : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal q.2 *
        (if q.1 ^ 2 + q.2 ^ 2 < 1 then G (q.1 / Real.sqrt (q.1 ^ 2 + q.2 ^ 2)) else 0)) := by
      refine (ENNReal.measurable_ofReal.comp measurable_snd).mul (Measurable.ite ?_ ?_ measurable_const)
      · exact measurableSet_lt ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2)) measurable_const
      · exact hG.comp (measurable_fst.div (Real.continuous_sqrt.measurable.comp
          ((measurable_fst.pow_const 2).add (measurable_snd.pow_const 2))))
    exact hm'.lintegral_prod_right'
  rw [lintegral_const_mul _ hm_x0, hstep4a, hstep4b, hstep5, Nat.cast_ofNat]
  rw [← mul_assoc, ← mul_assoc, mul_comm (ENNReal.ofReal (3 : ℝ)) (ENNReal.ofReal (2 * Real.pi)),
    mul_assoc (ENNReal.ofReal (2 * Real.pi)), ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

/-- Archimedes: the marginal of the sphere measure along an axis is `2π du` on `[-1, 1]`. -/
private lemma box_arch (v : Vel) (hv : v ≠ 0) (k : ℝ → ℝ≥0∞) (hk : Measurable k) :
    ∫⁻ σ : Vel, k (inner ℝ v σ) ∂(sphereSurfaceMeasure 3) ≤
      ENNReal.ofReal (2 * Real.pi / ‖v‖) * ∫⁻ t : ℝ, k t := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hnorm : ‖v‖ = ‖‖v‖ • e1‖ := by
    rw [norm_smul, norm_e1, norm_norm, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R v = ‖v‖ • e1 :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  -- `R` preserves `sphereSurfaceMeasure 3`
  have hR_sph : MeasurePreserving R (sphereSurfaceMeasure 3) (sphereSurfaceMeasure 3) := by
    refine ⟨R.continuous.measurable, ?_⟩
    have hπ : Measurable (fun x : Vel => ‖x‖⁻¹ • x) := continuous_norm.measurable.inv.smul measurable_id
    have hsmul : Measure.map R (ENNReal.ofReal ((3 : ℕ) : ℝ) •
        (volume.restrict (puncturedUnitBall 3)).map (fun x : Vel => ‖x‖⁻¹ • x)) =
      ENNReal.ofReal ((3 : ℕ) : ℝ) •
        Measure.map R ((volume.restrict (puncturedUnitBall 3)).map (fun x : Vel => ‖x‖⁻¹ • x)) := by
      ext s hs
      simp [Measure.map_apply R.continuous.measurable hs]
    have hcomm : (⇑R ∘ fun x : Vel => ‖x‖⁻¹ • x) = ((fun x : Vel => ‖x‖⁻¹ • x) ∘ ⇑R) := by
      funext x; simp [R.map_smul, R.norm_map]
    have hres : Measure.map R (volume.restrict (puncturedUnitBall 3)) =
        volume.restrict (puncturedUnitBall 3) := by
      have hpre : R ⁻¹' puncturedUnitBall 3 = puncturedUnitBall 3 := by
        ext x
        simp only [mem_preimage, mem_puncturedUnitBall, R.norm_map]
        exact ⟨fun h => ⟨h.1, fun hx => h.2 (by rw [hx, map_zero])⟩,
               fun h => ⟨h.1, fun hx => h.2 (R.injective (by rw [hx, map_zero]))⟩⟩
      have hms : MeasurableSet (puncturedUnitBall 3) := by
        rw [puncturedUnitBall_def]
        exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton (0 : Vel)).compl
      ext s hs
      rw [Measure.map_apply R.continuous.measurable hs, Measure.restrict_apply (R.continuous.measurable hs),
        Measure.restrict_apply hs]
      conv_lhs => rw [← hpre, ← Set.preimage_inter]
      rw [← Measure.map_apply R.continuous.measurable (hs.inter hms), R.measurePreserving.map_eq]
    rw [sphereSurfaceMeasure_def, hsmul, Measure.map_map R.continuous.measurable hπ, hcomm,
      ← Measure.map_map hπ R.continuous.measurable, hres]
  have hrot : (∫⁻ σ : Vel, k (inner ℝ v σ) ∂(sphereSurfaceMeasure 3)) =
      ∫⁻ σ : Vel, k (‖v‖ * σ 0) ∂(sphereSurfaceMeasure 3) := by
    have hpt : ∀ σ : Vel, k (inner ℝ v σ) = k (‖v‖ * (R σ) 0) := by
      intro σ
      have h1 : (inner ℝ v σ : ℝ) = inner ℝ (R v) (R σ) := (R.inner_map_map v σ).symm
      rw [h1, hR, real_inner_smul_left]
      have he1 : (inner ℝ e1 (R σ) : ℝ) = (R σ) 0 := by
        unfold e1; simp [EuclideanSpace.inner_single_left]
      rw [he1]
    simp_rw [hpt]
    have hmk : Measurable (fun σ : Vel => k (‖v‖ * σ 0)) :=
      hk.comp (measurable_const_mul ‖v‖ |>.comp (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).measurable)
    exact hR_sph.lintegral_comp hmk
  have hscale : ∫⁻ u : ℝ, k (‖v‖ * u) = ENNReal.ofReal ‖v‖⁻¹ * ∫⁻ t : ℝ, k t := by
    have himg : (fun u : ℝ => ‖v‖ * u) '' Set.univ = Set.univ := by
      ext t; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨‖v‖⁻¹ * t, by field_simp [hv_pos.ne']⟩
    have hinj : Set.InjOn (fun u : ℝ => ‖v‖ * u) Set.univ :=
      (mul_right_injective₀ hv_pos.ne').injOn
    have hderiv : ∀ u ∈ Set.univ, HasDerivWithinAt (fun u : ℝ => ‖v‖ * u) ‖v‖ Set.univ u := by
      intro u _
      have hd : HasDerivAt (fun y : ℝ => ‖v‖ * y) ‖v‖ u := by
        simpa [mul_one] using (hasDerivAt_id u).const_mul ‖v‖
      exact hd.hasDerivWithinAt
    have h1 := lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hderiv hinj k
    rw [himg, Measure.restrict_univ] at h1
    simp only [abs_of_pos hv_pos] at h1
    rw [lintegral_const_mul (ENNReal.ofReal ‖v‖) (f := fun u : ℝ => k (‖v‖ * u))
      (hk.comp (measurable_const_mul ‖v‖))] at h1
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hv_pos.le), inv_mul_cancel₀ hv_pos.ne',
      ENNReal.ofReal_one, one_mul]
  rw [hrot, sphere_marginal_e1 (fun u => k (‖v‖ * u)) (hk.comp (measurable_const_mul ‖v‖))]
  calc ENNReal.ofReal (2 * Real.pi) * ∫⁻ u in Ioo (-1 : ℝ) 1, k (‖v‖ * u)
      ≤ ENNReal.ofReal (2 * Real.pi) * ∫⁻ u : ℝ, k (‖v‖ * u) :=
        mul_le_mul_right (setLIntegral_le_lintegral _ _) _
    _ = ENNReal.ofReal (2 * Real.pi) * (ENNReal.ofReal ‖v‖⁻¹ * ∫⁻ t : ℝ, k t) := by
        rw [hscale]
    _ = ENNReal.ofReal (2 * Real.pi / ‖v‖) * ∫⁻ t : ℝ, k t := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), div_eq_mul_inv]

/-! ### Measurability and one-dimensional helpers -/

private lemma mInner {α : Type*} [MeasurableSpace α] {f g : α → Vel}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun x => (inner ℝ (f x) (g x) : ℝ)) := by
  first
    | exact ((continuous_fst.inner continuous_snd :
        Continuous (fun p : Vel × Vel => (inner ℝ p.1 p.2 : ℝ))).measurable).comp (hf.prodMk hg)

private lemma mVec {α : Type*} [MeasurableSpace α] {f g h : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hh : Measurable h) :
    Measurable (fun x => (WithLp.toLp 2 ![f x, g x, h x] : Vel)) := by
  first
    | refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.2 fun i => ?_)
      fin_cases i
      · exact hf
      · exact hg
      · exact hh

private lemma mWeight (q : ℝ) : Measurable (weightQ0 q) := by
  first
    | unfold weightQ0
      exact ((measurable_norm.pow_const 2).const_mul q).exp

private lemma weight_pos (q : ℝ) (v : Vel) : 0 < weightQ0 q v := by
  unfold weightQ0
  exact Real.exp_pos _

private lemma neg_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (ν : Measure E) [ν.IsAddHaarMeasure] :
    MeasurePreserving (fun x : E => -x) ν ν := by
  first
    | have hm : Measurable (fun x : E => -x) := continuous_neg.measurable
      refine ⟨hm, ?_⟩
      ext s hs
      have h := Measure.addHaar_preimage_smul ν (r := (-1 : ℝ)) (by norm_num) s
      have hset : (fun x : E => -x) ⁻¹' s = (fun x : E => (-1 : ℝ) • x) ⁻¹' s := by
        ext x
        simp
      rw [Measure.map_apply hm hs, hset]
      refine h.trans ?_
      simp [abs_inv, abs_pow]

private lemma lint_neg (f : ℝ → ℝ≥0∞) : ∫⁻ x : ℝ, f (-x) = ∫⁻ x : ℝ, f x := by
  first
    | exact (neg_inv (volume : Measure ℝ)).lintegral_comp_emb
        (MeasurableEquiv.neg ℝ).measurableEmbedding f

private lemma lint_sub (a : ℝ) (f : ℝ → ℝ≥0∞) : ∫⁻ x : ℝ, f (a - x) = ∫⁻ x : ℝ, f x := by
  first
    | have h1 := lint_neg (fun x : ℝ => f (a + x))
      have h2 := lintegral_add_left_eq_self (μ := (volume : Measure ℝ)) f a
      simp only [← sub_eq_add_neg] at h1
      exact h1.trans h2

private lemma lint_subV (a : Vel) (f : Vel → ℝ≥0∞) : ∫⁻ x : Vel, f (a - x) = ∫⁻ x : Vel, f x := by
  first
    | have h1 := (neg_inv (volume : Measure Vel)).lintegral_comp_emb
        (MeasurableEquiv.neg Vel).measurableEmbedding (fun x : Vel => f (a + x))
      have h2 := lintegral_add_left_eq_self (μ := (volume : Measure Vel)) f a
      simp only [← sub_eq_add_neg] at h1
      exact h1.trans h2

private lemma half_line (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t : ℝ, f t = ∫⁻ t in Ioi (0 : ℝ), (f t + f (-t)) := by
  first
    | have h := lint_neg (fun t : ℝ => (Iio (0 : ℝ)).indicator f t)
      have hneg : ∫⁻ t in Ioi (0 : ℝ), f (-t) = ∫⁻ t in Iio (0 : ℝ), f t := by
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Iio, ← h]
        refine lintegral_congr fun t => ?_
        by_cases ht : 0 < t
        · simp [Set.indicator, ht]
        · simp [Set.indicator, ht]
      have h2 : (∫⁻ t in Ioi (0 : ℝ), f t) + ∫⁻ t in (Ioi (0 : ℝ))ᶜ, f t = ∫⁻ t : ℝ, f t :=
        lintegral_add_compl f measurableSet_Ioi
      have h3 : ∫⁻ t in (Ioi (0 : ℝ))ᶜ, f t = ∫⁻ t in Iio (0 : ℝ), f t := by
        rw [Set.compl_Ioi, Measure.restrict_congr_set (Iio_ae_eq_Iic (μ := (volume : Measure ℝ)))]
      rw [lintegral_add_left hf, hneg, ← h2, h3]

private lemma swap_ab (Ψ : ℝ → ℝ → ℝ≥0∞) (hΨ : Measurable (Function.uncurry Ψ))
    (h : ∀ a b, Ψ (-a) b = Ψ a (-b)) :
    ∫⁻ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Ψ a b = ∫⁻ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Ψ b a := by
  first
    | have m1 : Measurable fun a : ℝ => ∫⁻ b in Ioi (0 : ℝ), Ψ a b := hΨ.lintegral_prod_right'
      have m2 : Measurable fun a : ℝ => ∫⁻ b in Ioi (0 : ℝ), Ψ b a := hΨ.lintegral_prod_left'
      have e1 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), Ψ a b =
          ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), Ψ b a :=
        lintegral_lintegral_swap hΨ.aemeasurable
      have e2 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), Ψ (-a) b =
          ∫⁻ a in Ioi (0 : ℝ), ∫⁻ b in Ioi (0 : ℝ), Ψ b (-a) := by
        have e3 : ∀ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Ψ (-a) b = ∫⁻ b in Ioi (0 : ℝ), Ψ a (-b) :=
          fun a => lintegral_congr fun b => h a b
        rw [lintegral_congr e3]
        have hm : Measurable (Function.uncurry fun a b : ℝ => Ψ a (-b)) :=
          hΨ.comp (measurable_fst.prodMk measurable_snd.neg)
        exact lintegral_lintegral_swap (f := fun a b : ℝ => Ψ a (-b)) hm.aemeasurable
      rw [half_line _ m1, half_line _ m2, lintegral_add_left m1, lintegral_add_left m2, e1, e2]

private lemma lin_exp {c : ℝ} (hc : 0 < c) (r : ℝ) :
    r * Real.exp (-(c / 2) * r ^ 2) ≤ (1 + 4 / c) * Real.exp (-(c / 4) * r ^ 2) := by
  first
    | have h1 : Real.exp (-(c / 2) * r ^ 2) =
          Real.exp (-(c / 4) * r ^ 2) * Real.exp (-(c / 4) * r ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hpos := Real.exp_pos (-(c / 4) * r ^ 2)
      have h4 : 0 < 4 / c := by positivity
      have h3 : r ≤ (1 + 4 / c) * Real.exp ((c / 4) * r ^ 2) := by
        have h5 := Real.add_one_le_exp ((c / 4) * r ^ 2)
        have h6 : 4 / c * ((c / 4) * r ^ 2) = r ^ 2 := by field_simp <;> ring
        have h7 : (1 + 4 / c) * ((c / 4) * r ^ 2 + 1) ≤
            (1 + 4 / c) * Real.exp ((c / 4) * r ^ 2) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
        have h8 : 0 ≤ (c / 4) * r ^ 2 := by positivity
        nlinarith [sq_nonneg (r - 1), sq_nonneg r]
      have h9 : Real.exp ((c / 4) * r ^ 2) * Real.exp (-(c / 4) * r ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : (c / 4) * r ^ 2 + -(c / 4) * r ^ 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have h10 : r * Real.exp (-(c / 4) * r ^ 2) ≤ 1 + 4 / c := by
        calc r * Real.exp (-(c / 4) * r ^ 2)
            ≤ ((1 + 4 / c) * Real.exp ((c / 4) * r ^ 2)) * Real.exp (-(c / 4) * r ^ 2) :=
              mul_le_mul_of_nonneg_right h3 hpos.le
          _ = 1 + 4 / c := by rw [mul_assoc, h9, mul_one]
      calc r * Real.exp (-(c / 2) * r ^ 2)
          = (r * Real.exp (-(c / 4) * r ^ 2)) * Real.exp (-(c / 4) * r ^ 2) := by
            rw [h1]; ring
        _ ≤ (1 + 4 / c) * Real.exp (-(c / 4) * r ^ 2) :=
            mul_le_mul_of_nonneg_right h10 hpos.le

/-! ### Rotations and Cartesian coordinates on `Vel` -/

private lemma vol_iso (R : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving (fun x : Vel => R x) volume volume := by
  first
    | have hm : Measurable (fun x : Vel => R x) := R.continuous.measurable
      have key : ∀ s : Set Vel, volume ((fun x : Vel => R x) ⁻¹' s) =
          ENNReal.ofReal |LinearMap.det (R.toLinearEquiv.symm : Vel →ₗ[ℝ] Vel)| * volume s :=
        fun s => Measure.addHaar_preimage_linearEquiv volume R.toLinearEquiv s
      have hb : (fun x : Vel => R x) ⁻¹' Metric.ball (0 : Vel) 1 = Metric.ball (0 : Vel) 1 := by
        ext x
        simp [mem_ball_zero_iff]
      have h1 := key (Metric.ball (0 : Vel) 1)
      rw [hb] at h1
      have h0 : volume (Metric.ball (0 : Vel) 1) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : Vel) one_pos).ne'
      have ht : volume (Metric.ball (0 : Vel) 1) ≠ ⊤ := measure_ball_lt_top.ne
      have hk := (ENNReal.mul_eq_right h0 ht).1 h1.symm
      refine ⟨hm, ?_⟩
      ext s hs
      rw [Measure.map_apply hm hs, key, hk, one_mul]

private lemma exists_rot {σ : Vel} (hσ : ‖σ‖ = 1) : ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R e1 = σ := by
  first
    | exact ⟨Submodule.reflection (Submodule.span ℝ {e1 - σ})ᗮ,
        Submodule.reflection_sub (by rw [norm_e1, hσ])⟩

private lemma lintegral_coord (F : Vel → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : Vel, F x =
      ∫⁻ s : ℝ, ∫⁻ y : ℝ × ℝ, F (WithLp.toLp 2 ![s, y.1, y.2]) := by
  first
    | have h := box_toLp.comp
        ((MeasurePreserving.symm _ (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)).comp
          ((MeasurePreserving.id (volume : Measure ℝ)).prod
            (MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ))))
      have hm : Measurable fun p : ℝ × (ℝ × ℝ) =>
          F (WithLp.toLp 2 ![p.1, p.2.1, p.2.2]) :=
        hF.comp (mVec measurable_fst (measurable_fst.comp measurable_snd)
          (measurable_snd.comp measurable_snd))
      refine (h.lintegral_comp hF).symm.trans ?_
      refine Eq.trans ?_ (lintegral_prod _ hm.aemeasurable)
      refine lintegral_congr fun p => ?_
      refine congrArg F ?_
      ext i
      fin_cases i <;> (first | rfl | simp)

private lemma coord_inner (s a b : ℝ) :
    (inner ℝ (WithLp.toLp 2 ![s, a, b] : Vel) e1 : ℝ) = s := by
  first
    | simp [e1, EuclideanSpace.inner_single_right]

private lemma coord_norm (s a b : ℝ) :
    ‖(WithLp.toLp 2 ![s, a, b] : Vel)‖ ^ 2 = s ^ 2 + a ^ 2 + b ^ 2 := by
  first
    | rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      (first | rfl | simp)

private lemma gauss2 {c : ℝ} (hc : 0 < c) :
    ∫⁻ y : ℝ × ℝ, ENNReal.ofReal (Real.exp (-c * (y.1 ^ 2 + y.2 ^ 2))) =
      ENNReal.ofReal (Real.pi / c) := by
  first
    | have e : ∀ y : ℝ × ℝ, ENNReal.ofReal (Real.exp (-c * (y.1 ^ 2 + y.2 ^ 2))) =
          ENNReal.ofReal (Real.exp (-c * y.1 ^ 2)) *
            ENNReal.ofReal (Real.exp (-c * y.2 ^ 2)) := by
        intro y
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-c * t ^ 2)) := by fun_prop
      rw [lintegral_congr e]
      refine (lintegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
        hm.aemeasurable hm.aemeasurable).trans ?_
      rw [box_gauss c hc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        Real.mul_self_sqrt (by positivity)]

/-- Integration over the planes orthogonal to a unit vector. -/
private lemma slice {σ : Vel} (hσ : ‖σ‖ = 1) (Φ : ℝ → ℝ≥0∞) (hΦ : Measurable Φ)
    {c : ℝ} (hc : 0 < c) :
    ∫⁻ x : Vel, Φ (inner ℝ x σ) *
        ENNReal.ofReal (Real.exp (-c * (‖x‖ ^ 2 - (inner ℝ x σ) ^ 2))) =
      ENNReal.ofReal (Real.pi / c) * ∫⁻ t : ℝ, Φ t := by
  first
    | have hmeas : ∀ τ : Vel, Measurable fun x : Vel => Φ (inner ℝ x τ) *
          ENNReal.ofReal (Real.exp (-c * (‖x‖ ^ 2 - (inner ℝ x τ) ^ 2))) := by
        intro τ
        have hi : Measurable fun x : Vel => (inner ℝ x τ : ℝ) :=
          mInner measurable_id measurable_const
        exact (hΦ.comp hi).mul
          ((((measurable_norm.pow_const 2).sub (hi.pow_const 2)).const_mul (-c)).exp).ennreal_ofReal
      obtain ⟨R, hR⟩ := exists_rot hσ
      have e1' : ∀ x : Vel, (inner ℝ (R x) σ : ℝ) = inner ℝ x e1 := fun x => by
        rw [← hR, R.inner_map_map]
      refine ((vol_iso R).lintegral_comp (hmeas σ)).symm.trans ?_
      simp only [e1', R.norm_map]
      rw [lintegral_coord _ (hmeas e1)]
      simp only [coord_inner, coord_norm]
      have e : ∀ s a b : ℝ, s ^ 2 + a ^ 2 + b ^ 2 - s ^ 2 = a ^ 2 + b ^ 2 := by
        intro s a b; ring
      simp only [e]
      have hg : Measurable fun y : ℝ × ℝ =>
          ENNReal.ofReal (Real.exp (-c * (y.1 ^ 2 + y.2 ^ 2))) := by fun_prop
      have e2 : ∀ s : ℝ, ∫⁻ y : ℝ × ℝ, Φ s *
          ENNReal.ofReal (Real.exp (-c * (y.1 ^ 2 + y.2 ^ 2))) =
          Φ s * ENNReal.ofReal (Real.pi / c) := fun s => by
        rw [lintegral_const_mul _ hg, gauss2 hc]
      rw [lintegral_congr e2, lintegral_mul_const _ hΦ, mul_comm]

private lemma gaussV {b : ℝ} (hb : 0 < b) :
    ∫⁻ x : Vel, ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) < ⊤ := by
  first
    | have hm : Measurable fun t : ℝ => ENNReal.ofReal (Real.exp (-b * t ^ 2)) := by fun_prop
      have h := slice norm_e1 (fun t : ℝ => ENNReal.ofReal (Real.exp (-b * t ^ 2))) hm hb
      have e : ∀ x : Vel, ENNReal.ofReal (Real.exp (-b * ‖x‖ ^ 2)) =
          ENNReal.ofReal (Real.exp (-b * (inner ℝ x e1) ^ 2)) *
            ENNReal.ofReal (Real.exp (-b * (‖x‖ ^ 2 - (inner ℝ x e1) ^ 2))) := by
        intro x
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
        congr 2
        ring
      rw [lintegral_congr e, h, box_gauss b hb]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-! ### The involution on the sphere that exchanges `v'` and `v_*'` -/

private lemma sphere_lint (f : Vel → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ σ : Vel, f σ ∂(sphereSurfaceMeasure 3) =
      ENNReal.ofReal ((3 : ℕ) : ℝ) *
        ∫⁻ x : Vel, (puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x)) x := by
  first
    | have hp : Measurable fun x : Vel => ‖x‖⁻¹ • x := measurable_norm.inv.smul measurable_id
      have hs : MeasurableSet (puncturedUnitBall 3) := by
        rw [puncturedUnitBall_def]
        exact measurableSet_ball.diff (measurableSet_singleton 0)
      rw [sphereSurfaceMeasure_def, lintegral_smul_measure, lintegral_map hf hp,
        lintegral_indicator hs, smul_eq_mul]

/-- Scalar and vector identities behind the involution. -/
private lemma swap_geo {R : Vel ≃ₗᵢ[ℝ] Vel} {w : Vel} {n : ℝ} (hw : w = n • R e1)
    {a b x2 x3 : ℝ} (hcs : x2 ^ 2 + x3 ^ 2 = b ^ 2) (hN : 0 < a ^ 2 + b ^ 2) :
    let x : Vel := R (WithLp.toLp 2 ![a, x2, x3])
    ‖x‖ ^ 2 = a ^ 2 + b ^ 2 ∧
    (inner ℝ w (‖x‖⁻¹ • x) : ℝ) = ‖x‖⁻¹ * (n * a) ∧
    (inner ℝ w (‖x‖⁻¹ • x) : ℝ) • (‖x‖⁻¹ • x) =
      R ((n / (a ^ 2 + b ^ 2)) • WithLp.toLp 2 ![a ^ 2, a * x2, a * x3]) ∧
    w - (inner ℝ w (‖x‖⁻¹ • x) : ℝ) • (‖x‖⁻¹ • x) =
      R ((n / (a ^ 2 + b ^ 2)) • WithLp.toLp 2 ![b ^ 2, -(a * x2), -(a * x3)]) := by
  first
    | intro x
      have hxd : x = R (WithLp.toLp 2 ![a, x2, x3]) := rfl
      have h1 : ‖x‖ ^ 2 = a ^ 2 + b ^ 2 := by
        rw [hxd, R.norm_map, coord_norm, ← hcs]; ring
      have h2' : (inner ℝ w x : ℝ) = n * a := by
        rw [hw, hxd, real_inner_smul_left, R.inner_map_map, real_inner_comm, coord_inner]
      have h2 : (inner ℝ w (‖x‖⁻¹ • x) : ℝ) = ‖x‖⁻¹ * (n * a) := by
        rw [real_inner_smul_right, h2']
      have hx : ‖x‖ ≠ 0 := by
        intro h
        rw [h] at h1
        nlinarith
      have hsc : ‖x‖⁻¹ * (n * a) * ‖x‖⁻¹ = n / (a ^ 2 + b ^ 2) * a := by
        rw [← h1]; field_simp <;> ring
      have h3 : (inner ℝ w (‖x‖⁻¹ • x) : ℝ) • (‖x‖⁻¹ • x) =
          R ((n / (a ^ 2 + b ^ 2)) • WithLp.toLp 2 ![a ^ 2, a * x2, a * x3]) := by
        rw [h2, smul_smul, hsc]
        change (n / (a ^ 2 + b ^ 2) * a) • R (WithLp.toLp 2 ![a, x2, x3]) = _
        rw [← R.map_smul]
        refine congrArg R ?_
        ext i
        fin_cases i <;> simp <;> ring
      refine ⟨h1, h2, h3, ?_⟩
      rw [h3, hw, ← R.map_smul, ← R.map_sub]
      refine congrArg R ?_
      have hN' : a ^ 2 + b ^ 2 ≠ 0 := hN.ne'
      ext i
      fin_cases i
      · simp [e1]
        field_simp <;> ring
      · simp [e1]
      · simp [e1]
private lemma swap_sphere (w : Vel) (F : Vel → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ w σ| * F ((inner ℝ w σ : ℝ) • σ)
        ∂(sphereSurfaceMeasure 3) =
      ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ w σ| * F (w - (inner ℝ w σ : ℝ) • σ)
        ∂(sphereSurfaceMeasure 3) := by
  first
    | by_cases hw0 : w = 0
      · simp [hw0]
      have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
      obtain ⟨R, hR⟩ := exists_rot (σ := ‖w‖⁻¹ • w) (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
      have hw : w = ‖w‖ • R e1 := by
        rw [hR, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
      have mi : Measurable fun σ : Vel => (inner ℝ w σ : ℝ) :=
        mInner measurable_const measurable_id
      have ma : Measurable fun σ : Vel => ENNReal.ofReal |inner ℝ w σ| :=
        (continuous_abs.measurable.comp mi).ennreal_ofReal
      have mp : Measurable fun σ : Vel => (inner ℝ w σ : ℝ) • σ := mi.smul measurable_id
      have m1 : Measurable fun σ : Vel => ENNReal.ofReal |inner ℝ w σ| *
          F ((inner ℝ w σ : ℝ) • σ) := ma.mul (hF.comp mp)
      have m2 : Measurable fun σ : Vel => ENNReal.ofReal |inner ℝ w σ| *
          F (w - (inner ℝ w σ : ℝ) • σ) := ma.mul (hF.comp (measurable_const.sub mp))
      let P : ℝ → ℝ → ℝ → ℝ≥0∞ := fun a b φ =>
        if 0 < a ^ 2 + b ^ 2 ∧ a ^ 2 + b ^ 2 < 1 then
          ENNReal.ofReal (‖w‖ / Real.sqrt (a ^ 2 + b ^ 2)) *
            F (R ((‖w‖ / (a ^ 2 + b ^ 2)) •
              WithLp.toLp 2 ![a ^ 2, a * b * Real.cos φ, a * b * Real.sin φ]))
        else 0
      let Ψ : ℝ → ℝ → ℝ≥0∞ := fun a b =>
        ENNReal.ofReal |a * b| * ∫⁻ φ in Ioo (-Real.pi) Real.pi, P a b φ
      have hP : Measurable fun z : (ℝ × ℝ) × ℝ => P z.1.1 z.1.2 z.2 := by
        have hs : Measurable fun z : (ℝ × ℝ) × ℝ => z.1.1 ^ 2 + z.1.2 ^ 2 := by fun_prop
        refine Measurable.ite
          ((measurableSet_lt measurable_const hs).inter (measurableSet_lt hs measurable_const))
          ?_ measurable_const
        refine (measurable_const.div hs.sqrt).ennreal_ofReal.mul
          (hF.comp (R.continuous.measurable.comp ((measurable_const.div hs).smul ?_)))
        exact mVec (by fun_prop) (by fun_prop) (by fun_prop)
      have hΨ : Measurable (Function.uncurry Ψ) := by
        have h1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal |z.1 * z.2| :=
          (continuous_abs.measurable.comp (measurable_fst.mul measurable_snd)).ennreal_ofReal
        exact h1.mul hP.lintegral_prod_right'
      have hsym : ∀ a b, Ψ (-a) b = Ψ a (-b) := by
        intro a b
        simp only [Ψ, P, neg_sq, neg_mul, mul_neg]
      have hs : MeasurableSet (puncturedUnitBall 3) := by
        rw [puncturedUnitBall_def]
        exact measurableSet_ball.diff (measurableSet_singleton 0)
      have hp : Measurable fun x : Vel => ‖x‖⁻¹ • x := measurable_norm.inv.smul measurable_id
      -- reduction of a sphere integral to the coordinates `(a, b, φ)`
      have red : ∀ f : Vel → ℝ≥0∞, Measurable f → ∀ Θ : ℝ → ℝ → ℝ≥0∞,
          (∀ a b : ℝ, 0 < b → ∫⁻ φ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal b *
            (puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x))
              (R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ])) = Θ a b) →
          ∫⁻ x : Vel, (puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x)) x =
            ∫⁻ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Θ a b := by
        intro f hf Θ hΘ
        have hi : Measurable ((puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x))) :=
          (hf.comp hp).indicator hs
        refine ((vol_iso R).lintegral_comp hi).symm.trans ?_
        have hiR : Measurable fun z : Vel =>
            (puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x)) (R z) :=
          hi.comp R.continuous.measurable
        refine (lintegral_coord _ hiR).trans ?_
        refine lintegral_congr fun a => ?_
        have hiRv : Measurable fun y : ℝ × ℝ =>
            (puncturedUnitBall 3).indicator (fun x : Vel => f (‖x‖⁻¹ • x))
              (R (WithLp.toLp 2 ![a, y.1, y.2])) :=
          hiR.comp (mVec measurable_const measurable_fst measurable_snd)
        refine (box_polar2 _ hiRv).trans ?_
        exact setLIntegral_congr_fun measurableSet_Ioi fun b hb => hΘ a b hb
      -- pointwise identities
      have pt : ∀ a b φ : ℝ, 0 < b →
          (ENNReal.ofReal b * (puncturedUnitBall 3).indicator (fun x : Vel =>
              (fun σ : Vel => ENNReal.ofReal |inner ℝ w σ| * F ((inner ℝ w σ : ℝ) • σ))
                (‖x‖⁻¹ • x))
              (R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ])) =
            ENNReal.ofReal |a * b| * P a b φ) ∧
          (ENNReal.ofReal b * (puncturedUnitBall 3).indicator (fun x : Vel =>
              (fun σ : Vel => ENNReal.ofReal |inner ℝ w σ| * F (w - (inner ℝ w σ : ℝ) • σ))
                (‖x‖⁻¹ • x))
              (R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ])) =
            ENNReal.ofReal |b * -a| * P b (-a) φ) := by
        intro a b φ hb
        have hN : 0 < a ^ 2 + b ^ 2 := by positivity
        have hcs : (b * Real.cos φ) ^ 2 + (b * Real.sin φ) ^ 2 = b ^ 2 := by
          have := Real.cos_sq_add_sin_sq φ
          calc (b * Real.cos φ) ^ 2 + (b * Real.sin φ) ^ 2
              = b ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
            _ = b ^ 2 := by rw [this, mul_one]
        obtain ⟨g1, g2, g3, g4⟩ := swap_geo hw hcs hN
        have hxn : ‖R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ])‖ =
            Real.sqrt (a ^ 2 + b ^ 2) := by
          rw [← g1, Real.sqrt_sq (norm_nonneg _)]
        have hsq : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.2 hN
        have hsq' := hsq.ne'
        have hba : b ^ 2 + (-a) ^ 2 = a ^ 2 + b ^ 2 := by ring
        have hsc : ENNReal.ofReal b * ENNReal.ofReal
            |(Real.sqrt (a ^ 2 + b ^ 2))⁻¹ * (‖w‖ * a)| =
            ENNReal.ofReal |a * b| * ENNReal.ofReal (‖w‖ / Real.sqrt (a ^ 2 + b ^ 2)) := by
          rw [← ENNReal.ofReal_mul hb.le, ← ENNReal.ofReal_mul (abs_nonneg _)]
          congr 1
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hsq), abs_of_pos hn, abs_of_pos hb]
          field_simp <;> ring
        by_cases h1 : a ^ 2 + b ^ 2 < 1
        · have hmem : R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ]) ∈
              puncturedUnitBall 3 := by
            rw [mem_puncturedUnitBall]
            refine ⟨?_, ?_⟩
            · rw [hxn, Real.sqrt_lt' one_pos]
              simpa using h1
            · rw [← norm_pos_iff, hxn]
              exact hsq
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem]
          constructor
          · simp only [P]
            rw [if_pos ⟨hN, h1⟩]
            rw [g3, g2, hxn]
            refine (mul_assoc _ _ _).symm.trans ?_
            rw [hsc]
            refine (mul_assoc _ _ _).trans ?_
            have v1 : a * (b * Real.cos φ) = a * b * Real.cos φ := by ring
            have v2 : a * (b * Real.sin φ) = a * b * Real.sin φ := by ring
            rw [v1, v2]
          · simp only [P]
            rw [hba, if_pos ⟨hN, h1⟩]
            rw [g4, g2, hxn]
            refine (mul_assoc _ _ _).symm.trans ?_
            rw [hsc]
            refine (mul_assoc _ _ _).trans ?_
            have hab : |b * -a| = |a * b| := by
              rw [mul_neg, abs_neg, mul_comm]
            have v1 : -(a * (b * Real.cos φ)) = b * -a * Real.cos φ := by ring
            have v2 : -(a * (b * Real.sin φ)) = b * -a * Real.sin φ := by ring
            rw [hab, v1, v2]
        · have hmem : R (WithLp.toLp 2 ![a, b * Real.cos φ, b * Real.sin φ]) ∉
              puncturedUnitBall 3 := by
            rw [mem_puncturedUnitBall, not_and_or]
            left
            rw [hxn, Real.sqrt_lt' one_pos]
            simpa using h1
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem]
          constructor
          · simp only [P]
            rw [if_neg (fun h => h1 h.2)]
            simp
          · simp only [P]
            rw [hba, if_neg (fun h => h1 h.2)]
            simp
      have r1 := red _ m1 Ψ (fun a b hb => by
        refine (lintegral_congr fun φ => (pt a b φ hb).1).trans ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      have r2 := red _ m2 (fun a b => Ψ b (-a)) (fun a b hb => by
        refine (lintegral_congr fun φ => (pt a b φ hb).2).trans ?_
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      have r3 : ∫⁻ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Ψ b (-a) =
          ∫⁻ a : ℝ, ∫⁻ b in Ioi (0 : ℝ), Ψ b a :=
        lint_neg (fun a : ℝ => ∫⁻ b in Ioi (0 : ℝ), Ψ b a)
      rw [sphere_lint _ m1, sphere_lint _ m2]
      refine congrArg (fun z => ENNReal.ofReal ((3 : ℕ) : ℝ) * z) ?_
      exact r1.trans ((swap_ab Ψ hΨ hsym).trans (r3.symm.trans r2.symm))

/-! ### The gain term as a single iterated integral -/

private lemma mPost {α : Type*} [MeasurableSpace α] {v : Vel} {f s : α → Vel}
    (hf : Measurable f) (hs : Measurable s) :
    Measurable (fun x => elasticPostVel v (f x) (s x)) ∧
      Measurable (fun x => elasticPostVelStar v (f x) (s x)) := by
  first
    | have hi : Measurable fun x => (inner ℝ (v - f x) (s x) : ℝ) :=
        mInner (measurable_const.sub hf) hs
      refine ⟨?_, ?_⟩
      · simp only [elasticPostVel_apply]
        exact measurable_const.sub (hi.smul hs)
      · simp only [elasticPostVelStar_apply]
        exact hf.add (hi.smul hs)

private lemma gain_le {μ g : Vel → ℝ} (hμm : Measurable μ) (hμ0 : ∀ v, 0 ≤ μ v)
    (hg : Measurable g) (v : Vel) :
    ENNReal.ofReal |2 * boltzmannQPlus μ g v| ≤
      ∫⁻ x : Vel, ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ (v - x) σ| *
        (ENNReal.ofReal |g (elasticPostVel v x σ)| *
          ENNReal.ofReal (μ (elasticPostVelStar v x σ))) ∂(sphereSurfaceMeasure 3) := by
  first
    | have hx : ∀ x : Vel, ‖∫ σ : Vel, |inner ℝ (v - x) σ| *
          (μ (elasticPostVel v x σ) * g (elasticPostVelStar v x σ) +
            g (elasticPostVel v x σ) * μ (elasticPostVelStar v x σ))
            ∂(sphereSurfaceMeasure 3)‖ₑ ≤
          2 * ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ (v - x) σ| *
            (ENNReal.ofReal |g (elasticPostVel v x σ)| *
              ENNReal.ofReal (μ (elasticPostVelStar v x σ))) ∂(sphereSurfaceMeasure 3) := by
        intro x
        obtain ⟨p1, p2⟩ := mPost (v := v) (f := fun _ : Vel => x) (s := fun σ : Vel => σ)
          measurable_const measurable_id
        have pi' : Measurable fun σ : Vel => ENNReal.ofReal |inner ℝ (v - x) σ| :=
          (continuous_abs.measurable.comp
            (mInner measurable_const measurable_id)).ennreal_ofReal
        have pg : Measurable fun y : Vel => ENNReal.ofReal |g y| :=
          (continuous_abs.measurable.comp hg).ennreal_ofReal
        have mA : Measurable fun σ : Vel => ENNReal.ofReal |inner ℝ (v - x) σ| *
            (ENNReal.ofReal (μ (elasticPostVel v x σ)) *
              ENNReal.ofReal |g (elasticPostVelStar v x σ)|) :=
          pi'.mul ((hμm.comp p1).ennreal_ofReal.mul (pg.comp p2))
        have hF : Measurable fun u : Vel => ENNReal.ofReal (μ (v - u)) *
            ENNReal.ofReal |g (x + u)| :=
          (hμm.comp (measurable_const.sub measurable_id)).ennreal_ofReal.mul
            (pg.comp (measurable_const.add measurable_id))
        have hsw := swap_sphere (v - x) _ hF
        have hAB : ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ (v - x) σ| *
            (ENNReal.ofReal (μ (elasticPostVel v x σ)) *
              ENNReal.ofReal |g (elasticPostVelStar v x σ)|) ∂(sphereSurfaceMeasure 3) =
            ∫⁻ σ : Vel, ENNReal.ofReal |inner ℝ (v - x) σ| *
              (ENNReal.ofReal |g (elasticPostVel v x σ)| *
                ENNReal.ofReal (μ (elasticPostVelStar v x σ))) ∂(sphereSurfaceMeasure 3) := by
          refine hsw.trans (lintegral_congr fun σ => ?_)
          have a1 : v - (v - x - (inner ℝ (v - x) σ : ℝ) • σ) = elasticPostVelStar v x σ := by
            rw [elasticPostVelStar_apply]; abel
          have a2 : x + (v - x - (inner ℝ (v - x) σ : ℝ) • σ) = elasticPostVel v x σ := by
            rw [elasticPostVel_apply]; abel
          beta_reduce
          rw [a1, a2, mul_comm (ENNReal.ofReal (μ (elasticPostVelStar v x σ)))]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [two_mul]
        nth_rewrite 1 [← hAB]
        rw [← lintegral_add_left mA]
        refine lintegral_mono fun σ => ?_
        beta_reduce
        rw [← mul_add, Real.enorm_eq_ofReal_abs, abs_mul, abs_abs,
          ENNReal.ofReal_mul (abs_nonneg _)]
        refine mul_le_mul_right ?_ _
        rw [← ENNReal.ofReal_mul (hμ0 _), ← ENNReal.ofReal_mul (abs_nonneg _),
          ← ENNReal.ofReal_add (mul_nonneg (hμ0 _) (abs_nonneg _))
            (mul_nonneg (abs_nonneg _) (hμ0 _))]
        refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg (hμ0 _), abs_of_nonneg (hμ0 _)]
      rw [← Real.enorm_eq_ofReal_abs]
      unfold boltzmannQPlus
      rw [← mul_assoc, enorm_mul]
      have h2 : ‖(2 * (1 / 4 : ℝ))‖ₑ * 2 = 1 := by
        rw [Real.enorm_eq_ofReal_abs, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul (abs_nonneg _)]
        norm_num
      refine (mul_le_mul_right ((enorm_integral_le_lintegral_enorm _).trans
        (lintegral_mono hx)) _).trans ?_
      rw [lintegral_const_mul' _ _ (by norm_num), ← mul_assoc, h2, one_mul]

private lemma c_facts {θ q c : ℝ} (hθ : 0 < θ) (hc : c = 1 / (2 * θ) - q)
    (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ)) : 0 < c ∧ c ≤ q ∧ 0 < q := by
  first
    | have h2 : 1 / (2 * θ) = 2 * (1 / (4 * θ)) := by ring
      have h4 : 0 < 1 / (4 * θ) := by positivity
      refine ⟨by linarith, by linarith, by linarith⟩

/-- The exponent computation of Step 2. -/
private lemma gain_pointwise {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ))
    (v x : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    weightQ0 q v * μ (elasticPostVelStar v x σ) ≤
      A * (Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ x σ) ^ 2)) *
        Real.exp (-(2 * c) * (‖x‖ ^ 2 - (inner ℝ x σ) ^ 2)) *
          weightQ0 q (elasticPostVel v x σ)) := by
  first
    | obtain ⟨hc0, hcq, -⟩ := c_facts hθ hc hq1 hq2
      have hen := norm_sq_elasticPostVel_add_norm_sq v x hσ
      have hin : (inner ℝ (v - x) σ : ℝ) = inner ℝ v σ - inner ℝ x σ := inner_sub_left _ _ _
      have hst : ‖elasticPostVelStar v x σ‖ ^ 2 =
          ‖x‖ ^ 2 + (inner ℝ v σ) ^ 2 - (inner ℝ x σ) ^ 2 := by
        rw [elasticPostVelStar_apply, norm_add_sq_real, real_inner_smul_right, norm_smul, hσ,
          mul_one, Real.norm_eq_abs, sq_abs, hin]
        ring
      have hdiv : -(‖elasticPostVelStar v x σ‖ ^ 2) / (2 * θ) =
          -(c + q) * ‖elasticPostVelStar v x σ‖ ^ 2 := by
        rw [hc]; field_simp <;> ring
      rw [hμ, hdiv]
      unfold weightQ0
      rw [← Real.exp_add, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le
      have hx0 : 0 ≤ (q - c) * ‖x‖ ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have hv : ‖v‖ ^ 2 = ‖elasticPostVel v x σ‖ ^ 2 + ‖elasticPostVelStar v x σ‖ ^ 2 -
          ‖x‖ ^ 2 := by linarith
      rw [hv]
      have h5 : c * ‖elasticPostVelStar v x σ‖ ^ 2 =
          c * (‖x‖ ^ 2 + (inner ℝ v σ) ^ 2 - (inner ℝ x σ) ^ 2) := by rw [hst]
      nlinarith [hx0, h5]

private lemma gain_core {μ g : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ))
    (hg : Measurable g) (v : Vel) :
    ENNReal.ofReal (weightQ0 q v * |2 * boltzmannQPlus μ g v|) ≤
      ENNReal.ofReal (A * (Real.pi / (2 * c))) *
        ∫⁻ σ : Vel, (∫⁻ α : ℝ,
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|))
          ∂(sphereSurfaceMeasure 3) := by
  first
    | obtain ⟨hc0, hcq, -⟩ := c_facts hθ hc hq1 hq2
      have hμ0 : ∀ v, 0 ≤ μ v := fun v => by rw [hμ]; positivity
      have hμm : Measurable μ := by
        have : μ = fun v => A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) := funext hμ
        rw [this]
        exact (((measurable_norm.pow_const 2).neg.div_const _).exp).const_mul A
      have hG : Measurable fun y : Vel => ENNReal.ofReal (weightQ0 q y * |g y|) :=
        ((mWeight q).mul (continuous_abs.measurable.comp hg)).ennreal_ofReal
      have hw0 := (weight_pos q v).le
      have hI : Measurable (Function.uncurry fun (x σ : Vel) =>
          ENNReal.ofReal |inner ℝ (v - x) σ| *
            (ENNReal.ofReal |g (elasticPostVel v x σ)| *
              ENNReal.ofReal (μ (elasticPostVelStar v x σ)))) := by
        obtain ⟨p1, p2⟩ := mPost (v := v) (f := fun z : Vel × Vel => z.1)
          (s := fun z : Vel × Vel => z.2) measurable_fst measurable_snd
        exact (continuous_abs.measurable.comp
          (mInner (measurable_const.sub measurable_fst) measurable_snd)).ennreal_ofReal.mul
          ((continuous_abs.measurable.comp (hg.comp p1)).ennreal_ofReal.mul
            (hμm.comp p2).ennreal_ofReal)
      rw [ENNReal.ofReal_mul hw0]
      refine (mul_le_mul_right (gain_le hμm hμ0 hg v) _).trans ?_
      rw [lintegral_lintegral_swap hI.aemeasurable,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
      let Φ : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal A *
        (ENNReal.ofReal (|inner ℝ v σ - s| *
            Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - (inner ℝ v σ - s)) ^ 2))) *
          ENNReal.ofReal (weightQ0 q (v - (inner ℝ v σ - s : ℝ) • σ) *
            |g (v - (inner ℝ v σ - s : ℝ) • σ)|))
      have hΦ : Measurable Φ := by
        have h1 : Measurable fun s : ℝ => ENNReal.ofReal (|inner ℝ v σ - s| *
            Real.exp (-c * ((inner ℝ v σ) ^ 2 +
              (inner ℝ v σ - (inner ℝ v σ - s)) ^ 2))) := by
          refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
          fun_prop
        have h2 : Measurable fun s : ℝ => v - (inner ℝ v σ - s : ℝ) • σ :=
          measurable_const.sub ((measurable_const.sub measurable_id).smul measurable_const)
        exact (h1.mul (hG.comp h2)).const_mul _
      have hsl := slice hσ Φ hΦ (c := 2 * c) (by positivity)
      have hshift : ∫⁻ s : ℝ, Φ s = ENNReal.ofReal A * ∫⁻ α : ℝ,
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|) := by
        have h3 := lint_sub (inner ℝ v σ) (fun α : ℝ =>
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|))
        rw [← h3]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      have hfin : ENNReal.ofReal (A * (Real.pi / (2 * c))) * ∫⁻ α : ℝ,
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|) =
          ∫⁻ x : Vel, Φ (inner ℝ x σ) *
            ENNReal.ofReal (Real.exp (-(2 * c) * (‖x‖ ^ 2 - (inner ℝ x σ) ^ 2))) := by
        rw [hsl, hshift, ENNReal.ofReal_mul hA.le]
        ring
      rw [hfin, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun x => ?_
      beta_reduce
      have hin : (inner ℝ (v - x) σ : ℝ) = inner ℝ v σ - inner ℝ x σ := inner_sub_left _ _ _
      have hpv : v - (inner ℝ v σ - inner ℝ x σ : ℝ) • σ = elasticPostVel v x σ := by
        rw [elasticPostVel_apply, hin]
      have hpt := gain_pointwise hA hθ hμ hc hq1 hq2 v x hσ
      simp only [Φ]
      rw [hpv, hin, sub_sub_cancel]
      rw [← ENNReal.ofReal_mul (abs_nonneg _), ← ENNReal.ofReal_mul (abs_nonneg _),
        ← ENNReal.ofReal_mul hw0, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul hA.le, ← ENNReal.ofReal_mul (by
          have := (weight_pos q (elasticPostVel v x σ)).le
          positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hk := mul_le_mul_of_nonneg_left hpt (mul_nonneg
        (abs_nonneg (inner ℝ v σ - inner ℝ x σ : ℝ)) (abs_nonneg (g (elasticPostVel v x σ))))
      refine (le_of_eq ?_).trans (hk.trans (le_of_eq ?_)) <;> ring

/-! ### Folding and polar coordinates: the kernel form of Part (i) -/

private lemma fold_polar {c : ℝ} (hc : 0 < c) (G : Vel → ℝ≥0∞) (hG : Measurable G) (v : Vel) :
    ∫⁻ σ : Vel, (∫⁻ α : ℝ, ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) *
        G (v - α • σ)) ∂(sphereSurfaceMeasure 3) =
      2 * ∫⁻ ζ : Vel,
        ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) * G ζ := by
  first
    | have hker : Measurable fun y : Vel =>
          ENNReal.ofReal (Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) :=
        ((((measurable_norm.pow_const 2).const_mul _).exp).div measurable_norm).ennreal_ofReal
      have hf : Measurable fun y : Vel =>
          ENNReal.ofReal (Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) * G (v - y) :=
        hker.mul (hG.comp (measurable_const.sub measurable_id))
      have hh : Measurable fun α : ℝ =>
          ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) := by
        refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
        fun_prop
      have hj : Measurable fun z : Vel × ℝ =>
          ENNReal.ofReal (|z.2| * Real.exp (-(c / 2) * z.2 ^ 2)) * G (v - z.2 • z.1) :=
        (hh.comp measurable_snd).mul
          (hG.comp (measurable_const.sub (measurable_snd.smul measurable_fst)))
      have hS : Measurable fun σ : Vel => ∫⁻ α in Ioi (0 : ℝ),
          ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) * G (v - α • σ) :=
        hj.lintegral_prod_right'
      have hline : ∀ σ : Vel, ∫⁻ α : ℝ, ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) *
          G (v - α • σ) =
          (∫⁻ α in Ioi (0 : ℝ), ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) *
            G (v - α • σ)) +
          ∫⁻ α in Ioi (0 : ℝ), ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) *
            G (v - α • (-σ)) := by
        intro σ
        have hm : Measurable fun α : ℝ =>
            ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) * G (v - α • σ) :=
          hj.comp (measurable_const.prodMk measurable_id)
        rw [half_line _ hm, lintegral_add_left hm]
        congr 1
        refine lintegral_congr fun α => ?_
        rw [abs_neg, neg_sq, neg_smul, smul_neg]
      have hneg := (measurePreserving_neg_sphereSurfaceMeasure 3).lintegral_comp hS
      rw [lintegral_congr hline, lintegral_add_left hS]
      have hpol : ∫⁻ σ : Vel, (∫⁻ α in Ioi (0 : ℝ),
          ENNReal.ofReal (|α| * Real.exp (-(c / 2) * α ^ 2)) * G (v - α • σ))
            ∂(sphereSurfaceMeasure 3) =
          ∫⁻ ζ : Vel, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) * G ζ := by
        have hsub := lint_subV v (fun y : Vel =>
            ENNReal.ofReal (Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) * G (v - y))
        simp only [sub_sub_cancel] at hsub
        rw [hsub, box_polar3 _ hf]
        refine lintegral_congr_ae ?_
        filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hr
        have hn : ‖r • σ‖ = r := by rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hr0.le]
        change ENNReal.ofReal (|r| * Real.exp (-(c / 2) * r ^ 2)) * G (v - r • σ) =
          ENNReal.ofReal (r ^ 2) *
            (ENNReal.ofReal (Real.exp (-(c / 2) * ‖r • σ‖ ^ 2) / ‖r • σ‖) * G (v - r • σ))
        rw [hn, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg r), abs_of_pos hr0]
        congr 2
        field_simp <;> ring
      exact (congrArg₂ (fun p q => p + q) hpol (hneg.trans hpol)).trans (two_mul _).symm
private lemma gain_kernel {μ g : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ))
    (hg : Measurable g) (v : Vel) :
    ENNReal.ofReal (weightQ0 q v * |2 * boltzmannQPlus μ g v|) ≤
      ENNReal.ofReal (Real.pi * A / c) *
        ∫⁻ ζ : Vel, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ *
          (weightQ0 q ζ * |g ζ|)) := by
  first
    | obtain ⟨hc0, -, -⟩ := c_facts hθ hc hq1 hq2
      have hG : Measurable fun y : Vel => ENNReal.ofReal (weightQ0 q y * |g y|) :=
        ((mWeight q).mul (continuous_abs.measurable.comp hg)).ennreal_ofReal
      have hfold := fold_polar hc0 _ hG v
      refine (gain_core hA hθ hμ hc hq1 hq2 hg v).trans ?_
      have hstep : ∫⁻ σ : Vel, (∫⁻ α : ℝ,
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|))
          ∂(sphereSurfaceMeasure 3) ≤
          2 * ∫⁻ ζ : Vel, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) *
            ENNReal.ofReal (weightQ0 q ζ * |g ζ|) := by
        rw [← hfold]
        refine lintegral_mono fun σ => lintegral_mono fun α => ?_
        refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)
        nlinarith [mul_nonneg hc0.le (sq_nonneg (2 * (inner ℝ v σ : ℝ) - α))]
      refine (mul_le_mul_right hstep _).trans (le_of_eq ?_)
      have hz : ∀ ζ : Vel, ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ *
          (weightQ0 q ζ * |g ζ|)) =
          ENNReal.ofReal (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) *
            ENNReal.ofReal (weightQ0 q ζ * |g ζ|) :=
        fun ζ => ENNReal.ofReal_mul (by positivity)
      rw [lintegral_congr hz, ← mul_assoc]
      congr 1
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp <;> ring

/-! ### Integrability of the kernel and Cauchy–Schwarz -/

private lemma mk_int {f : Vel → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x : Vel, ENNReal.ofReal (f x) < ⊤) : Integrable f := by
  first
    | exact ⟨hf.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall h0)).2 h⟩

private lemma polar_bound {f : Vel → ℝ} (hf : Measurable f) {B b : ℝ} (hb : 0 < b)
    (hB : 0 ≤ B)
    (h : ∀ y : Vel, 0 < ‖y‖ → ‖y‖ ^ 2 * f y ≤ B * Real.exp (-b * ‖y‖ ^ 2)) :
    ∫⁻ y : Vel, ENNReal.ofReal (f y) < ⊤ := by
  first
    | rw [box_polar3 _ hf.ennreal_ofReal]
      have hle : ∫⁻ σ : Vel, (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 2) *
          ENNReal.ofReal (f (r • σ))) ∂(sphereSurfaceMeasure 3) ≤
          ∫⁻ _σ : Vel, ENNReal.ofReal B * ENNReal.ofReal (Real.sqrt (Real.pi / b))
            ∂(sphereSurfaceMeasure 3) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
        rw [← box_gauss b hb, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (setLIntegral_mono' measurableSet_Ioi fun r hr => ?_).trans
          (setLIntegral_le_lintegral _ _)
        have hr0 : 0 < r := hr
        have hn : ‖r • σ‖ = r := by rw [norm_smul, hσ, mul_one, Real.norm_of_nonneg hr0.le]
        have h1 := h (r • σ) (by rw [hn]; exact hr0)
        rw [hn] at h1
        rw [← ENNReal.ofReal_mul (sq_nonneg r), ← ENNReal.ofReal_mul hB]
        exact ENNReal.ofReal_le_ofReal h1
      refine hle.trans_lt ?_
      rw [lintegral_const]
      exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
        (measure_lt_top _ _)

private lemma kernel_meas (c : ℝ) :
    Measurable fun y : Vel => Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖ := by
  first
    | exact (((measurable_norm.pow_const 2).const_mul _).exp).div measurable_norm

private lemma kernel_int {c : ℝ} (hc : 0 < c) (v : Vel) :
    Integrable fun ζ : Vel => Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ := by
  first
    | refine mk_int ((kernel_meas c).comp (measurable_const.sub measurable_id))
        (fun ζ => by positivity) ?_
      have h := lint_subV v (fun y : Vel =>
        ENNReal.ofReal (Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖))
      rw [h]
      refine polar_bound (kernel_meas c) (B := 1 + 4 / c) (b := c / 4) (by positivity)
        (by positivity) fun y hy => ?_
      have hy' := hy.ne'
      refine (le_of_eq ?_).trans (lin_exp hc ‖y‖)
      field_simp <;> ring

private lemma kernel_sq {c : ℝ} (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ v : Vel,
      Integrable (fun ζ : Vel => (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) ^ 2) ∧
      ∫ ζ : Vel, (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) ^ 2 ≤ J := by
  first
    | have hm := (kernel_meas c).pow_const 2
      have hfin : ∫⁻ y : Vel, ENNReal.ofReal
          ((Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) ^ 2) < ⊤ := by
        refine polar_bound hm (B := 1) (b := c) hc zero_le_one fun y hy => ?_
        have hy' := hy.ne'
        have h1 : Real.exp (-c * ‖y‖ ^ 2) =
            Real.exp (-(c / 2) * ‖y‖ ^ 2) * Real.exp (-(c / 2) * ‖y‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [h1]
        refine le_of_eq ?_
        field_simp <;> ring
      refine ⟨(∫⁻ y : Vel, ENNReal.ofReal
        ((Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) ^ 2)).toReal, ENNReal.toReal_nonneg, fun v => ?_⟩
      have h := lint_subV v (fun y : Vel =>
        ENNReal.ofReal ((Real.exp (-(c / 2) * ‖y‖ ^ 2) / ‖y‖) ^ 2))
      have hmv : Measurable fun ζ : Vel =>
          (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) ^ 2 :=
        hm.comp (measurable_const.sub measurable_id)
      refine ⟨mk_int hmv (fun ζ => sq_nonneg _) (by rw [h]; exact hfin), le_of_eq ?_⟩
      rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ζ => sq_nonneg _)
        hmv.aestronglyMeasurable, h]

private lemma cs_real {F G : Vel → ℝ} (hF : Measurable F) (hG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x)
    (hFi : Integrable fun x => F x ^ 2) (hGi : Integrable fun x => G x ^ 2) :
    ∫⁻ x : Vel, ENNReal.ofReal (F x * G x) ≤
      ENNReal.ofReal (Real.sqrt (∫ x, F x ^ 2) * Real.sqrt (∫ x, G x ^ 2)) := by
  first
    | have key : ∀ H : Vel → ℝ, (∀ x, 0 ≤ H x) → Integrable (fun x => H x ^ 2) →
          (∫⁻ x : Vel, ENNReal.ofReal (H x) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
            ENNReal.ofReal (Real.sqrt (∫ x, H x ^ 2)) := by
        intro H h0 hi
        have h1 : ∀ x : Vel, ENNReal.ofReal (H x) ^ (2 : ℝ) = ENNReal.ofReal (H x ^ 2) :=
          fun x => by rw [ENNReal.rpow_two, ENNReal.ofReal_pow (h0 x)]
        rw [lintegral_congr h1, ← ofReal_integral_eq_lintegral_ofReal hi
            (Filter.Eventually.of_forall fun x => sq_nonneg _),
          ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun x => sq_nonneg _) (by norm_num),
          Real.sqrt_eq_rpow]
      have h2 : ∫⁻ x : Vel, ENNReal.ofReal (F x * G x) =
          ∫⁻ x : Vel, ((fun x => ENNReal.ofReal (F x)) * fun x => ENNReal.ofReal (G x)) x :=
        lintegral_congr fun x => ENNReal.ofReal_mul (hF0 x)
      rw [h2, ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← key F hF0 hFi, ← key G hG0 hGi]
      exact ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
        hF.ennreal_ofReal.aemeasurable hG.ennreal_ofReal.aemeasurable

/-! ### Real-valued bounds for the gain term -/

private lemma gain_i {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ))
    (g : Vel → ℝ) (hg : Measurable g) (hM : ∃ M ≥ 0, ∀ v, weightQ0 q v * |g v| ≤ M) (v : Vel) :
    weightQ0 q v * |2 * boltzmannQPlus μ g v| ≤
      (Real.pi * A / c) *
        ∫ ζ : Vel, (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) * weightQ0 q ζ * |g ζ| := by
  first
    | obtain ⟨hc0, -, -⟩ := c_facts hθ hc hq1 hq2
      obtain ⟨M, hM0, hM⟩ := hM
      have hW : ∀ ζ, 0 ≤ weightQ0 q ζ * |g ζ| :=
        fun ζ => mul_nonneg (weight_pos q ζ).le (abs_nonneg _)
      have hk0 : ∀ ζ : Vel, 0 ≤ Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ :=
        fun ζ => by positivity
      have hmk : Measurable fun ζ : Vel => Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ :=
        (kernel_meas c).comp (measurable_const.sub measurable_id)
      have hmG : Measurable fun ζ : Vel => weightQ0 q ζ * |g ζ| :=
        (mWeight q).mul (continuous_abs.measurable.comp hg)
      have hint : Integrable fun ζ : Vel =>
          Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ * (weightQ0 q ζ * |g ζ|) := by
        refine Integrable.mono' ((kernel_int hc0 v).mul_const M)
          (hmk.mul hmG).aestronglyMeasurable (Filter.Eventually.of_forall fun ζ => ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (hk0 ζ) (hW ζ))]
        exact mul_le_mul_of_nonneg_left (hM ζ) (hk0 ζ)
      have h := gain_kernel hA hθ hμ hc hq1 hq2 hg v
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ζ => mul_nonneg (hk0 ζ) (hW ζ)),
        ← ENNReal.ofReal_mul (by positivity)] at h
      have h2 := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
        (integral_nonneg fun ζ => mul_nonneg (hk0 ζ) (hW ζ)))).1 h
      simpa only [mul_assoc] using h2

private lemma gain_cs {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ)) :
    ∃ C > 0, ∀ g : Vel → ℝ, Measurable g →
      Integrable (fun ζ : Vel => (weightQ0 q ζ * |g ζ|) ^ 2) →
      ∀ v : Vel, weightQ0 q v * |2 * boltzmannQPlus μ g v| ≤
        C * Real.sqrt (∫ ζ : Vel, (weightQ0 q ζ * |g ζ|) ^ 2) := by
  first
    | obtain ⟨hc0, -, -⟩ := c_facts hθ hc hq1 hq2
      obtain ⟨J, hJ0, hJ⟩ := kernel_sq hc0
      refine ⟨Real.pi * A / c * (Real.sqrt J + 1), by positivity, fun g hg hgi v => ?_⟩
      have hW : ∀ ζ, 0 ≤ weightQ0 q ζ * |g ζ| :=
        fun ζ => mul_nonneg (weight_pos q ζ).le (abs_nonneg _)
      have hmk : Measurable fun ζ : Vel => Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖ :=
        (kernel_meas c).comp (measurable_const.sub measurable_id)
      have hmG : Measurable fun ζ : Vel => weightQ0 q ζ * |g ζ| :=
        (mWeight q).mul (continuous_abs.measurable.comp hg)
      have hcs := cs_real hmk hmG (fun ζ => by positivity) hW (hJ v).1 hgi
      have h := (gain_kernel hA hθ hμ hc hq1 hq2 hg v).trans (mul_le_mul_right hcs _)
      rw [← ENNReal.ofReal_mul (by positivity)] at h
      refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans ?_
      have h1 : Real.sqrt (∫ ζ : Vel,
          (Real.exp (-(c / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) ^ 2) ≤ Real.sqrt J + 1 :=
        (Real.sqrt_le_sqrt (hJ v).2).trans (by linarith)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) (by positivity)

/-! ### Japanese bracket -/

private lemma br_sq (v : Vel) : velBracket v ^ 2 = 1 + ‖v‖ ^ 2 := by
  first
    | unfold velBracket
      exact Real.sq_sqrt (by positivity)

private lemma br_nonneg (v : Vel) : 0 ≤ velBracket v := by
  unfold velBracket
  exact Real.sqrt_nonneg _

private lemma br_one (v : Vel) : 1 ≤ velBracket v := by
  first
    | nlinarith [br_sq v, br_nonneg v, sq_nonneg ‖v‖]

private lemma br_norm (v : Vel) : ‖v‖ ≤ velBracket v := by
  first
    | nlinarith [br_sq v, br_nonneg v, norm_nonneg v]

private lemma br_le (v : Vel) : velBracket v ≤ 1 + ‖v‖ := by
  first
    | nlinarith [br_sq v, br_nonneg v, norm_nonneg v]

/-! ### Part (ii) for the gain term -/

private lemma sphere_dec {a : ℝ} (ha : 0 < a) :
    ∃ D > 0, ∀ (v : Vel) (t : ℝ),
      ∫⁻ σ : Vel, ENNReal.ofReal (Real.exp (-a * (inner ℝ v σ - t) ^ 2))
        ∂(sphereSurfaceMeasure 3) ≤ ENNReal.ofReal (D * (velBracket v)⁻¹) := by
  first
    | have hfin : sphereSurfaceMeasure 3 Set.univ ≠ ⊤ := (measure_lt_top _ _).ne
      let m : ℝ := (sphereSurfaceMeasure 3 Set.univ).toReal
      have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
      refine ⟨2 * m + 4 * Real.pi * Real.sqrt (Real.pi / a) + 1, by positivity, fun v t => ?_⟩
      have hb0 : 0 < velBracket v := lt_of_lt_of_le one_pos (br_one v)
      have hs0 := Real.sqrt_nonneg (Real.pi / a)
      have hP : 0 ≤ Real.pi * Real.sqrt (Real.pi / a) := by positivity
      by_cases hv : ‖v‖ ≤ 1
      · have h1 : ∫⁻ σ : Vel, ENNReal.ofReal (Real.exp (-a * (inner ℝ v σ - t) ^ 2))
            ∂(sphereSurfaceMeasure 3) ≤ ∫⁻ _σ : Vel, 1 ∂(sphereSurfaceMeasure 3) := by
          refine lintegral_mono fun σ => ?_
          beta_reduce
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.2 ?_)
          nlinarith [mul_nonneg ha.le (sq_nonneg (inner ℝ v σ - t : ℝ))]
        refine h1.trans ?_
        rw [lintegral_const, one_mul, ← ENNReal.ofReal_toReal hfin]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← div_eq_mul_inv, le_div_iff₀ hb0]
        have h2 : velBracket v ≤ 2 := (br_le v).trans (by linarith)
        have h3 : m * velBracket v ≤ m * 2 := mul_le_mul_of_nonneg_left h2 hm0
        change m * velBracket v ≤ _
        nlinarith
      · have hv1 : 1 < ‖v‖ := not_le.1 hv
        have hne : v ≠ 0 := by
          intro h
          rw [h, norm_zero] at hv1
          linarith
        have hk : Measurable fun s : ℝ => ENNReal.ofReal (Real.exp (-a * (s - t) ^ 2)) := by
          fun_prop
        have h1 := box_arch v hne _ hk
        have h2 := lintegral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun s : ℝ => ENNReal.ofReal (Real.exp (-a * s ^ 2))) t
        rw [h2, box_gauss a ha, ← ENNReal.ofReal_mul (by positivity)] at h1
        refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
        have hvp : 0 < ‖v‖ := by linarith
        rw [← div_eq_mul_inv, div_mul_eq_mul_div, div_le_div_iff₀ hvp hb0]
        have h3 : velBracket v ≤ 2 * ‖v‖ := (br_le v).trans (by linarith)
        have h4 : 2 * Real.pi * Real.sqrt (Real.pi / a) * velBracket v ≤
            2 * Real.pi * Real.sqrt (Real.pi / a) * (2 * ‖v‖) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h5 : 0 ≤ (2 * m + 1) * ‖v‖ := by positivity
        nlinarith

private lemma gain_dec {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ)) :
    ∃ C > 0, ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
      (∀ v, weightQ0 q v * |g v| ≤ M) →
      ∀ v : Vel, weightQ0 q v * |2 * boltzmannQPlus μ g v| ≤ C * (velBracket v)⁻¹ * M := by
  first
    | obtain ⟨hc0, -, -⟩ := c_facts hθ hc hq1 hq2
      obtain ⟨D, hD0, hD⟩ := sphere_dec (a := 2 * c) (by positivity)
      have hJ0 : 0 < (1 + 4 / c) * Real.sqrt (Real.pi / (c / 4)) := by positivity
      refine ⟨A * (Real.pi / (2 * c)) * (D * ((1 + 4 / c) * Real.sqrt (Real.pi / (c / 4)))),
        by positivity, fun g M hM0 hg hM v => ?_⟩
      have hb0 : 0 < velBracket v := lt_of_lt_of_le one_pos (br_one v)
      have hbi : 0 ≤ (velBracket v)⁻¹ := (inv_pos.2 hb0).le
      have hcore := gain_core hA hθ hμ hc hq1 hq2 hg v
      have hint : ∫⁻ σ : Vel, (∫⁻ α : ℝ,
          ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
            ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|))
          ∂(sphereSurfaceMeasure 3) ≤
          ENNReal.ofReal (((1 + 4 / c) * Real.sqrt (Real.pi / (c / 4))) *
            (D * (velBracket v)⁻¹ * M)) := by
        have h1 : ∫⁻ σ : Vel, (∫⁻ α : ℝ,
            ENNReal.ofReal (|α| * Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2))) *
              ENNReal.ofReal (weightQ0 q (v - α • σ) * |g (v - α • σ)|))
            ∂(sphereSurfaceMeasure 3) ≤
            ∫⁻ σ : Vel, (∫⁻ α : ℝ,
              ENNReal.ofReal (|α| * Real.exp (-(c / 2) * |α| ^ 2) * M) *
                ENNReal.ofReal (Real.exp (-(2 * c) * (inner ℝ v σ - α / 2) ^ 2)))
              ∂(sphereSurfaceMeasure 3) := by
          refine lintegral_mono fun σ => lintegral_mono fun α => ?_
          have he : Real.exp (-c * ((inner ℝ v σ) ^ 2 + (inner ℝ v σ - α) ^ 2)) =
              Real.exp (-(c / 2) * |α| ^ 2) *
                Real.exp (-(2 * c) * (inner ℝ v σ - α / 2) ^ 2) := by
            rw [← Real.exp_add, sq_abs]; congr 1; ring
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), he]
          refine ENNReal.ofReal_le_ofReal ?_
          refine (mul_le_mul_of_nonneg_left (hM (v - α • σ)) (by positivity)).trans (le_of_eq ?_)
          ring
        refine h1.trans ?_
        have hj : Measurable (Function.uncurry fun (σ : Vel) (α : ℝ) =>
            ENNReal.ofReal (|α| * Real.exp (-(c / 2) * |α| ^ 2) * M) *
              ENNReal.ofReal (Real.exp (-(2 * c) * (inner ℝ v σ - α / 2) ^ 2))) := by
          have hh : Measurable fun α : ℝ =>
              ENNReal.ofReal (|α| * Real.exp (-(c / 2) * |α| ^ 2) * M) := by
            refine Measurable.ennreal_ofReal (Continuous.measurable ?_)
            fun_prop
          have hi : Measurable fun z : Vel × ℝ => (inner ℝ v z.1 : ℝ) :=
            mInner measurable_const measurable_fst
          exact (hh.comp measurable_snd).mul
            (((((hi.sub (measurable_snd.div_const 2)).pow_const 2).const_mul
              (-(2 * c))).exp).ennreal_ofReal)
        rw [lintegral_lintegral_swap hj.aemeasurable]
        have h2 : ∀ α : ℝ, ∫⁻ σ : Vel,
            ENNReal.ofReal (|α| * Real.exp (-(c / 2) * |α| ^ 2) * M) *
              ENNReal.ofReal (Real.exp (-(2 * c) * (inner ℝ v σ - α / 2) ^ 2))
              ∂(sphereSurfaceMeasure 3) ≤
            ENNReal.ofReal ((1 + 4 / c) * (D * (velBracket v)⁻¹ * M)) *
              ENNReal.ofReal (Real.exp (-(c / 4) * α ^ 2)) := by
          intro α
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine (mul_le_mul_right (hD v (α / 2)) _).trans ?_
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 := lin_exp hc0 |α|
          rw [sq_abs] at h3 ⊢
          have h4 := mul_le_mul_of_nonneg_right h3
            (mul_nonneg (mul_nonneg hD0.le hbi) hM0)
          refine (le_of_eq ?_).trans (h4.trans (le_of_eq ?_)) <;> ring
        refine (lintegral_mono h2).trans (le_of_eq ?_)
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, box_gauss (c / 4) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring
      have h := hcore.trans (mul_le_mul_right hint _)
      rw [← ENNReal.ofReal_mul (by positivity)] at h
      refine ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h).trans (le_of_eq ?_)
      ring

/-! ### The loss term -/

private lemma loss_bd {μ : Vel → ℝ} {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ))) :
    ∃ C > 0, ∀ g : Vel → ℝ, Measurable g → Integrable (fun v => (g v) ^ 2 / μ v) →
      ∀ v : Vel, |collFreq g v| ≤ C * velBracket v * normH μ g := by
  first
    | have hμ0 : ∀ v, 0 < μ v := fun v => by rw [hμ]; positivity
      have hμm : Measurable μ := by
        have : μ = fun v => A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) := funext hμ
        rw [this]
        exact (((measurable_norm.pow_const 2).neg.div_const _).exp).const_mul A
      have hFm : Measurable fun x : Vel => (1 + ‖x‖) * Real.sqrt (μ x) :=
        (measurable_const.add measurable_norm).mul hμm.sqrt
      have hFi : Integrable fun x : Vel => ((1 + ‖x‖) * Real.sqrt (μ x)) ^ 2 := by
        have hdom : Integrable fun x : Vel =>
            (2 * A * (1 + 4 * θ)) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) :=
          (mk_int (((measurable_norm.pow_const 2).const_mul _).exp)
            (fun x => Real.exp_nonneg _) (gaussV (by positivity))).const_mul _
        refine Integrable.mono' hdom (hFm.pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, Real.sq_sqrt (hμ0 x).le, hμ]
        have h1 : Real.exp (-(‖x‖ ^ 2) / (2 * θ)) =
            Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) := by
          rw [← Real.exp_add]; congr 1; field_simp <;> ring
        have h2 : (1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) ≤ 1 + 4 * θ := by
          have h3 := Real.add_one_le_exp ((1 / (4 * θ)) * ‖x‖ ^ 2)
          have h4 : Real.exp ((1 / (4 * θ)) * ‖x‖ ^ 2) *
              Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) = 1 := by
            rw [← Real.exp_add]
            have : (1 / (4 * θ)) * ‖x‖ ^ 2 + -(1 / (4 * θ)) * ‖x‖ ^ 2 = 0 := by ring
            rw [this, Real.exp_zero]
          have h5 : 4 * θ * ((1 / (4 * θ)) * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp <;> ring
          have h6 : 1 + ‖x‖ ^ 2 ≤ (1 + 4 * θ) * Real.exp ((1 / (4 * θ)) * ‖x‖ ^ 2) := by
            have h7 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + 4 * θ)
            have h8 : 0 ≤ (1 / (4 * θ)) * ‖x‖ ^ 2 := by positivity
            nlinarith
          calc (1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2)
              ≤ ((1 + 4 * θ) * Real.exp ((1 / (4 * θ)) * ‖x‖ ^ 2)) *
                  Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) :=
                mul_le_mul_of_nonneg_right h6 (Real.exp_nonneg _)
            _ = 1 + 4 * θ := by rw [mul_assoc, h4, mul_one]
        have h9 : (1 + ‖x‖) ^ 2 ≤ 2 * (1 + ‖x‖ ^ 2) := by nlinarith [sq_nonneg (‖x‖ - 1)]
        have hE := Real.exp_pos (-(1 / (4 * θ)) * ‖x‖ ^ 2)
        rw [h1]
        calc (1 + ‖x‖) ^ 2 * (A * (Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) *
              Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2)))
            ≤ 2 * (1 + ‖x‖ ^ 2) * (A * (Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) *
              Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2))) :=
              mul_le_mul_of_nonneg_right h9 (by positivity)
          _ = (2 * A * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2)) *
                ((1 + ‖x‖ ^ 2) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2)) := by ring
          _ ≤ (2 * A * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2)) * (1 + 4 * θ) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (2 * A * (1 + 4 * θ)) * Real.exp (-(1 / (4 * θ)) * ‖x‖ ^ 2) := by ring
      refine ⟨Real.pi * (Real.sqrt (∫ x : Vel, ((1 + ‖x‖) * Real.sqrt (μ x)) ^ 2) + 1),
        by positivity, fun g hg hgi v => ?_⟩
      have hGm : Measurable fun x : Vel => |g x| / Real.sqrt (μ x) :=
        (continuous_abs.measurable.comp hg).div hμm.sqrt
      have hGe : ∀ x : Vel, (|g x| / Real.sqrt (μ x)) ^ 2 = (g x) ^ 2 / μ x := fun x => by
        rw [div_pow, sq_abs, Real.sq_sqrt (hμ0 x).le]
      have hGi : Integrable fun x : Vel => (|g x| / Real.sqrt (μ x)) ^ 2 := by
        simpa only [hGe] using hgi
      have hcs := cs_real hFm hGm (fun x => by positivity) (fun x => by positivity) hFi hGi
      have hN : normH μ g = Real.sqrt (∫ x : Vel, (|g x| / Real.sqrt (μ x)) ^ 2) := by
        simp only [normH, normHsq, hGe]
      have hN0 : 0 ≤ normH μ g := by
        unfold normH
        exact Real.sqrt_nonneg _
      rw [← hN] at hcs
      have hb0 := br_nonneg v
      have h1 : ENNReal.ofReal |∫ x : Vel, ‖v - x‖ * g x| ≤
          ENNReal.ofReal (velBracket v *
            (Real.sqrt (∫ x : Vel, ((1 + ‖x‖) * Real.sqrt (μ x)) ^ 2) * normH μ g)) := by
        rw [← Real.enorm_eq_ofReal_abs]
        refine (enorm_integral_le_lintegral_enorm _).trans ?_
        rw [ENNReal.ofReal_mul hb0]
        refine le_trans ?_ (mul_le_mul_right hcs _)
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono fun x => ?_
        beta_reduce
        rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_mul hb0]
        refine ENNReal.ofReal_le_ofReal ?_
        have hs : 0 < Real.sqrt (μ x) := Real.sqrt_pos.2 (hμ0 x)
        have hs' := hs.ne'
        have h2 : (1 + ‖x‖) * Real.sqrt (μ x) * (|g x| / Real.sqrt (μ x)) =
            (1 + ‖x‖) * |g x| := by field_simp <;> ring
        rw [h2, abs_mul, abs_of_nonneg (norm_nonneg _), ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have h3 := norm_sub_le v x
        have h4 := br_norm v
        have h5 := br_one v
        nlinarith [norm_nonneg x, mul_nonneg (sub_nonneg.2 h5) (norm_nonneg x)]
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
      unfold collFreq
      rw [abs_mul, abs_of_pos Real.pi_pos]
      refine (mul_le_mul_of_nonneg_left h2 Real.pi_pos.le).trans ?_
      have h3 : 0 ≤ Real.pi * (velBracket v * normH μ g) := by positivity
      nlinarith
private lemma weight_mu {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) ≤ q) (hq2 : q < 1 / (2 * θ)) :
    ∃ C > 0, ∀ v : Vel, weightQ0 q v * μ v * velBracket v ^ 2 ≤ C := by
  first
    | obtain ⟨hc0, -, -⟩ := c_facts hθ hc hq1 hq2
      refine ⟨A * (1 + 1 / c), by positivity, fun v => ?_⟩
      have h1 : weightQ0 q v * μ v = A * Real.exp (-c * ‖v‖ ^ 2) := by
        rw [hμ]
        unfold weightQ0
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        rw [hc]; field_simp <;> ring
      have h2 : Real.exp (c * ‖v‖ ^ 2) * Real.exp (-c * ‖v‖ ^ 2) = 1 := by
        rw [← Real.exp_add]
        have : c * ‖v‖ ^ 2 + -c * ‖v‖ ^ 2 = 0 := by ring
        rw [this, Real.exp_zero]
      have h3 := Real.add_one_le_exp (c * ‖v‖ ^ 2)
      have h4 : 1 + ‖v‖ ^ 2 ≤ (1 + 1 / c) * Real.exp (c * ‖v‖ ^ 2) := by
        have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 1 + 1 / c)
        have h6 : 1 / c * (c * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by field_simp <;> ring
        have h7 : 0 ≤ c * ‖v‖ ^ 2 := by positivity
        have h8 : 0 < 1 / c := by positivity
        nlinarith
      rw [h1, br_sq]
      calc A * Real.exp (-c * ‖v‖ ^ 2) * (1 + ‖v‖ ^ 2)
          ≤ A * Real.exp (-c * ‖v‖ ^ 2) * ((1 + 1 / c) * Real.exp (c * ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = A * (1 + 1 / c) * (Real.exp (c * ‖v‖ ^ 2) * Real.exp (-c * ‖v‖ ^ 2)) := by ring
        _ = A * (1 + 1 / c) := by rw [h2, mul_one]

private lemma normH_bd {μ : Vel → ℝ} {A θ q : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ))) (hq1 : 1 / (4 * θ) < q) :
    ∃ C > 0, ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
      (∀ v, weightQ0 q v * |g v| ≤ M) →
      Integrable (fun v => (g v) ^ 2 / μ v) ∧ normH μ g ≤ C * M := by
  first
    | have hμ0 : ∀ v, 0 < μ v := fun v => by rw [hμ]; positivity
      have hμm : Measurable μ := by
        have : μ = fun v => A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) := funext hμ
        rw [this]
        exact (((measurable_norm.pow_const 2).neg.div_const _).exp).const_mul A
      have hb : 0 < 2 * (q - 1 / (4 * θ)) := by linarith
      have hE : Integrable fun x : Vel => Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖x‖ ^ 2) :=
        mk_int (((measurable_norm.pow_const 2).const_mul _).exp)
          (fun x => Real.exp_nonneg _) (gaussV hb)
      have hI0 : 0 ≤ ∫ x : Vel, Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖x‖ ^ 2) :=
        integral_nonneg fun x => Real.exp_nonneg _
      refine ⟨Real.sqrt (A⁻¹ * ∫ x : Vel, Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖x‖ ^ 2)) + 1,
        by positivity, fun g M hM0 hg hM => ?_⟩
      have hpt : ∀ v : Vel, (g v) ^ 2 / μ v ≤
          (M ^ 2 * A⁻¹) * Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖v‖ ^ 2) := by
        intro v
        have h1 : (weightQ0 q v * |g v|) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (weight_pos q v).le (abs_nonneg _)) (hM v) 2
        have h2 : (M ^ 2 * A⁻¹) * Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖v‖ ^ 2) * μ v =
            M ^ 2 * Real.exp (-(2 * q) * ‖v‖ ^ 2) := by
          rw [hμ]
          have h3 : Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖v‖ ^ 2) *
              Real.exp (-(‖v‖ ^ 2) / (2 * θ)) = Real.exp (-(2 * q) * ‖v‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; field_simp <;> ring
          rw [← h3]
          field_simp <;> ring
        rw [div_le_iff₀ (hμ0 v), h2]
        have h4 : (weightQ0 q v) ^ 2 * Real.exp (-(2 * q) * ‖v‖ ^ 2) = 1 := by
          unfold weightQ0
          rw [sq, ← Real.exp_add, ← Real.exp_add]
          have : q * ‖v‖ ^ 2 + q * ‖v‖ ^ 2 + -(2 * q) * ‖v‖ ^ 2 = 0 := by ring
          rw [this, Real.exp_zero]
        calc (g v) ^ 2 = (weightQ0 q v * |g v|) ^ 2 * Real.exp (-(2 * q) * ‖v‖ ^ 2) := by
              rw [mul_pow, sq_abs, mul_right_comm, h4, one_mul]
          _ ≤ M ^ 2 * Real.exp (-(2 * q) * ‖v‖ ^ 2) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      have hint : Integrable (fun v => (g v) ^ 2 / μ v) := by
        refine Integrable.mono' (hE.const_mul (M ^ 2 * A⁻¹))
          ((hg.pow_const 2).div hμm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμ0 v).le)]
        exact hpt v
      refine ⟨hint, ?_⟩
      unfold normH normHsq
      have h5 := integral_mono hint (hE.const_mul (M ^ 2 * A⁻¹)) hpt
      rw [integral_const_mul] at h5
      refine (Real.sqrt_le_sqrt h5).trans ?_
      rw [mul_assoc, Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hM0]
      have h6 := Real.sqrt_nonneg
        (A⁻¹ * ∫ x : Vel, Real.exp (-(2 * (q - 1 / (4 * θ))) * ‖x‖ ^ 2))
      nlinarith

/-! ### Assembly -/

private lemma linearK_le (μ g : Vel → ℝ) (hμ0 : ∀ v, 0 < μ v) (q : ℝ) (v : Vel) :
    weightQ0 q v * |linearK μ g v| ≤
      weightQ0 q v * |2 * boltzmannQPlus μ g v| + weightQ0 q v * μ v * |collFreq g v| := by
  first
    | have h1 : |linearK μ g v| ≤ |2 * boltzmannQPlus μ g v| + |collFreq g v| * μ v := by
        have h2 : |collFreq g v * μ v| = |collFreq g v| * μ v := by
          rw [abs_mul, abs_of_pos (hμ0 v)]
        unfold linearK
        rw [← h2, sub_eq_add_neg, ← abs_neg (collFreq g v * μ v)]
        exact abs_add_le _ _
      refine (mul_le_mul_of_nonneg_left h1 (weight_pos q v).le).trans (le_of_eq ?_)
      ring

/-- The weighted loss term is at most `CM * CL * ⟨v⟩⁻¹ * ‖g‖_H`. -/
private lemma loss_total {μ g : Vel → ℝ} (hμ0 : ∀ v, 0 < μ v) {q CL CM : ℝ}
    (hCL : 0 < CL) (v : Vel)
    (hL : |collFreq g v| ≤ CL * velBracket v * normH μ g)
    (hW : weightQ0 q v * μ v * velBracket v ^ 2 ≤ CM) :
    weightQ0 q v * μ v * |collFreq g v| ≤ CM * CL * (velBracket v)⁻¹ * normH μ g := by
  first
    | have hb0 : 0 < velBracket v := lt_of_lt_of_le one_pos (br_one v)
      have hN0 : 0 ≤ normH μ g := by
        unfold normH
        exact Real.sqrt_nonneg _
      have hw : 0 ≤ weightQ0 q v * μ v := mul_nonneg (weight_pos q v).le (hμ0 v).le
      calc weightQ0 q v * μ v * |collFreq g v|
          ≤ weightQ0 q v * μ v * (CL * velBracket v * normH μ g) :=
            mul_le_mul_of_nonneg_left hL hw
        _ = (weightQ0 q v * μ v * velBracket v ^ 2) *
              (CL * (velBracket v)⁻¹ * normH μ g) := by field_simp <;> ring
        _ ≤ CM * (CL * (velBracket v)⁻¹ * normH μ g) :=
            mul_le_mul_of_nonneg_right hW
              (mul_nonneg (mul_nonneg hCL.le (inv_pos.2 hb0).le) hN0)
        _ = CM * CL * (velBracket v)⁻¹ * normH μ g := by ring

private lemma sq_weight {μ : Vel → ℝ} {A θ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ))) (q : ℝ) (g : Vel → ℝ) (v : Vel) :
    (weightQ0 q v * |g v|) ^ 2 =
      A * (Real.exp (2 * (q - 1 / (4 * θ)) * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) := by
  first
    | have hE := Real.exp_pos (-(‖v‖ ^ 2) / (2 * θ))
      have h1 : (weightQ0 q v) ^ 2 * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) =
          Real.exp (2 * (q - 1 / (4 * θ)) * ‖v‖ ^ 2) := by
        unfold weightQ0
        rw [sq, ← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp <;> ring
      rw [hμ, mul_pow, sq_abs, ← h1]
      field_simp <;> ring

private lemma part_ii {μ : Vel → ℝ} {A θ q c : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) < q) (hq2 : q < 1 / (2 * θ)) :
    ∃ CK > 0, ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
      (∀ v, weightQ0 q v * |g v| ≤ M) →
      ∀ v : Vel,
        weightQ0 q v * (|2 * boltzmannQPlus μ g v| + |linearK μ g v|) ≤
          CK * (velBracket v)⁻¹ * M := by
  first
    | have hμ0 : ∀ v, 0 < μ v := fun v => by rw [hμ]; positivity
      obtain ⟨C2, hC2, h2⟩ := gain_dec hA hθ hμ hc hq1.le hq2
      obtain ⟨CL, hCL, hL⟩ := loss_bd hA hθ hμ
      obtain ⟨CM, hCM, hW⟩ := weight_mu hA hθ hμ hc hq1.le hq2
      obtain ⟨CH, hCH, hH⟩ := normH_bd hA hθ hμ hq1
      refine ⟨2 * C2 + CM * CL * CH, by positivity, fun g M hM0 hg hM v => ?_⟩
      have hb0 : 0 < velBracket v := lt_of_lt_of_le one_pos (br_one v)
      obtain ⟨hgi, hgn⟩ := hH g M hM0 hg hM
      have a1 := linearK_le μ g hμ0 q v
      have a2 := h2 g M hM0 hg hM v
      have a3 := loss_total hμ0 hCL v (hL g hg hgi v) (hW v)
      have a4 : CM * CL * (velBracket v)⁻¹ * normH μ g ≤
          CM * CL * (velBracket v)⁻¹ * (CH * M) :=
        mul_le_mul_of_nonneg_left hgn (by positivity)
      rw [mul_add]
      calc weightQ0 q v * |2 * boltzmannQPlus μ g v| + weightQ0 q v * |linearK μ g v|
          ≤ C2 * (velBracket v)⁻¹ * M +
            (C2 * (velBracket v)⁻¹ * M + CM * CL * (velBracket v)⁻¹ * (CH * M)) := by linarith
        _ = (2 * C2 + CM * CL * CH) * (velBracket v)⁻¹ * M := by ring

private lemma part_iii {μ : Vel → ℝ} {A θ q c ν0 CK : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) < q) (hq2 : q < 1 / (2 * θ))
    (hν0 : 0 < ν0) (hν : ∀ v, ν0 * velBracket v ≤ collFreq μ v) (hCK : 0 < CK)
    (hii : ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
      (∀ v, weightQ0 q v * |g v| ≤ M) →
      ∀ v : Vel,
        weightQ0 q v * (|2 * boltzmannQPlus μ g v| + |linearK μ g v|) ≤
          CK * (velBracket v)⁻¹ * M)
    (K : ℝ) (hK : 1 ≤ K) :
    ∃ CqK > 0, ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
      (∀ v, weightQ0 q v * |g v| ≤ M) →
      ∀ v : Vel, (collFreq μ v)⁻¹ * weightQ0 q v * |linearK μ g v| ≤
        CqK * normH μ g + CK / ν0 * K ^ (-(2 : ℤ)) * M := by
  first
    | have hμ0 : ∀ v, 0 < μ v := fun v => by rw [hμ]; positivity
      have hq0 : 1 / (4 * θ) < 1 / (2 * θ) := hq1.trans hq2
      obtain ⟨C3, hC3, h3⟩ := gain_cs (c := 1 / (2 * θ) - 1 / (4 * θ)) hA hθ hμ rfl le_rfl hq0
      obtain ⟨CL, hCL, hL⟩ := loss_bd hA hθ hμ
      obtain ⟨CM, hCM, hW⟩ := weight_mu hA hθ hμ hc hq1.le hq2
      obtain ⟨CH, hCH, hH⟩ := normH_bd hA hθ hμ hq1
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
      refine ⟨(Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) + CM * CL) / ν0,
        by positivity, fun g M hM0 hg hM v => ?_⟩
      obtain ⟨hgi, -⟩ := hH g M hM0 hg hM
      have hb1 := br_one v
      have hb0 : 0 < velBracket v := lt_of_lt_of_le one_pos hb1
      have hN0 : 0 ≤ normH μ g := by
        unfold normH
        exact Real.sqrt_nonneg _
      have hνv : 0 < collFreq μ v := lt_of_lt_of_le (mul_pos hν0 hb0) (hν v)
      have hinv : (collFreq μ v)⁻¹ ≤ (ν0 * velBracket v)⁻¹ :=
        inv_anti₀ (mul_pos hν0 hb0) (hν v)
      have hT0 : 0 ≤ weightQ0 q v * |linearK μ g v| :=
        mul_nonneg (weight_pos q v).le (abs_nonneg _)
      have hK0 : 0 < K := by linarith
      have hKz : K ^ (-(2 : ℤ)) = (K ^ 2)⁻¹ := by
        rw [zpow_neg]; norm_cast
      have hA1 : 0 ≤ CK / ν0 * K ^ (-(2 : ℤ)) * M := by rw [hKz]; positivity
      rw [mul_assoc]
      by_cases hv : ‖v‖ ≤ K
      · have hsq : ∀ ζ : Vel, (weightQ0 (1 / (4 * θ)) ζ * |g ζ|) ^ 2 =
            A * ((g ζ) ^ 2 / μ ζ) := fun ζ => by
          rw [sq_weight hA hθ hμ]
          simp
        have hgi' : Integrable fun ζ : Vel => (weightQ0 (1 / (4 * θ)) ζ * |g ζ|) ^ 2 := by
          simpa only [hsq] using hgi.const_mul A
        have b1 := h3 g hg hgi' v
        have hsqr : Real.sqrt (∫ ζ : Vel, (weightQ0 (1 / (4 * θ)) ζ * |g ζ|) ^ 2) =
            Real.sqrt A * normH μ g := by
          simp only [hsq]
          rw [integral_const_mul, Real.sqrt_mul hA.le]
          rfl
        rw [hsqr] at b1
        have hwe : weightQ0 q v ≤
            Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * weightQ0 (1 / (4 * θ)) v := by
          unfold weightQ0
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have hvK : ‖v‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg v) hv 2
          have := mul_le_mul_of_nonneg_left hvK (sub_pos.2 hq1).le
          linarith
        have b2 : weightQ0 q v * |2 * boltzmannQPlus μ g v| ≤
            Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * (Real.sqrt A * normH μ g)) := by
          calc weightQ0 q v * |2 * boltzmannQPlus μ g v|
              ≤ (Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * weightQ0 (1 / (4 * θ)) v) *
                  |2 * boltzmannQPlus μ g v| :=
                mul_le_mul_of_nonneg_right hwe (abs_nonneg _)
            _ = Real.exp ((q - 1 / (4 * θ)) * K ^ 2) *
                  (weightQ0 (1 / (4 * θ)) v * |2 * boltzmannQPlus μ g v|) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left b1 (Real.exp_nonneg _)
        have b3 := loss_total hμ0 hCL v (hL g hg hgi v) (hW v)
        have hbi : (velBracket v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
        have b4 : CM * CL * (velBracket v)⁻¹ * normH μ g ≤ CM * CL * normH μ g := by
          have := mul_le_mul_of_nonneg_left hbi
            (mul_nonneg (mul_nonneg hCM.le hCL.le) hN0)
          linarith
        have b5 := linearK_le μ g hμ0 q v
        have b6 : weightQ0 q v * |linearK μ g v| ≤
            (Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) + CM * CL) *
              normH μ g := by linarith
        have b7 : (collFreq μ v)⁻¹ ≤ ν0⁻¹ :=
          inv_anti₀ hν0 (le_trans (by nlinarith) (hν v))
        have b8 : (collFreq μ v)⁻¹ * (weightQ0 q v * |linearK μ g v|) ≤
            ν0⁻¹ * ((Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) + CM * CL) *
              normH μ g) := mul_le_mul b7 b6 hT0 (inv_pos.2 hν0).le
        have b9 : ν0⁻¹ * ((Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) +
              CM * CL) * normH μ g) =
            (Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) + CM * CL) / ν0 *
              normH μ g := by rw [div_eq_mul_inv]; ring
        linarith
      · have hvK : K < ‖v‖ := not_le.1 hv
        have b1 : weightQ0 q v * |linearK μ g v| ≤ CK * (velBracket v)⁻¹ * M :=
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _))
            (weight_pos q v).le).trans (hii g M hM0 hg hM v)
        have b2 : (collFreq μ v)⁻¹ * (weightQ0 q v * |linearK μ g v|) ≤
            (ν0 * velBracket v)⁻¹ * (CK * (velBracket v)⁻¹ * M) :=
          mul_le_mul hinv b1 hT0 (inv_pos.2 (mul_pos hν0 hb0)).le
        have b3 : (ν0 * velBracket v)⁻¹ * (CK * (velBracket v)⁻¹ * M) =
            CK / ν0 * (velBracket v ^ 2)⁻¹ * M := by field_simp <;> ring
        have b4 : (velBracket v ^ 2)⁻¹ ≤ (K ^ 2)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          exact pow_le_pow_left₀ hK0.le (hvK.le.trans (br_norm v)) 2
        have b5 : CK / ν0 * (velBracket v ^ 2)⁻¹ * M ≤ CK / ν0 * (K ^ 2)⁻¹ * M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left b4 (by positivity)) hM0
        have b6 : 0 ≤ (Real.exp ((q - 1 / (4 * θ)) * K ^ 2) * (C3 * Real.sqrt A) +
            CM * CL) / ν0 * normH μ g := by positivity
        rw [hKz]
        linarith

private lemma part_iv {μ : Vel → ℝ} {A θ q c ϱ : ℝ} (hA : 0 < A) (hθ : 0 < θ)
    (hμ : ∀ v, μ v = A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)))
    (hc : c = 1 / (2 * θ) - q) (hq1 : 1 / (4 * θ) < q) (hq2 : q < 1 / (2 * θ))
    (hϱ : 0 < ϱ) (hβ : q - 1 / (4 * θ) ≤ 3 * ϱ / 2) :
    ∃ Cq > 0, ∀ (g : Vel → ℝ), Measurable g →
      Integrable (fun v => Real.exp (3 * ϱ * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) →
      ∀ v : Vel, weightQ0 q v * |linearK μ g v| ≤ Cq * normHbeta μ (3 * ϱ / 2) g := by
  first
    | have hμ0 : ∀ v, 0 < μ v := fun v => by rw [hμ]; positivity
      have hμm : Measurable μ := by
        have : μ = fun v => A * Real.exp (-(‖v‖ ^ 2) / (2 * θ)) := funext hμ
        rw [this]
        exact (((measurable_norm.pow_const 2).neg.div_const _).exp).const_mul A
      obtain ⟨C3, hC3, h3⟩ := gain_cs hA hθ hμ hc hq1.le hq2
      obtain ⟨CL, hCL, hL⟩ := loss_bd hA hθ hμ
      obtain ⟨CM, hCM, hW⟩ := weight_mu hA hθ hμ hc hq1.le hq2
      have hsA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
      refine ⟨C3 * Real.sqrt A + CM * CL, by positivity, fun g hg hgi v => ?_⟩
      have hNb : normHbeta μ (3 * ϱ / 2) g =
          Real.sqrt (∫ v : Vel, Real.exp (3 * ϱ * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) := by
        unfold normHbeta
        have : 2 * (3 * ϱ / 2) = 3 * ϱ := by ring
        rw [this]
      have hNb0 : 0 ≤ normHbeta μ (3 * ϱ / 2) g := by rw [hNb]; exact Real.sqrt_nonneg _
      -- the `H` norm is dominated
      have hdom : ∀ v : Vel, (g v) ^ 2 / μ v ≤
          Real.exp (3 * ϱ * ‖v‖ ^ 2) * (g v) ^ 2 / μ v := fun v => by
        refine div_le_div_of_nonneg_right ?_ (hμ0 v).le
        have h1 : 1 ≤ Real.exp (3 * ϱ * ‖v‖ ^ 2) := Real.one_le_exp (by positivity)
        nlinarith [sq_nonneg (g v)]
      have hgi1 : Integrable (fun v => (g v) ^ 2 / μ v) := by
        refine Integrable.mono' hgi ((hg.pow_const 2).div hμm).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hμ0 v).le)]
        exact hdom v
      have hNle : normH μ g ≤ normHbeta μ (3 * ϱ / 2) g := by
        rw [hNb]
        unfold normH normHsq
        exact Real.sqrt_le_sqrt (integral_mono hgi1 hgi hdom)
      -- the weighted square is dominated
      have hdom2 : ∀ v : Vel, (weightQ0 q v * |g v|) ^ 2 ≤
          A * (Real.exp (3 * ϱ * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) := fun v => by
        rw [sq_weight hA hθ hμ]
        refine mul_le_mul_of_nonneg_left ?_ hA.le
        refine div_le_div_of_nonneg_right ?_ (hμ0 v).le
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (sq_nonneg _)
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hgi2 : Integrable fun v : Vel => (weightQ0 q v * |g v|) ^ 2 := by
        refine Integrable.mono' (hgi.const_mul A)
          (((mWeight q).mul (continuous_abs.measurable.comp hg)).pow_const 2).aestronglyMeasurable
          (Filter.Eventually.of_forall fun v => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hdom2 v
      have hsq : Real.sqrt (∫ v : Vel, (weightQ0 q v * |g v|) ^ 2) ≤
          Real.sqrt A * normHbeta μ (3 * ϱ / 2) g := by
        rw [hNb, ← Real.sqrt_mul hA.le, ← integral_const_mul]
        exact Real.sqrt_le_sqrt (integral_mono hgi2 (hgi.const_mul A) hdom2)
      have b1 := (h3 g hg hgi2 v).trans (mul_le_mul_of_nonneg_left hsq hC3.le)
      have b2 := loss_total hμ0 hCL v (hL g hg hgi1 v) (hW v)
      have hb1 := br_one v
      have hbi : (velBracket v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb1
      have hN0 : 0 ≤ normH μ g := by
        unfold normH
        exact Real.sqrt_nonneg _
      have b3 : CM * CL * (velBracket v)⁻¹ * normH μ g ≤ CM * CL * normH μ g := by
        have := mul_le_mul_of_nonneg_left hbi (mul_nonneg (mul_nonneg hCM.le hCL.le) hN0)
        linarith
      have b4 : CM * CL * normH μ g ≤ CM * CL * normHbeta μ (3 * ϱ / 2) g :=
        mul_le_mul_of_nonneg_left hNle (mul_nonneg hCM.le hCL.le)
      have b5 := linearK_le μ g hμ0 q v
      linarith

private lemma maxwellian_form {U : EulerState} (h0 : U.bulkVel = 0) (v : Vel) :
    localMaxwellian U v =
      (U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)) *
        Real.exp (-(‖v‖ ^ 2) / (2 * U.temp)) := by
  first
    | unfold localMaxwellian
      rw [h0, zero_smul, sub_zero]

/-- **Lemma 2.3 (Weighted Carleman–Grad bounds for $K_\mu$, eqs. 2.13–2.16).** -/
theorem lem_carleman_K {Ubar : EulerState} (hU : Ubar.IsPhysical) (h0 : Ubar.bulkVel = 0)
    {q ϱ : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) (hϱ : 0 < ϱ) :
    let μ := localMaxwellian Ubar
    let β := q - 1 / (4 * Ubar.temp)
    let cq := 1 / (2 * Ubar.temp) - q
    ∃ CK > 0, ∃ CK' > 0,
      -- Part (i): Weighted Carleman integral bound
      (∀ (g : Vel → ℝ), Measurable g →
        (∃ M ≥ 0, ∀ v, weightQ0 q v * |g v| ≤ M) →
        ∀ v : Vel,
          weightQ0 q v * |2 * boltzmannQPlus μ g v| ≤
            (Real.pi * Ubar.ρ / ((2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2) * cq)) *
              ∫ ζ : Vel, (Real.exp (-(cq / 2) * ‖v - ζ‖ ^ 2) / ‖v - ζ‖) * weightQ0 q ζ * |g ζ|) ∧
      -- Part (ii): Pointwise decay bound (includes gain term 2 Q^+(μ, g) alongside K_μ g)
      (∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
        (∀ v, weightQ0 q v * |g v| ≤ M) →
        ∀ v : Vel,
          weightQ0 q v * (|2 * boltzmannQPlus μ g v| + |linearK μ g v|) ≤
            CK * (velBracket v)⁻¹ * M) ∧
      -- Part (iii): Split Carleman bound for every K ≥ 1
      (∀ K : ℝ, 1 ≤ K → ∃ CqK > 0,
        ∀ (g : Vel → ℝ) (M : ℝ), 0 ≤ M → Measurable g →
          (∀ v, weightQ0 q v * |g v| ≤ M) →
          ∀ v : Vel,
            (collFreq μ v)⁻¹ * weightQ0 q v * |linearK μ g v| ≤
              CqK * normH μ g + CK' * K ^ (-(2 : ℤ)) * M) ∧
      -- Part (iv): Direct one-step H_{3ϱ/2} → L^∞_q upgrade when β ≤ 3ϱ/2
      (β ≤ 3 * ϱ / 2 → ∃ Cq > 0,
        ∀ (g : Vel → ℝ), Measurable g →
          Integrable (fun v => Real.exp (3 * ϱ * ‖v‖ ^ 2) * (g v) ^ 2 / μ v) →
          ∀ v : Vel, weightQ0 q v * |linearK μ g v| ≤ Cq * normHbeta μ (3 * ϱ / 2) g) := by
  first
    | intro μ β cq
      have hθ : 0 < Ubar.temp := EulerState.temp_pos hU
      have hρ : 0 < Ubar.ρ := hU.1
      have hP : 0 < (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2) :=
        Real.rpow_pos_of_pos (by positivity) _
      have hA : 0 < Ubar.ρ / (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2) := div_pos hρ hP
      have hμ : ∀ v, μ v = (Ubar.ρ / (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2)) *
          Real.exp (-(‖v‖ ^ 2) / (2 * Ubar.temp)) := fun v => maxwellian_form h0 v
      have hcq : cq = 1 / (2 * Ubar.temp) - q := rfl
      have hcq0 : 0 < cq := sub_pos.2 hq2
      have hν0 := nuLowerConst_pos hU
      have hν : ∀ v, nuLowerConst Ubar * velBracket v ≤ collFreq μ v :=
        fun v => (lem_nu_bounds hU h0 v).1
      obtain ⟨CK, hCK, hii⟩ := part_ii hA hθ hμ hcq hq1 hq2
      refine ⟨CK, hCK, CK / nuLowerConst Ubar, div_pos hCK hν0, ?_, hii, ?_, ?_⟩
      · intro g hg hM v
        have h := gain_i hA hθ hμ hcq hq1.le hq2 g hg hM v
        have hconst : Real.pi * (Ubar.ρ / (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2)) / cq =
            Real.pi * Ubar.ρ / ((2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2) * cq) := by
          rw [← mul_div_assoc, div_div]
        rw [hconst] at h
        exact h
      · exact fun K hK => part_iii hA hθ hμ hcq hq1 hq2 hν0 hν hCK hii K hK
      · exact fun hβ => part_iv hA hθ hμ hcq hq1 hq2 hϱ hβ

end HardSphereEuler
