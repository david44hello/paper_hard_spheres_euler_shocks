-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
import Mathlib.MeasureTheory.Group.Integral

/-!
# Section 2.1 & Section 4.2 Algebraic Identities: Exact Kernel Match, Galilean Boost, and Gluing Commutator

Proves completely from scratch (without open placeholders or custom axioms):
1. `measurePreserving_neg_sphereSurfaceMeasure`: Antipodal reflection $\sigma \mapsto -\sigma$
   preserves `sphereSurfaceMeasure d`.
2. `boltzmannQ_eq_DHM` (eq. 1.9 / §2.1): Exact match $Q(F, F)(v) = Q_{\mathrm{DHM}}(F, F)(v)$
   for $c_* = 1/2$.
3. `weightQ_mul_elasticPostVel` (eq. 2.4): Multiplicativity of $w_{q,\bar u}$ under elastic collisions.
4. `weightQ_equiv_unshifted` (eq. 2.5): Two-sided equivalence $c e^{q'|v|^2} \le w_{q,\bar u}(v) \le C e^{q''|v|^2}$.
5. `weightQ_velShift_eq`, `collFreq_velShift`, `boltzmannQ_velShift`, `isTransverselyEven_velShift`
   (eq. 2.2–2.3): Exact Galilean boost invariance.
6. `boltzmannQ_gluing_commutator` (eq. 4.22): Exact algebraic commutator identity
   $\chi Q(F_1, F_1) + (1-\chi) Q(F_2, F_2) - Q(\chi F_1 + (1-\chi) F_2, \chi F_1 + (1-\chi) F_2) =
    \chi(1-\chi) Q(F_1 - F_2, F_1 - F_2)$.
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal RealInnerProductSpace

namespace HardSphereEuler

/-- Antipodal reflection $\sigma \mapsto -\sigma$ preserves the canonical unit-sphere surface measure. -/
theorem measurePreserving_neg_sphereSurfaceMeasure (d : ℕ) :
    MeasurePreserving (fun σ : EuclideanSpace ℝ (Fin d) => -σ)
      (sphereSurfaceMeasure d) (sphereSurfaceMeasure d) := by
  refine ⟨measurable_neg, ?_⟩
  unfold sphereSurfaceMeasure
  rw [Measure.map_smul]
  congr 1
  have hmeas_proj : Measurable (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹ • x) :=
    continuous_norm.measurable.inv.smul measurable_id
  rw [Measure.map_map measurable_neg hmeas_proj]
  have hcomp : ((fun σ : EuclideanSpace ℝ (Fin d) => -σ) ∘
      (fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹ • x)) =
      ((fun x : EuclideanSpace ℝ (Fin d) => ‖x‖⁻¹ • x) ∘ (fun x => -x)) := by
    ext x i
    simp [norm_neg]
  rw [hcomp, ← Measure.map_map hmeas_proj measurable_neg]
  congr 1
  have hneg_vol : Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) volume = volume := by
    let e : EuclideanSpace ℝ (Fin d) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin d) := LinearEquiv.neg ℝ
    have hdet : |(e.symm.toLinearMap).det| = 1 := by
      have : e.symm.toLinearMap = (-1 : ℝ) • LinearMap.id := by ext x i; simp [e]
      rw [this, LinearMap.det_smul, LinearMap.det_id, mul_one, abs_pow, abs_neg, abs_one, one_pow]
    ext s hs
    rw [Measure.map_apply measurable_neg hs]
    have hpre : (fun x : EuclideanSpace ℝ (Fin d) => -x) ⁻¹' s = e ⁻¹' s := rfl
    rw [hpre, Measure.addHaar_preimage_linearEquiv volume e s, hdet]
    simp
  have hset : (fun x : EuclideanSpace ℝ (Fin d) => -x) ⁻¹' puncturedUnitBall d =
      puncturedUnitBall d := by
    ext x
    simp [puncturedUnitBall, Metric.mem_ball]
  have hmeas_ball : MeasurableSet (puncturedUnitBall d) :=
    (Metric.isOpen_ball.sdiff isClosed_singleton).measurableSet
  calc Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) (volume.restrict (puncturedUnitBall d))
      = Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x)
          (volume.restrict ((fun x : EuclideanSpace ℝ (Fin d) => -x) ⁻¹' puncturedUnitBall d)) := by
        rw [hset]
    _ = (Measure.map (fun x : EuclideanSpace ℝ (Fin d) => -x) volume).restrict (puncturedUnitBall d) := by
        exact (Measure.restrict_map measurable_neg hmeas_ball).symm
    _ = volume.restrict (puncturedUnitBall d) := by rw [hneg_vol]
  · exact measurable_neg.aemeasurable

/-- Post-collisional velocity $v'$ is invariant under $\sigma \mapsto -\sigma$. -/
@[simp] lemma elasticPostVel_neg (v vStar σ : Vel) :
    elasticPostVel v vStar (-σ) = elasticPostVel v vStar σ := by
  simp [elasticPostVel, inner_neg_right, smul_neg, neg_smul]

/-- Post-collisional velocity $v_*'$ is invariant under $\sigma \mapsto -\sigma$. -/
@[simp] lemma elasticPostVelStar_neg (v vStar σ : Vel) :
    elasticPostVelStar v vStar (-σ) = elasticPostVelStar v vStar σ := by
  simp [elasticPostVelStar, inner_neg_right, smul_neg, neg_smul]

/-- Exact elementary identity $a_+ + (-a)_+ = |a|$. -/
lemma max_zero_add_max_neg_zero (a : ℝ) : max a 0 + max (-a) 0 = |a| := by
  rcases le_total 0 a with ha | ha
  · rw [max_eq_left ha, max_eq_right (neg_nonpos.mpr ha), abs_of_nonneg ha, add_zero]
  · rw [max_eq_right ha, max_eq_left (neg_nonneg.mpr ha), abs_of_nonpos ha, zero_add]

/-- **Section 2.1 — Exact match of hard-sphere collision operators ($c_* = 1/2$).**
For every $F : \mathbb{R}^3 \to \mathbb{R}$ and $v \in \mathbb{R}^3$ whose angular collision
integrand is integrable for each $v_*$, $Q(F, F)(v) = Q_{\mathrm{DHM}}(F, F)(v)$ identically. -/
theorem boltzmannQ_eq_DHM (F : Vel → ℝ) (v : Vel)
    (hint : ∀ vStar : Vel, Integrable
      (fun σ : Vel => |inner ℝ (v - vStar) σ| *
        (F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) - F v * F vStar))
      (sphereSurfaceMeasure 3)) :
    boltzmannQ F F v = boltzmannQ_DHM F v := by
  unfold boltzmannQ boltzmannQ_DHM
  rw [← integral_const_mul]
  congr 1
  ext vStar
  have hinner :
      (1 / 4 : ℝ) *
        (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
          (F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) +
           F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) -
           F v * F vStar - F v * F vStar) ∂(sphereSurfaceMeasure 3)) =
      (1 / 2 : ℝ) *
        (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
          (F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) -
           F v * F vStar) ∂(sphereSurfaceMeasure 3)) := by
    have hpt : ∀ σ : Vel,
        |inner ℝ (v - vStar) σ| *
          (F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) +
           F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) -
           F v * F vStar - F v * F vStar) =
        2 * (|inner ℝ (v - vStar) σ| *
          (F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) -
           F v * F vStar)) := fun σ => by ring
    simp_rw [hpt, integral_const_mul]
    ring
  rw [hinner]
  set G : Vel → ℝ := fun σ =>
    F (elasticPostVel v vStar σ) * F (elasticPostVelStar v vStar σ) - F v * F vStar
  have hGneg : ∀ σ : Vel, G (-σ) = G σ := fun σ => by
    simp [G]
  have hI1 : Integrable (fun σ : Vel => max (inner ℝ (v - vStar) σ) 0 * G σ)
      (sphereSurfaceMeasure 3) := by
    refine (hint vStar).norm.mono' ?_ ?_
    · have hmeas : AEStronglyMeasurable
          (fun σ : Vel => |inner ℝ (v - vStar) σ| * G σ) (sphereSurfaceMeasure 3) :=
        (hint vStar).aestronglyMeasurable
      have hratio : ∀ σ : Vel, max (inner ℝ (v - vStar) σ) 0 * G σ =
          (if 0 ≤ inner ℝ (v - vStar) σ then (1 : ℝ) else 0) *
            (|inner ℝ (v - vStar) σ| * G σ) := by
        intro σ
        by_cases h : 0 ≤ inner ℝ (v - vStar) σ
        · simp [h, abs_of_nonneg h]
        · have hlt : inner ℝ (v - vStar) σ < 0 := lt_of_not_ge h
          simp [h, max_eq_right hlt.le]
      simp_rw [hratio]
      have hmeas_ind : Measurable (fun σ : Vel => if 0 ≤ inner ℝ (v - vStar) σ then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_le measurable_const (continuous_const.inner continuous_id).measurable)
          measurable_const measurable_const
      exact hmeas_ind.aestronglyMeasurable.mul hmeas
    · refine Filter.Eventually.of_forall (fun σ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      have hle : max (inner ℝ (v - vStar) σ) 0 ≤ |inner ℝ (v - vStar) σ| :=
        max_le (le_abs_self _) (abs_nonneg _)
      calc max (inner ℝ (v - vStar) σ) 0 * |G σ|
          ≤ |inner ℝ (v - vStar) σ| * |G σ| :=
            mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ = ‖|inner ℝ (v - vStar) σ| * G σ‖ := by
            rw [Real.norm_eq_abs, abs_mul, abs_abs]
  have hmp := measurePreserving_neg_sphereSurfaceMeasure 3
  have hI2 : Integrable (fun σ : Vel => max (-(inner ℝ (v - vStar) σ)) 0 * G σ)
      (sphereSurfaceMeasure 3) := by
    have hcomp := (hmp.integrable_comp_emb (MeasurableEquiv.neg Vel).measurableEmbedding).mpr hI1
    convert hcomp using 1
    ext σ
    simp only [Function.comp_apply, inner_neg_right, hGneg]
  have hsym : (∫ σ : Vel, max (-(inner ℝ (v - vStar) σ)) 0 * G σ ∂(sphereSurfaceMeasure 3)) =
      ∫ σ : Vel, max (inner ℝ (v - vStar) σ) 0 * G σ ∂(sphereSurfaceMeasure 3) := by
    have h := hmp.integral_comp (MeasurableEquiv.neg Vel).measurableEmbedding
      (fun σ : Vel => max (inner ℝ (v - vStar) σ) 0 * G σ)
    simpa only [inner_neg_right, hGneg] using h
  have hadd : (∫ σ : Vel, |inner ℝ (v - vStar) σ| * G σ ∂(sphereSurfaceMeasure 3)) =
      (∫ σ : Vel, max (inner ℝ (v - vStar) σ) 0 * G σ ∂(sphereSurfaceMeasure 3)) +
      (∫ σ : Vel, max (-(inner ℝ (v - vStar) σ)) 0 * G σ ∂(sphereSurfaceMeasure 3)) := by
    rw [← integral_add hI1 hI2]
    congr 1
    ext σ
    rw [← add_mul, max_zero_add_max_neg_zero]
  rw [hadd, hsym]
  ring

/-- **Section 2.1, eq. (2.4):** Multiplicative invariance of the shifted Gaussian weight $w_{q,\bar u}$
under elastic collisions for every unit vector $\sigma$. -/
theorem weightQ_mul_elasticPostVel (q ubar : ℝ) (v vStar : Vel) {σ : Vel} (hσ : ‖σ‖ = 1) :
    weightQ q ubar (elasticPostVel v vStar σ) *
      weightQ q ubar (elasticPostVelStar v vStar σ) =
    weightQ q ubar v * weightQ q ubar vStar := by
  unfold weightQ
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  have h1 : ‖elasticPostVel v vStar σ - ubar • e1‖ ^ 2 +
      ‖elasticPostVelStar v vStar σ - ubar • e1‖ ^ 2 =
      ‖v - ubar • e1‖ ^ 2 + ‖vStar - ubar • e1‖ ^ 2 := by
    have hp := elasticPostVel_add_elasticPostVelStar v vStar σ
    have he := norm_sq_elasticPostVel_add_norm_sq v vStar hσ
    simp only [norm_sub_sq_real]
    have hin : inner ℝ (elasticPostVel v vStar σ) (ubar • e1) +
        inner ℝ (elasticPostVelStar v vStar σ) (ubar • e1) =
        inner ℝ v (ubar • e1) + inner ℝ vStar (ubar • e1) := by
      rw [← inner_add_left, hp, inner_add_left]
    linarith
  calc q * ‖elasticPostVel v vStar σ - ubar • e1‖ ^ 2 +
        q * ‖elasticPostVelStar v vStar σ - ubar • e1‖ ^ 2
      = q * (‖elasticPostVel v vStar σ - ubar • e1‖ ^ 2 +
          ‖elasticPostVelStar v vStar σ - ubar • e1‖ ^ 2) := by ring
    _ = q * (‖v - ubar • e1‖ ^ 2 + ‖vStar - ubar • e1‖ ^ 2) := by rw [h1]
    _ = q * ‖v - ubar • e1‖ ^ 2 + q * ‖vStar - ubar • e1‖ ^ 2 := by ring

/-- **Section 2.1, eq. (2.3):** Galilean shift reduces $w_{q,\bar u}$ to $w_q$. -/
theorem weightQ_velShift_eq (q ubar : ℝ) (v : Vel) :
    weightQ q ubar (v + ubar • e1) = weightQ0 q v := by
  simp [weightQ, weightQ0]

lemma norm_e1 : ‖e1‖ = 1 := by
  have hsq : ‖e1‖ ^ 2 = 1 := by
    simp [e1]
  nlinarith [norm_nonneg e1]

/-- **Section 2.1, eq. (2.5):** Two-sided equivalence between shifted and unshifted Gaussian weights
for $0 < q' < q < q''$. -/
theorem weightQ_equiv_unshifted {q' q q'' ubar : ℝ}
    (hq1 : 0 < q') (hq2 : q' < q) (hq3 : q < q'') :
    ∃ c > 0, ∃ C > 0, ∀ v : Vel,
      c * weightQ0 q' v ≤ weightQ q ubar v ∧ weightQ q ubar v ≤ C * weightQ0 q'' v := by
  have hδ1 : 0 < q - q' := sub_pos.mpr hq2
  have hδ2 : 0 < q'' - q := sub_pos.mpr hq3
  refine ⟨Real.exp (-(q * q' / (q - q') * ubar ^ 2)), Real.exp_pos _,
    Real.exp (q * q'' / (q'' - q) * ubar ^ 2), Real.exp_pos _, fun v => ?_⟩
  have hnorm_ub : ‖ubar • e1‖ = |ubar| := by
    rw [norm_smul, Real.norm_eq_abs, norm_e1, mul_one]
  have hcs : |inner ℝ v (ubar • e1)| ≤ ‖v‖ * |ubar| := by
    simpa [hnorm_ub] using abs_real_inner_le_norm v (ubar • e1)
  have hcs1 : -2 * (‖v‖ * |ubar|) ≤ -2 * inner ℝ v (ubar • e1) := by
    linarith [(abs_le.mp hcs).2]
  have hcs2 : -2 * inner ℝ v (ubar • e1) ≤ 2 * (‖v‖ * |ubar|) := by
    linarith [(abs_le.mp hcs).1]
  have hsq : ‖v - ubar • e1‖ ^ 2 = ‖v‖ ^ 2 - 2 * inner ℝ v (ubar • e1) + ubar ^ 2 := by
    rw [norm_sub_sq_real, hnorm_ub, sq_abs]
  constructor
  · unfold weightQ weightQ0
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : 0 ≤ (Real.sqrt (q - q') * ‖v‖ - q / Real.sqrt (q - q') * |ubar|) ^ 2 :=
      sq_nonneg _
    have hsq_r : Real.sqrt (q - q') ^ 2 = q - q' := Real.sq_sqrt hδ1.le
    have hsq_pos : Real.sqrt (q - q') ≠ 0 := (Real.sqrt_pos.mpr hδ1).ne'
    have hexpand :
        (Real.sqrt (q - q') * ‖v‖ - q / Real.sqrt (q - q') * |ubar|) ^ 2 =
        (q - q') * ‖v‖ ^ 2 - 2 * q * (‖v‖ * |ubar|) + q ^ 2 / (q - q') * ubar ^ 2 := by
      have h1 : (q / Real.sqrt (q - q') * |ubar|) ^ 2 = q ^ 2 / (q - q') * ubar ^ 2 := by
        rw [mul_pow, div_pow, hsq_r, sq_abs]
      have h2 : Real.sqrt (q - q') * ‖v‖ * (q / Real.sqrt (q - q') * |ubar|) =
          q * (‖v‖ * |ubar|) := by
        field_simp [hsq_pos]
      have h3 : (Real.sqrt (q - q') * ‖v‖) ^ 2 = (q - q') * ‖v‖ ^ 2 := by
        rw [mul_pow, hsq_r]
      nlinarith
    have hid : q ^ 2 / (q - q') - q = q * q' / (q - q') := by
      field_simp [hδ1.ne']; ring
    rw [hsq]
    nlinarith [hquad, hexpand, hid, hcs1, hq1, hq2]
  · unfold weightQ weightQ0
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hquad : 0 ≤ (Real.sqrt (q'' - q) * ‖v‖ - q / Real.sqrt (q'' - q) * |ubar|) ^ 2 :=
      sq_nonneg _
    have hsq_r : Real.sqrt (q'' - q) ^ 2 = q'' - q := Real.sq_sqrt hδ2.le
    have hsq_pos : Real.sqrt (q'' - q) ≠ 0 := (Real.sqrt_pos.mpr hδ2).ne'
    have hexpand :
        (Real.sqrt (q'' - q) * ‖v‖ - q / Real.sqrt (q'' - q) * |ubar|) ^ 2 =
        (q'' - q) * ‖v‖ ^ 2 - 2 * q * (‖v‖ * |ubar|) + q ^ 2 / (q'' - q) * ubar ^ 2 := by
      have h1 : (q / Real.sqrt (q'' - q) * |ubar|) ^ 2 = q ^ 2 / (q'' - q) * ubar ^ 2 := by
        rw [mul_pow, div_pow, hsq_r, sq_abs]
      have h2 : Real.sqrt (q'' - q) * ‖v‖ * (q / Real.sqrt (q'' - q) * |ubar|) =
          q * (‖v‖ * |ubar|) := by
        field_simp [hsq_pos]
      have h3 : (Real.sqrt (q'' - q) * ‖v‖) ^ 2 = (q'' - q) * ‖v‖ ^ 2 := by
        rw [mul_pow, hsq_r]
      nlinarith
    have hid : q ^ 2 / (q'' - q) + q = q * q'' / (q'' - q) := by
      field_simp [hδ2.ne']; ring
    rw [hsq]
    nlinarith [hquad, hexpand, hid, hcs2, hq1, hq2, hq3]

/-- **Section 2.1:** Velocity-shift invariance of the collision frequency $\nu$. -/
theorem collFreq_velShift (ubar : ℝ) (F : Vel → ℝ) (v : Vel) :
    collFreq (velShift ubar F) v = collFreq F (v + ubar • e1) := by
  unfold collFreq velShift
  congr 1
  have h := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun vStar : Vel => ‖(v + ubar • e1) - vStar‖ * F vStar) (ubar • e1)
  rw [← h]
  congr 1
  ext vStar
  have hsub : (v + ubar • e1) - (vStar + ubar • e1) = v - vStar := by abel
  rw [hsub]

/-- **Section 2.1:** Velocity-shift invariance of `boltzmannQ` under Galilean boosts. -/
theorem boltzmannQ_velShift (ubar : ℝ) (F G : Vel → ℝ) (v : Vel) :
    boltzmannQ (velShift ubar F) (velShift ubar G) v =
    boltzmannQ F G (v + ubar • e1) := by
  unfold boltzmannQ velShift
  congr 1
  have h := integral_add_right_eq_self (μ := (volume : Measure Vel))
    (fun vStar : Vel =>
      ∫ σ : Vel, |inner ℝ ((v + ubar • e1) - vStar) σ| *
        (F (elasticPostVel (v + ubar • e1) vStar σ) *
          G (elasticPostVelStar (v + ubar • e1) vStar σ) +
         G (elasticPostVel (v + ubar • e1) vStar σ) *
          F (elasticPostVelStar (v + ubar • e1) vStar σ) -
         F (v + ubar • e1) * G vStar -
         G (v + ubar • e1) * F vStar) ∂(sphereSurfaceMeasure 3))
    (ubar • e1)
  rw [← h]
  congr 1
  ext vStar
  congr 1
  ext σ
  have hsub : (v + ubar • e1) - (vStar + ubar • e1) = v - vStar := by abel
  have hp1 : elasticPostVel (v + ubar • e1) (vStar + ubar • e1) σ =
      elasticPostVel v vStar σ + ubar • e1 := by
    simp only [elasticPostVel, hsub]; abel
  have hp2 : elasticPostVelStar (v + ubar • e1) (vStar + ubar • e1) σ =
      elasticPostVelStar v vStar σ + ubar • e1 := by
    simp only [elasticPostVelStar, hsub]; abel
  rw [hsub, hp1, hp2]

/-- **Section 2.1:** Separate transverse evenness is preserved under longitudinal Galilean boosts. -/
theorem isTransverselyEven_velShift (ubar : ℝ) {F : Vel → ℝ} (hF : IsTransverselyEven F) :
    IsTransverselyEven (velShift ubar F) := by
  have h2 : ∀ v : Vel, flipV2 v + ubar • e1 = flipV2 (v + ubar • e1) := fun v => by
    ext i
    fin_cases i <;> simp [flipV2, e1]
  have h3 : ∀ v : Vel, flipV3 v + ubar • e1 = flipV3 (v + ubar • e1) := fun v => by
    ext i
    fin_cases i <;> simp [flipV3, e1]
  exact ⟨fun v => by simp only [velShift, h2, hF.1], fun v => by simp only [velShift, h3, hF.2]⟩

/-- **Section 4.2 — Exact algebraic gluing commutator identity.**
For any scalar weight $\chi \in \mathbb{R}$ and any $F_1, F_2 : \mathbb{R}^3 \to \mathbb{R}$
whose pairwise collision integrands are integrable,
$$\chi Q(F_1, F_1) + (1-\chi) Q(F_2, F_2) - Q(\chi F_1 + (1-\chi) F_2, \chi F_1 + (1-\chi) F_2)
  = \chi(1-\chi)\, Q(F_1 - F_2, F_1 - F_2).$$ -/
theorem boltzmannQ_gluing_commutator (χ : ℝ) (F1 F2 : Vel → ℝ) (v : Vel)
    (h11 : ∀ vStar, Integrable
      (fun σ => |inner ℝ (v - vStar) σ| *
        (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
         F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
         F1 v * F1 vStar - F1 v * F1 vStar)) (sphereSurfaceMeasure 3))
    (h22 : ∀ vStar, Integrable
      (fun σ => |inner ℝ (v - vStar) σ| *
        (F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
         F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) -
         F2 v * F2 vStar - F2 v * F2 vStar)) (sphereSurfaceMeasure 3))
    (h12 : ∀ vStar, Integrable
      (fun σ => |inner ℝ (v - vStar) σ| *
        (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
         F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
         F1 v * F2 vStar - F2 v * F1 vStar)) (sphereSurfaceMeasure 3))
    (hV11 : Integrable (fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
        (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
         F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
         F1 v * F1 vStar - F1 v * F1 vStar) ∂(sphereSurfaceMeasure 3)) volume)
    (hV22 : Integrable (fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
        (F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
         F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) -
         F2 v * F2 vStar - F2 v * F2 vStar) ∂(sphereSurfaceMeasure 3)) volume)
    (hV12 : Integrable (fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
        (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
         F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
         F1 v * F2 vStar - F2 v * F1 vStar) ∂(sphereSurfaceMeasure 3)) volume) :
    χ * boltzmannQ F1 F1 v + (1 - χ) * boltzmannQ F2 F2 v -
      boltzmannQ (fun w => χ * F1 w + (1 - χ) * F2 w)
                 (fun w => χ * F1 w + (1 - χ) * F2 w) v =
    χ * (1 - χ) * boltzmannQ (fun w => F1 w - F2 w) (fun w => F1 w - F2 w) v := by
  unfold boltzmannQ
  set I11 : Vel → ℝ := fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
      (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
       F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
       F1 v * F1 vStar - F1 v * F1 vStar) ∂(sphereSurfaceMeasure 3)
  set I22 : Vel → ℝ := fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
      (F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
       F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) -
       F2 v * F2 vStar - F2 v * F2 vStar) ∂(sphereSurfaceMeasure 3)
  set I12 : Vel → ℝ := fun vStar => ∫ σ, |inner ℝ (v - vStar) σ| *
      (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
       F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
       F1 v * F2 vStar - F2 v * F1 vStar) ∂(sphereSurfaceMeasure 3)
  have hcomb : ∀ vStar : Vel,
      (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
        ((χ * F1 (elasticPostVel v vStar σ) + (1 - χ) * F2 (elasticPostVel v vStar σ)) *
         (χ * F1 (elasticPostVelStar v vStar σ) + (1 - χ) * F2 (elasticPostVelStar v vStar σ)) +
         (χ * F1 (elasticPostVel v vStar σ) + (1 - χ) * F2 (elasticPostVel v vStar σ)) *
         (χ * F1 (elasticPostVelStar v vStar σ) + (1 - χ) * F2 (elasticPostVelStar v vStar σ)) -
         (χ * F1 v + (1 - χ) * F2 v) * (χ * F1 vStar + (1 - χ) * F2 vStar) -
         (χ * F1 v + (1 - χ) * F2 v) * (χ * F1 vStar + (1 - χ) * F2 vStar))
        ∂(sphereSurfaceMeasure 3)) =
      χ ^ 2 * I11 vStar + (2 * χ * (1 - χ)) * I12 vStar + (1 - χ) ^ 2 * I22 vStar := by
    intro vStar
    have hpt : ∀ σ : Vel,
        |inner ℝ (v - vStar) σ| *
          ((χ * F1 (elasticPostVel v vStar σ) + (1 - χ) * F2 (elasticPostVel v vStar σ)) *
           (χ * F1 (elasticPostVelStar v vStar σ) + (1 - χ) * F2 (elasticPostVelStar v vStar σ)) +
           (χ * F1 (elasticPostVel v vStar σ) + (1 - χ) * F2 (elasticPostVel v vStar σ)) *
           (χ * F1 (elasticPostVelStar v vStar σ) + (1 - χ) * F2 (elasticPostVelStar v vStar σ)) -
           (χ * F1 v + (1 - χ) * F2 v) * (χ * F1 vStar + (1 - χ) * F2 vStar) -
           (χ * F1 v + (1 - χ) * F2 v) * (χ * F1 vStar + (1 - χ) * F2 vStar)) =
        χ ^ 2 * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
           F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F1 vStar - F1 v * F1 vStar)) +
        (2 * χ * (1 - χ)) * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F2 vStar - F2 v * F1 vStar)) +
        (1 - χ) ^ 2 * (|inner ℝ (v - vStar) σ| *
          (F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) -
           F2 v * F2 vStar - F2 v * F2 vStar)) := fun σ => by ring
    simp_rw [hpt]
    have ha1 := (h11 vStar).const_mul (χ ^ 2)
    have ha2 := (h12 vStar).const_mul (2 * χ * (1 - χ))
    have ha3 := (h22 vStar).const_mul ((1 - χ) ^ 2)
    have hsum12 : Integrable (fun σ =>
        χ ^ 2 * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
           F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F1 vStar - F1 v * F1 vStar)) +
        (2 * χ * (1 - χ)) * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F2 vStar - F2 v * F1 vStar))) (sphereSurfaceMeasure 3) :=
      ha1.add ha2
    rw [integral_add hsum12 ha3, integral_add ha1 ha2,
        integral_const_mul, integral_const_mul, integral_const_mul]
  have hdiff : ∀ vStar : Vel,
      (∫ σ : Vel, |inner ℝ (v - vStar) σ| *
        ((F1 (elasticPostVel v vStar σ) - F2 (elasticPostVel v vStar σ)) *
         (F1 (elasticPostVelStar v vStar σ) - F2 (elasticPostVelStar v vStar σ)) +
         (F1 (elasticPostVel v vStar σ) - F2 (elasticPostVel v vStar σ)) *
         (F1 (elasticPostVelStar v vStar σ) - F2 (elasticPostVelStar v vStar σ)) -
         (F1 v - F2 v) * (F1 vStar - F2 vStar) -
         (F1 v - F2 v) * (F1 vStar - F2 vStar))
        ∂(sphereSurfaceMeasure 3)) =
      I11 vStar - 2 * I12 vStar + I22 vStar := by
    intro vStar
    have hpt : ∀ σ : Vel,
        |inner ℝ (v - vStar) σ| *
          ((F1 (elasticPostVel v vStar σ) - F2 (elasticPostVel v vStar σ)) *
           (F1 (elasticPostVelStar v vStar σ) - F2 (elasticPostVelStar v vStar σ)) +
           (F1 (elasticPostVel v vStar σ) - F2 (elasticPostVel v vStar σ)) *
           (F1 (elasticPostVelStar v vStar σ) - F2 (elasticPostVelStar v vStar σ)) -
           (F1 v - F2 v) * (F1 vStar - F2 vStar) -
           (F1 v - F2 v) * (F1 vStar - F2 vStar)) =
        (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
           F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F1 vStar - F1 v * F1 vStar)) -
        2 * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F2 vStar - F2 v * F1 vStar)) +
        (|inner ℝ (v - vStar) σ| *
          (F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) -
           F2 v * F2 vStar - F2 v * F2 vStar)) := fun σ => by ring
    simp_rw [hpt]
    have hb2 := (h12 vStar).const_mul (2 : ℝ)
    have hsub12 : Integrable (fun σ =>
        (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) +
           F1 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F1 vStar - F1 v * F1 vStar)) -
        2 * (|inner ℝ (v - vStar) σ| *
          (F1 (elasticPostVel v vStar σ) * F2 (elasticPostVelStar v vStar σ) +
           F2 (elasticPostVel v vStar σ) * F1 (elasticPostVelStar v vStar σ) -
           F1 v * F2 vStar - F2 v * F1 vStar))) (sphereSurfaceMeasure 3) :=
      (h11 vStar).sub hb2
    rw [integral_add hsub12 (h22 vStar),
        integral_sub (h11 vStar) hb2,
        integral_const_mul]
  have hL : (∫ vStar, (χ ^ 2 * I11 vStar + (2 * χ * (1 - χ)) * I12 vStar + (1 - χ) ^ 2 * I22 vStar)) =
      χ ^ 2 * (∫ vStar, I11 vStar) + (2 * χ * (1 - χ)) * (∫ vStar, I12 vStar) +
      (1 - χ) ^ 2 * (∫ vStar, I22 vStar) := by
    have hv1 := hV11.const_mul (χ ^ 2)
    have hv2 := hV12.const_mul (2 * χ * (1 - χ))
    have hv3 := hV22.const_mul ((1 - χ) ^ 2)
    have hv12 : Integrable (fun vStar => χ ^ 2 * I11 vStar + 2 * χ * (1 - χ) * I12 vStar) volume :=
      hv1.add hv2
    rw [integral_add hv12 hv3, integral_add hv1 hv2,
        integral_const_mul, integral_const_mul, integral_const_mul]
  have hR : (∫ vStar, (I11 vStar - 2 * I12 vStar + I22 vStar)) =
      (∫ vStar, I11 vStar) - 2 * (∫ vStar, I12 vStar) + (∫ vStar, I22 vStar) := by
    have hv2 := hV12.const_mul (2 : ℝ)
    have hv12 : Integrable (fun vStar => I11 vStar - 2 * I12 vStar) volume :=
      hV11.sub hv2
    rw [integral_add hv12 hV22,
        integral_sub hV11 hv2,
        integral_const_mul]
  simp_rw [hcomb, hdiff]
  change χ * (1 / 4 * ∫ vStar, I11 vStar) + (1 - χ) * (1 / 4 * ∫ vStar, I22 vStar) -
      1 / 4 * (∫ vStar, (χ ^ 2 * I11 vStar + 2 * χ * (1 - χ) * I12 vStar + (1 - χ) ^ 2 * I22 vStar)) =
    χ * (1 - χ) * (1 / 4 * ∫ vStar, (I11 vStar - 2 * I12 vStar + I22 vStar))
  rw [hL, hR]
  ring

end HardSphereEuler
