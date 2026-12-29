-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import HardSphereEuler.Defs
public import HardSphereEuler.ExternalInputs
public import HardSphereEuler.Proofs.NonEqUpgrade
import Mathlib

@[expose] public section

open MeasureTheory Real Set Filter
open scoped ENNReal RealInnerProductSpace Topology

namespace HardSphereEuler

private abbrev SlabField := ℝ → ℝ → Vel → ℝ

private lemma slab_weight_pos (q u : ℝ) (v : Vel) :
    0 < weightQ q u v :=
  Real.exp_pos _

private lemma slab_crossing {a b D K : ℝ} {y : ℝ → ℝ}
    (hab : a ≤ b) (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hy : Continuous y) (ha : y a ≤ 0)
    (hinc : ∀ c ∈ Icc a b, (∀ s ∈ Ioc c b, D / 2 < y s) →
      y b - y c ≤ K * D * (b - c))
    (hshort : K * (b - a) ≤ 1 / 4) :
    y b ≤ 3 / 4 * D := by
  let S := Icc a b ∩ {s | y s ≤ D / 2}
  have hS : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le hy continuous_const)
  have hne : S.Nonempty := ⟨a, ⟨le_rfl, hab⟩, by
    change y a ≤ D / 2
    linarith⟩
  obtain ⟨c, hc, hmax⟩ := hS.exists_isGreatest hne
  have hc₁ : c ∈ Icc a b := hc.1
  have hc₂ : y c ≤ D / 2 := hc.2
  have hlast : ∀ s ∈ Ioc c b, D / 2 < y s := by
    intro s hs
    by_contra! h
    have hs' : s ∈ S := ⟨⟨hc₁.1.trans hs.1.le, hs.2⟩, h⟩
    exact (not_le_of_gt hs.1) (hmax hs')
  have hi := hinc c hc₁ hlast
  have hk : K * (b - c) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hc₁.1 b) hK).trans hshort
  have hmul := mul_le_mul_of_nonneg_right hk hD
  nlinarith only [hi, hc₂, hmul]

private lemma slab_xshift (d : Vel → ℝ) (hd : Measurable d) :
    MeasurePreserving (fun p : ℝ × Vel => (p.1 - d p.2, p.2))
      volume volume := by
  have hm : Measurable (Function.uncurry (fun (v : Vel) (x : ℝ) => x + -d v)) :=
    measurable_snd.add (hd.comp measurable_fst).neg
  have h₁ : MeasurePreserving (fun p : Vel × ℝ => (p.1, p.2 + -d p.1))
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure Vel).prod (volume : Measure ℝ)) :=
    (MeasurePreserving.id (volume : Measure Vel)).skew_product
      (g := fun (v : Vel) (x : ℝ) => x + -d v) hm
      (Eventually.of_forall fun v =>
        (measurePreserving_add_right (volume : Measure ℝ) (-d v)).map_eq)
  have h₂ : MeasurePreserving (Prod.swap : ℝ × Vel → Vel × ℝ)
      ((volume : Measure ℝ).prod (volume : Measure Vel))
      ((volume : Measure Vel).prod (volume : Measure ℝ)) :=
    Measure.measurePreserving_swap
  have h₃ : MeasurePreserving (Prod.swap : Vel × ℝ → ℝ × Vel)
      ((volume : Measure Vel).prod (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure Vel)) :=
    Measure.measurePreserving_swap
  simp only [sub_eq_add_neg]
  exact h₃.comp (h₁.comp h₂)

private lemma slab_coord_meas : Measurable (fun v : Vel => v 0) := by
  have h : Continuous (fun v : Vel => v 0) := by
    first
    | fun_prop
    | exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
  exact h.measurable

private lemma slab_shear (a : ℝ) :
    MeasurePreserving (fun p : ℝ × Vel => (p.1 - a * p.2 0, p.2))
      volume volume :=
  slab_xshift (fun v => a * v 0) (slab_coord_meas.const_mul a)

private lemma slab_ae_product {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {m : Measure α} {n : Measure β} [SFinite m] [SFinite n] {P : α × β → Prop}
    (hm : MeasurableSet {z | P z}) (h : ∀ᵐ x ∂m, ∀ᵐ y ∂n, P (x, y)) :
    ∀ᵐ z ∂(m.prod n), P z := by
  first
  | exact (Measure.ae_prod_iff_ae_ae hm).2 h
  | rw [ae_iff]
    refine (Measure.measure_prod_null hm.compl).2 ?_
    filter_upwards [h] with x hx
    exact ae_iff.mp hx

private lemma slab_integral_meas {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {m : Measure β} [SFinite m]
    {f : α → β → ℝ} (hf : Measurable (fun p : α × β => f p.1 p.2)) :
    Measurable (fun x => ∫ y, f x y ∂m) := by
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 800000 in
private lemma slab_Q_meas {F : SlabField}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel =>
      boltzmannQ (F p.1 p.2.1) (F p.1 p.2.1) p.2.2) := by
  let f := fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2
  have hf : Measurable f := hm
  change Measurable (fun p : ℝ × ℝ × Vel =>
    (1 / 4 : ℝ) * ∫ u : Vel, ∫ σ : Vel, |inner ℝ (p.2.2 - u) σ| *
      (f (p.1, p.2.1, elasticPostVel p.2.2 u σ) *
         f (p.1, p.2.1, elasticPostVelStar p.2.2 u σ) +
       f (p.1, p.2.1, elasticPostVel p.2.2 u σ) *
         f (p.1, p.2.1, elasticPostVelStar p.2.2 u σ) -
       f (p.1, p.2.1, p.2.2) * f (p.1, p.2.1, u) -
       f (p.1, p.2.1, p.2.2) * f (p.1, p.2.1, u)) ∂sphereSurfaceMeasure 3)
  apply Measurable.const_mul
  apply slab_integral_meas
  apply slab_integral_meas
  simp only [elasticPostVel, elasticPostVelStar]
  fun_prop

private lemma slab_time_ae {a b : ℝ} {P : ℝ × ℝ × Vel → Prop}
    (hm : MeasurableSet {z | P z})
    (h : ∀ s ∈ Icc a b, ∀ᵐ p : ℝ × Vel, P (s, p)) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc a b), P (s, p) := by
  let m := (volume : Measure ℝ).restrict (Icc a b)
  let n := (volume : Measure (ℝ × Vel))
  have hp : ∀ᵐ z ∂m.prod n, P z := by
    apply slab_ae_product hm
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact h s hs
  have hswap : MeasurePreserving (Prod.swap : (ℝ × Vel) × ℝ → ℝ × ℝ × Vel)
      (n.prod m) (m.prod n) := Measure.measurePreserving_swap
  exact Measure.ae_ae_of_ae_prod (hswap.quasiMeasurePreserving.ae hp)

private lemma slab_meas_imp {α : Type*} [MeasurableSpace α] {P Q : α → Prop}
    (hp : MeasurableSet {x | P x}) (hq : MeasurableSet {x | Q x}) :
    MeasurableSet {x | P x → Q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

private lemma slab_primitive_meas {α : Type*} [MeasurableSpace α]
    {H : α → ℝ → ℝ}
    (hm : Measurable (fun z : ℝ × α => H z.2 z.1)) :
    Measurable (fun z : ℝ × α => ∫ s in Ioc 0 z.1, H z.2 s) := by
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply slab_integral_meas
  have h : Measurable (fun z : (ℝ × α) × ℝ => H z.1.2 z.2) :=
    hm.comp (measurable_snd.prodMk measurable_fst.snd)
  have hs : MeasurableSet {z : (ℝ × α) × ℝ | z.2 ∈ Ioc 0 z.1.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  exact h.indicator hs

private noncomputable def slabPath (w ε A : ℝ) (H : ℝ → ℝ) (r : ℝ) : ℝ :=
  w * (-(A + ε⁻¹ * ∫ s in Ioc 0 r, H s))

private lemma slab_path_barrier {a b w ε A C D : ℝ} {H : ℝ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hε : 0 < ε)
    (hi : IntegrableOn H (Icc 0 b))
    (hstart : slabPath w ε A H a ≤ 0)
    (hforce : ∀ᵐ s ∂volume.restrict (Icc a b),
      D / 2 < slabPath w ε A H s → w * (-H s) ≤ C * D) :
    ∃ y : ℝ → ℝ, Continuous y ∧ y a ≤ 0 ∧ y b = slabPath w ε A H b ∧
      ∀ c ∈ Icc a b, (∀ s ∈ Ioc c b, D / 2 < y s) →
        y b - y c ≤ C / ε * D * (b - c) := by
  have hb := ha.trans hab
  let clip := fun r : ℝ => max 0 (min r b)
  have hclip : Continuous clip := by
    unfold clip
    fun_prop
  have hmem (r : ℝ) : clip r ∈ Icc 0 b :=
    ⟨le_max_left _ _, max_le hb (min_le_right _ _)⟩
  have heq (r : ℝ) (hr : r ∈ Icc 0 b) : clip r = r := by
    dsimp [clip]
    rw [min_eq_left hr.2, max_eq_right hr.1]
  have hprim : ContinuousOn (fun r => ∫ s in Ioc 0 r, H s) (Icc 0 b) :=
    intervalIntegral.continuousOn_primitive hi
  have hcont : ContinuousOn (slabPath w ε A H) (Icc 0 b) :=
    continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul hprim)).neg
  let y := fun r => slabPath w ε A H (clip r)
  have hy (r : ℝ) (hr : r ∈ Icc 0 b) : y r = slabPath w ε A H r := by
    dsimp only [y]
    rw [heq r hr]
  refine ⟨y, hcont.comp_continuous hclip hmem, ?_, hy b ⟨hb, le_rfl⟩, ?_⟩
  · rw [hy a ⟨ha, hab⟩]
    exact hstart
  intro c hc hlast
  have hc₀ := ha.trans hc.1
  have hsub : Ioc c b ⊆ Icc a b :=
    fun _ hs => ⟨hc.1.trans hs.1.le, hs.2⟩
  have hsub' : Ioc c b ⊆ Icc 0 b :=
    fun _ hs => ⟨hc₀.trans hs.1.le, hs.2⟩
  have hcb : IntegrableOn H (Ioc c b) := hi.mono_set hsub'
  have hmono : (volume : Measure ℝ).restrict (Ioc c b) ≤
      volume.restrict (Icc a b) :=
    Measure.restrict_mono hsub le_rfl
  have hle : ∀ᵐ s ∂volume.restrict (Ioc c b), w * (-H s) ≤ C * D := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_mono hmono hforce]
      with s hs h
    apply h
    rw [← hy s (hsub' hs)]
    exact hlast s hs
  have hbound : (∫ s in Ioc c b, w * (-H s)) ≤
      ∫ _s in Ioc c b, C * D :=
    integral_mono_ae (hcb.neg.const_mul w) (integrable_const _) hle
  rw [integral_const_mul, integral_neg, setIntegral_const, smul_eq_mul] at hbound
  have hvol : volume.real (Ioc c b) = b - c := by
    simp [Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal,
      sub_nonneg.mpr hc.2]
  rw [hvol] at hbound
  have h₁ : IntervalIntegrable H volume 0 c := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc₀]
    exact hi.mono_set fun _ hs => ⟨hs.1.le, hs.2.trans hc.2⟩
  have h₂ : IntervalIntegrable H volume c b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.2]
    exact hcb
  have hadd := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  rw [intervalIntegral.integral_of_le hc₀, intervalIntegral.integral_of_le hc.2,
    intervalIntegral.integral_of_le hb] at hadd
  rw [hy b ⟨hb, le_rfl⟩, hy c ⟨hc₀, hc.2⟩]
  unfold slabPath
  rw [← hadd, div_eq_mul_inv]
  have hh := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hε.le)
  linarith only [hh]

def SlabVelocityLip (μ w ν : Vel → ℝ) (ρ C : ℝ) : Prop :=
  ∀ (f g : Vel → ℝ) (D : ℝ), 0 ≤ D → Measurable f → Measurable g →
    (∀ᵐ v : Vel, w v * |f v - μ v| ≤ ρ) →
    (∀ᵐ v : Vel, w v * |g v - μ v| ≤ ρ) →
    (∀ᵐ v : Vel, w v * |f v - g v| ≤ D) →
    ∀ᵐ v : Vel, w v *
      |boltzmannQ f f v - boltzmannQ g g v + ν v * (f v - g v)| ≤
        (C + ν v / 4) * D

private abbrev SlabPair := (Vel × Vel) × Vel

private noncomputable abbrev slabPairVol : Measure SlabPair :=
  ((volume : Measure Vel).prod (volume : Measure Vel)).prod (sphereSurfaceMeasure 3)

private noncomputable def slabPost (z : SlabPair) : SlabPair :=
  ((elasticPostVel z.1.1 z.1.2 z.2, elasticPostVelStar z.1.1 z.1.2 z.2), z.2)

private lemma slab_post_mp : MeasurePreserving slabPost slabPairVol slabPairVol := by
  let m := (volume : Measure Vel).prod (volume : Measure Vel)
  let n := sphereSurfaceMeasure 3
  let g := fun (σ : Vel) (p : Vel × Vel) =>
    (elasticPostVel p.1 p.2 σ, elasticPostVelStar p.1 p.2 σ)
  have hm : Measurable (Function.uncurry g) := by
    dsimp only [Function.uncurry, g, elasticPostVel, elasticPostVelStar]
    fun_prop
  have hg : ∀ᵐ σ ∂n, Measure.map (g σ) m = m := by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
    exact (measurePreserving_elasticCollisionEquiv σ hσ).map_eq
  have h₁ : MeasurePreserving (fun z : Vel × (Vel × Vel) => (z.1, g z.1 z.2))
      (n.prod m) (n.prod m) :=
    (MeasurePreserving.id n).skew_product (g := g) hm hg
  have h₂ : MeasurePreserving (Prod.swap : SlabPair → Vel × (Vel × Vel))
      (m.prod n) (n.prod m) := Measure.measurePreserving_swap
  have h₃ : MeasurePreserving (Prod.swap : Vel × (Vel × Vel) → SlabPair)
      (n.prod m) (m.prod n) := Measure.measurePreserving_swap
  exact h₃.comp (h₁.comp h₂)

private lemma slab_Q_congr {f g : Vel → ℝ}
    (h : ∀ᵐ v : Vel, f v = g v) :
    ∀ᵐ v : Vel, boltzmannQ f f v = boltzmannQ g g v := by
  have h₁ : ∀ᵐ p ∂((volume : Measure Vel).prod (volume : Measure Vel)),
      f p.1 = g p.1 ∧ f p.2 = g p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h).and
      (Measure.quasiMeasurePreserving_snd.ae h)
  have h₂ : ∀ᵐ z ∂slabPairVol,
      f z.1.1 = g z.1.1 ∧ f z.1.2 = g z.1.2 :=
    Measure.quasiMeasurePreserving_fst.ae h₁
  have h₃ := slab_post_mp.quasiMeasurePreserving.ae h₂
  have h₄ := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod h₃)
  filter_upwards [h, h₄] with v hv hp
  unfold boltzmannQ
  congr 1
  apply integral_congr_ae
  filter_upwards [h, hp] with u hu hσ
  apply integral_congr_ae
  filter_upwards [hσ] with σ hs
  change f (elasticPostVel v u σ) = g (elasticPostVel v u σ) ∧
    f (elasticPostVelStar v u σ) = g (elasticPostVelStar v u σ) at hs
  rw [hs.1, hs.2, hv, hu]

private def SlabPointLip (μ w ν : Vel → ℝ) (ρ C : ℝ) : Prop :=
  ∀ (f g : Vel → ℝ) (D : ℝ), 0 ≤ D → Measurable f → Measurable g →
    (∀ v, w v * |f v - μ v| ≤ ρ) →
    (∀ v, w v * |g v - μ v| ≤ ρ) →
    (∀ v, w v * |f v - g v| ≤ D) →
    ∀ v, w v * |boltzmannQ f f v - boltzmannQ g g v + ν v * (f v - g v)| ≤
      (C + ν v / 4) * D

private lemma slab_point_to_ae {μ w ν : Vel → ℝ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hμ : Measurable μ) (hw : Measurable w)
    (hlip : SlabPointLip μ w ν ρ C) :
    SlabVelocityLip μ w ν ρ C := by
  classical
  intro f g D hD hf hg hfb hgb hdiff
  let S := {v : Vel | w v * |f v - μ v| ≤ ρ ∧
    w v * |g v - μ v| ≤ ρ ∧ w v * |f v - g v| ≤ D}
  have hS : MeasurableSet S :=
    (measurableSet_le (hw.mul (hf.sub hμ).abs) measurable_const).inter
      ((measurableSet_le (hw.mul (hg.sub hμ).abs) measurable_const).inter
        (measurableSet_le (hw.mul (hf.sub hg).abs) measurable_const))
  have hae : ∀ᵐ v : Vel, v ∈ S := hfb.and (hgb.and hdiff)
  let F := S.piecewise f μ
  let G := S.piecewise g μ
  have hF : Measurable F := hf.piecewise hS hμ
  have hG : Measurable G := hg.piecewise hS hμ
  have heF : ∀ᵐ v : Vel, f v = F v := by
    filter_upwards [hae] with v hv
    simp [F, hv]
  have heG : ∀ᵐ v : Vel, g v = G v := by
    filter_upwards [hae] with v hv
    simp [G, hv]
  have hb (v : Vel) :
      w v * |F v - μ v| ≤ ρ ∧ w v * |G v - μ v| ≤ ρ ∧
        w v * |F v - G v| ≤ D := by
    by_cases hv : v ∈ S
    · simp only [F, G, Set.piecewise, if_pos hv]
      exact hv
    · simp [F, G, hv, hρ.le, hD]
  have hh := hlip F G D hD hF hG (fun v => (hb v).1)
    (fun v => (hb v).2.1) (fun v => (hb v).2.2)
  filter_upwards [heF, heG, slab_Q_congr heF, slab_Q_congr heG]
    with v hv hw' hq hq'
  rw [hq, hq', hv, hw']
  exact hh v

private lemma slab_boost_point_lip {U V : EulerState} {q ρ C : ℝ}
    (hμ : velShift U.bulkVel (localMaxwellian U) = localMaxwellian V)
    (hlip : SlabPointLip (localMaxwellian V) (weightQ0 q)
      (collFreq (localMaxwellian V)) ρ C) :
    SlabPointLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C := by
  intro f g D hD hf hg hfb hgb hdiff v
  let u := U.bulkVel
  have hfm : Measurable (velShift u f) := by
    unfold velShift
    fun_prop
  have hgm : Measurable (velShift u g) := by
    unfold velShift
    fun_prop
  have h₁ (z : Vel) :
      weightQ0 q z * |velShift u f z - localMaxwellian V z| ≤ ρ := by
    rw [← hμ, ← weightQ_velShift_eq q u z]
    exact hfb (z + u • e1)
  have h₂ (z : Vel) :
      weightQ0 q z * |velShift u g z - localMaxwellian V z| ≤ ρ := by
    rw [← hμ, ← weightQ_velShift_eq q u z]
    exact hgb (z + u • e1)
  have h₃ (z : Vel) :
      weightQ0 q z * |velShift u f z - velShift u g z| ≤ D := by
    rw [← weightQ_velShift_eq q u z]
    exact hdiff (z + u • e1)
  have hh := hlip _ _ D hD hfm hgm h₁ h₂ h₃ (v - u • e1)
  rw [← hμ, collFreq_velShift, boltzmannQ_velShift, boltzmannQ_velShift,
    ← weightQ_velShift_eq q u] at hh
  simpa only [velShift, u, sub_add_cancel] using hh

private lemma slab_rest_state {U : EulerState} (hU : U.IsPhysical) :
    ∃ V : EulerState, V.IsPhysical ∧ V.bulkVel = 0 ∧ V.temp = U.temp ∧
      velShift U.bulkVel (localMaxwellian U) = localMaxwellian V := by
  let V : EulerState := ⟨U.ρ, 0, 3 * U.ρ * U.temp / 2⟩
  have hr := hU.1
  have ht := EulerState.temp_pos hU
  have hV : V.IsPhysical := by
    refine ⟨hr, ?_⟩
    change (0 : ℝ) ^ 2 < 2 * U.ρ * (3 * U.ρ * U.temp / 2)
    rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hv : V.bulkVel = 0 := by simp [V, EulerState.bulkVel]
  have hθ : V.temp = U.temp := by
    change (2 * U.ρ * (3 * U.ρ * U.temp / 2) - (0 : ℝ) ^ 2) /
      (3 * U.ρ ^ 2) = U.temp
    field_simp
    <;> ring
  refine ⟨V, hV, hv, hθ, ?_⟩
  funext v
  unfold velShift localMaxwellian
  rw [hv, hθ, zero_smul, sub_zero, add_sub_cancel_right]

private lemma slab_exp_integrable {q : ℝ} (hq : 0 < q) :
    Integrable (fun v : Vel => Real.exp (-(q / 2) * ‖v‖ ^ 2)) := by
  let r := Real.sqrt q
  have hr : 0 < r := Real.sqrt_pos.2 hq
  have hr2 : r ^ 2 = q := Real.sq_sqrt hq.le
  have hstd := integrable_standardMaxwellian 3
  have hsm : Measurable (standardMaxwellian 3) := by
    unfold standardMaxwellian globalMaxwellian
    fun_prop
  have hm : Measurable (fun v : Vel => r • v) := by fun_prop
  have hmap : Integrable (standardMaxwellian 3)
      (Measure.map (fun v : Vel => r • v) volume) := by
    rw [Measure.map_addHaar_smul _ hr.ne']
    exact hstd.smul_measure ENNReal.ofReal_ne_top
  have hscaled : Integrable (fun v : Vel => standardMaxwellian 3 (r • v)) :=
    (integrable_map_measure hsm.aestronglyMeasurable hm.aemeasurable).mp hmap
  let c := (2 * Real.pi * 1) ^ (-(↑(3 : ℕ) : ℝ) / 2)
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have he (v : Vel) :
      standardMaxwellian 3 (r • v) = c * Real.exp (-(q / 2) * ‖v‖ ^ 2) := by
    change 1 * c * Real.exp (-‖r • v - (0 : Vel)‖ ^ 2 / (2 * 1)) = _
    rw [one_mul, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hr, mul_pow, hr2]
    congr 2
    ring
  have hh := hscaled.const_mul c⁻¹
  simpa only [he, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] using hh

private noncomputable def slabEnv (q : ℝ) (v : Vel) : ℝ :=
  (1 + ‖v‖) * (weightQ0 q v)⁻¹

private lemma slab_env_pos (q : ℝ) (v : Vel) : 0 < slabEnv q v := by
  unfold slabEnv weightQ0
  positivity

private lemma slab_env_int {q : ℝ} (hq : 0 < q) : Integrable (slabEnv q) := by
  have hm : Measurable (slabEnv q) := by
    unfold slabEnv weightQ0
    fun_prop
  refine ((slab_exp_integrable hq).const_mul (2 + 2 / q)).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with v
  have h₁ : 1 ≤ Real.exp (q / 2 * ‖v‖ ^ 2) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have h₂ : ‖v‖ ^ 2 ≤ 2 / q * Real.exp (q / 2 * ‖v‖ ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hq]
    linarith [Real.add_one_le_exp (q / 2 * ‖v‖ ^ 2)]
  have h₃ : 1 + ‖v‖ ≤ (2 + 2 / q) * Real.exp (q / 2 * ‖v‖ ^ 2) := by
    rw [add_mul]
    nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
  rw [Real.norm_eq_abs, abs_of_pos (slab_env_pos q v)]
  unfold slabEnv weightQ0
  rw [← Real.exp_neg]
  calc
    _ ≤ (2 + 2 / q) * Real.exp (q / 2 * ‖v‖ ^ 2) *
        Real.exp (-(q * ‖v‖ ^ 2)) :=
      mul_le_mul_of_nonneg_right h₃ (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring

private def SlabPt (q M : ℝ) (f : Vel → ℝ) : Prop :=
  ∀ v, weightQ0 q v * |f v| ≤ M

private lemma slab_pt_unweight {q M : ℝ} {f : Vel → ℝ}
    (h : SlabPt q M f) (v : Vel) :
    |f v| ≤ M * (weightQ0 q v)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (show 0 < weightQ0 q v from Real.exp_pos _),
    mul_comm]
  exact h v

private lemma slab_pt_mu {U : EulerState} (hU : U.IsPhysical) (h0 : U.bulkVel = 0)
    {q : ℝ} (hq : q < 1 / (2 * U.temp)) :
    ∃ A > 0, SlabPt q A (localMaxwellian U) := by
  let A := U.ρ / (2 * Real.pi * U.temp) ^ ((3 : ℝ) / 2)
  have hr := hU.1
  have ht := EulerState.temp_pos hU
  have hA : 0 < A := by
    unfold A
    positivity
  refine ⟨A, hA, ?_⟩
  intro v
  rw [abs_of_pos (localMaxwellian_pos hU v)]
  unfold weightQ0 localMaxwellian
  rw [h0, zero_smul, sub_zero, mul_left_comm, ← Real.exp_add]
  apply mul_le_of_le_one_right hA.le
  apply Real.exp_le_one_iff.mpr
  have hh := mul_le_mul_of_nonneg_right hq.le (sq_nonneg ‖v‖)
  rw [div_eq_mul_inv, one_mul] at hh
  rw [div_eq_mul_inv]
  linarith

private lemma slab_freq_int {q : ℝ} (hq : 0 < q) (v : Vel) :
    Integrable (fun u : Vel => ‖v - u‖ * (weightQ0 q u)⁻¹) := by
  refine ((slab_env_int hq).const_mul (1 + ‖v‖)).mono'
    (by unfold weightQ0; fun_prop) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_nonneg (by unfold weightQ0; positivity)]
  unfold slabEnv
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by unfold weightQ0; positivity)
  apply (norm_sub_le v u).trans
  nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg u)]

private lemma slab_pt_moment {q A : ℝ} (hq : 0 < q) (hA : 0 ≤ A)
    {f : Vel → ℝ} (hf : Measurable f) (hb : SlabPt q A f) :
    Integrable f ∧ Integrable (fun u : Vel => ‖u‖ * f u) ∧
      ∀ v : Vel, Integrable (fun u => ‖v - u‖ * f u) := by
  have hi := (slab_env_int hq).const_mul A
  have hw (u : Vel) : 0 < weightQ0 q u := Real.exp_pos _
  have h₁ : Integrable f := by
    refine hi.mono' hf.aestronglyMeasurable ?_
    filter_upwards with u
    rw [Real.norm_eq_abs]
    apply (slab_pt_unweight hb u).trans
    unfold slabEnv
    apply mul_le_mul_of_nonneg_left _ hA
    exact le_mul_of_one_le_left (inv_nonneg.mpr (hw u).le)
      (le_add_of_nonneg_right (norm_nonneg _))
  have h₂ : Integrable (fun u : Vel => ‖u‖ * f u) := by
    refine hi.mono' (by fun_prop) ?_
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (slab_pt_unweight hb u) (norm_nonneg _)).trans
    unfold slabEnv
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hA
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (hw u).le)
  refine ⟨h₁, h₂, ?_⟩
  intro v
  refine ((slab_freq_int hq v).const_mul A).mono' (by fun_prop) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg _), mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (slab_pt_unweight hb u) (norm_nonneg _)

private lemma slab_freq_compare {q A : ℝ} (hq : 0 < q) (hA : 0 ≤ A)
    {μ : Vel → ℝ} (hm : Measurable μ) (hp : ∀ v, 0 < μ v)
    (hb : SlabPt q A μ) :
    ∃ K > 0, ∀ v : Vel,
      collFreq (fun u => (weightQ0 q u)⁻¹) v ≤ K + K * collFreq μ v := by
  let m := ∫ u : Vel, μ u
  let b := ∫ u : Vel, slabEnv q u
  let a := ∫ u : Vel, ‖u‖ * μ u
  obtain ⟨hi, hui, hvi⟩ := slab_pt_moment hq hA hm hb
  have hm₀ : 0 < m := by
    have hn : 0 ≤ m := integral_nonneg fun v => (hp v).le
    apply lt_of_le_of_ne hn
    intro he
    have hz := (integral_eq_zero_iff_of_nonneg (fun v => (hp v).le) hi).mp he.symm
    obtain ⟨v, hv⟩ := hz.exists
    exact (hp v).ne' hv
  have hb₀ : 0 ≤ b := integral_nonneg fun v => (slab_env_pos q v).le
  have ha₀ : 0 ≤ a :=
    integral_nonneg fun v => mul_nonneg (norm_nonneg _) (hp v).le
  let k₁ := Real.pi * b + b / m * (Real.pi * a)
  let k₂ := b / m
  have hk₁ : 0 ≤ k₁ := by unfold k₁; positivity
  have hk₂ : 0 ≤ k₂ := by unfold k₂; positivity
  refine ⟨k₁ + k₂ + 1, by positivity, ?_⟩
  intro v
  have hν : 0 ≤ collFreq μ v :=
    mul_nonneg Real.pi_pos.le
      (integral_nonneg fun u => mul_nonneg (norm_nonneg _) (hp u).le)
  have hl : ‖v‖ * m ≤ (∫ u : Vel, ‖v - u‖ * μ u) + a := by
    dsimp only [m, a]
    rw [← integral_const_mul, ← integral_add (hvi v) hui]
    apply integral_mono (hi.const_mul _) ((hvi v).add hui)
    intro u
    change ‖v‖ * μ u ≤ ‖v - u‖ * μ u + ‖u‖ * μ u
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp u).le
    simpa only [sub_add_cancel] using norm_add_le (v - u) u
  have hu : collFreq (fun u => (weightQ0 q u)⁻¹) v ≤
      Real.pi * ((1 + ‖v‖) * b) := by
    unfold collFreq
    apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
    dsimp only [b]
    rw [← integral_const_mul]
    apply integral_mono (slab_freq_int hq v) ((slab_env_int hq).const_mul _)
    intro u
    change ‖v - u‖ * (weightQ0 q u)⁻¹ ≤
      (1 + ‖v‖) * ((1 + ‖u‖) * (weightQ0 q u)⁻¹)
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by unfold weightQ0; positivity)
    apply (norm_sub_le v u).trans
    nlinarith [mul_nonneg (norm_nonneg v) (norm_nonneg u)]
  have hl' : Real.pi * ‖v‖ * m ≤ collFreq μ v + Real.pi * a := by
    unfold collFreq
    linarith only [mul_le_mul_of_nonneg_left hl Real.pi_pos.le]
  have hmul := mul_le_mul_of_nonneg_left hl' hk₂
  have he : k₂ * (Real.pi * ‖v‖ * m) = Real.pi * ‖v‖ * b := by
    unfold k₂
    field_simp
  rw [he] at hmul
  have hsmall : Real.pi * ((1 + ‖v‖) * b) ≤ k₁ + k₂ * collFreq μ v := by
    change Real.pi * ((1 + ‖v‖) * b) ≤
      Real.pi * b + k₂ * (Real.pi * a) + k₂ * collFreq μ v
    linarith only [hmul]
  apply (hu.trans hsmall).trans
  exact add_le_add (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) hν)

private lemma slab_radial_one :
    (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) = 1 / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (1 : ℝ))
    (by norm_num) (by norm_num)
  have e : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  rw [e, Real.Gamma_one] at h
  have k : (∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2)) =
      ∫ r in Ioi (0 : ℝ), r ^ (1 : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    simp only [Real.rpow_one, Real.rpow_two]
  rw [k, h]
  norm_num

private noncomputable def slabGF (i : Fin 3) (t : ℝ) : ℝ :=
  (if i = 0 then |t| else 1) * Real.exp (-t ^ 2)

private lemma slab_gf_zero (t : ℝ) :
    slabGF 0 t = |t| * Real.exp (-t ^ 2) := by simp [slabGF]

private lemma slab_gf_one (t : ℝ) :
    slabGF 1 t = Real.exp (-t ^ 2) := by simp [slabGF]

private lemma slab_gf_two (t : ℝ) :
    slabGF 2 t = Real.exp (-t ^ 2) := by simp [slabGF]

private lemma slab_gf_zero_integral : (∫ t : ℝ, slabGF 0 t) = 1 := by
  have h (t : ℝ) : slabGF 0 t = |t| * Real.exp (-|t| ^ 2) := by
    rw [slab_gf_zero, sq_abs]
  calc
    _ = ∫ t : ℝ, |t| * Real.exp (-|t| ^ 2) :=
      integral_congr_ae (Eventually.of_forall h)
    _ = 2 * ∫ r in Ioi (0 : ℝ), r * Real.exp (-r ^ 2) :=
      integral_comp_abs (f := fun r : ℝ => r * Real.exp (-r ^ 2))
    _ = 1 := by rw [slab_radial_one]; norm_num

private lemma slab_gauss_real :
    (∫ t : ℝ, Real.exp (-t ^ 2)) = Real.sqrt Real.pi := by
  have h := integral_gaussian 1
  rw [div_one] at h
  have k : (∫ t : ℝ, Real.exp (-t ^ 2)) = ∫ t : ℝ, Real.exp (-1 * t ^ 2) := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    show Real.exp (-t ^ 2) = Real.exp (-1 * t ^ 2)
    rw [neg_one_mul]
  rw [k, h]

private lemma slab_gauss_abs_coord :
    (∫ x : Vel, |x 0| * Real.exp (-‖x‖ ^ 2)) = Real.pi := by
  have mp := PiLp.volume_preserving_toLp (Fin 3)
  have hm : (∫ x : Vel, |x 0| * Real.exp (-‖x‖ ^ 2)) =
      ∫ y : Fin 3 → ℝ,
        |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) := by
    first
    | exact (mp.integral_comp (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableEmbedding
        (fun x : Vel => |x 0| * Real.exp (-‖x‖ ^ 2))).symm
    | have hm' : Measurable (fun x : Vel => |x 0| * Real.exp (-‖x‖ ^ 2)) :=
        slab_coord_meas.abs.mul (by fun_prop)
      have h := integral_map (μ := (volume : Measure (Fin 3 → ℝ)))
        mp.measurable.aemeasurable hm'.aestronglyMeasurable
      rw [mp.map_eq] at h
      exact h
  have e (y : Fin 3 → ℝ) :
      |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) =
        ∏ i, slabGF i (y i) := by
    have n : ‖(WithLp.toLp 2 y : Vel)‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
      have h := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 y : Vel)
      rw [Fin.sum_univ_three] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      exact h
    have x : Real.exp (-(y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) =
        Real.exp (-y 0 ^ 2) * Real.exp (-y 1 ^ 2) * Real.exp (-y 2 ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    show |y 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2) = ∏ i, slabGF i (y i)
    rw [n, x, Fin.prod_univ_three, slab_gf_zero, slab_gf_one, slab_gf_two]
    ring
  have hP : (∫ y : Fin 3 → ℝ, ∏ i, slabGF i (y i)) =
      ∏ i, ∫ t : ℝ, slabGF i t := by
    first
    | exact integral_fintype_prod_volume_eq_prod slabGF
    | exact integral_fintype_prod_volume_eq_prod (Fin 3) slabGF
    | exact integral_fintype_prod_volume_eq_prod _ _
  have i1 : (∫ t : ℝ, slabGF 1 t) = Real.sqrt Real.pi :=
    (integral_congr_ae (Eventually.of_forall slab_gf_one)).trans slab_gauss_real
  have i2 : (∫ t : ℝ, slabGF 2 t) = Real.sqrt Real.pi :=
    (integral_congr_ae (Eventually.of_forall slab_gf_two)).trans slab_gauss_real
  have hE : (∫ y : Fin 3 → ℝ,
      |(WithLp.toLp 2 y : Vel) 0| * Real.exp (-‖(WithLp.toLp 2 y : Vel)‖ ^ 2)) =
      ∫ y : Fin 3 → ℝ, ∏ i, slabGF i (y i) :=
    integral_congr_ae (Eventually.of_forall e)
  rw [hm, hE, hP, Fin.prod_univ_three, slab_gf_zero_integral, i1, i2,
    one_mul, Real.mul_self_sqrt Real.pi_pos.le]

private lemma slab_gauss_inner (z : Vel) :
    (∫ x : Vel, |inner ℝ z x| * Real.exp (-‖x‖ ^ 2)) = ‖z‖ * Real.pi := by
  have hnorm : ‖z‖ = ‖‖z‖ • e1‖ := by
    rw [norm_smul, norm_e1, norm_norm, mul_one]
  obtain ⟨R, hR⟩ : ∃ R : Vel ≃ₗᵢ[ℝ] Vel, R z = ‖z‖ • e1 :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  have hin (y : Vel) : inner ℝ (‖z‖ • e1) y = ‖z‖ * y 0 := by
    have h : inner ℝ e1 y = y 0 := by
      unfold e1
      simp [EuclideanSpace.inner_single_left]
    rw [real_inner_smul_left, h]
  have hm : (∫ x : Vel, ‖z‖ * (|(R x) 0| * Real.exp (-‖R x‖ ^ 2))) =
      ∫ x : Vel, ‖z‖ * (|x 0| * Real.exp (-‖x‖ ^ 2)) :=
    R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun x : Vel => ‖z‖ * (|x 0| * Real.exp (-‖x‖ ^ 2)))
  have pt (x : Vel) : |inner ℝ z x| * Real.exp (-‖x‖ ^ 2) =
      ‖z‖ * (|(R x) 0| * Real.exp (-‖R x‖ ^ 2)) := by
    have h1 : inner ℝ (R z) (R x) = inner ℝ z x := R.inner_map_map z x
    rw [hR, hin] at h1
    rw [R.norm_map, ← h1, abs_mul, abs_of_nonneg (norm_nonneg z)]
    ring
  refine (integral_congr_ae (Eventually.of_forall pt)).trans (hm.trans ?_)
  rw [integral_const_mul, slab_gauss_abs_coord]

private lemma slab_radial_gauss :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (r * Real.exp (-r ^ 2))) = 1 / 2 := by
  have h := integral_rpow_mul_exp_neg_rpow (p := (2 : ℝ)) (q := (3 : ℝ))
    (by norm_num) (by norm_num)
  have e : ((3 : ℝ) + 1) / 2 = 2 := by norm_num
  have g2 : Real.Gamma 2 = 1 := by
    have h2 := Real.Gamma_add_one (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [one_add_one_eq_two, Real.Gamma_one, one_mul] at h2
    exact h2
  rw [e, g2] at h
  have k : (∫ r in Ioi (0 : ℝ), r ^ 2 * (r * Real.exp (-r ^ 2))) =
      ∫ r in Ioi (0 : ℝ), r ^ (3 : ℝ) * Real.exp (-r ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
    show r ^ 2 * (r * Real.exp (-r ^ 2)) = r ^ (3 : ℝ) * Real.exp (-r ^ (2 : ℝ))
    have h3 : r ^ (3 : ℝ) = r ^ 3 := by exact_mod_cast Real.rpow_natCast r 3
    rw [h3, Real.rpow_two]
    ring
  rw [k, h]
  norm_num

private lemma slab_radial_ball :
    (∫ r in Ioi (0 : ℝ), r ^ 2 * (if r < 1 then (1 : ℝ) else 0)) = 1 / 3 := by
  have e (r : ℝ) : r ^ 2 * (if r < 1 then (1 : ℝ) else 0) =
      (Iio (1 : ℝ)).indicator (fun r => r ^ 2) r := by
    by_cases h : r < 1 <;> simp [Set.indicator, h]
  have hd : ∀ r ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ => x ^ 3 / 3) (r ^ 2) r := by
    intro r _
    refine ((hasDerivAt_pow 3 r).div_const 3).congr_deriv ?_
    norm_num
    <;> ring
  have hc : Continuous (fun r : ℝ => r ^ 2) := by fun_prop
  have h4 : (∫ r in (0 : ℝ)..1, r ^ 2) = (1 : ℝ) ^ 3 / 3 - (0 : ℝ) ^ 3 / 3 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1)
  calc
    _ = ∫ r in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator (fun r => r ^ 2) r :=
      integral_congr_ae (Eventually.of_forall e)
    _ = ∫ r in Ioi (0 : ℝ) ∩ Iio 1, r ^ 2 := setIntegral_indicator measurableSet_Iio
    _ = ∫ r in Ioo (0 : ℝ) 1, r ^ 2 := by rw [Ioi_inter_Iio]
    _ = ∫ r in Ioc (0 : ℝ) 1, r ^ 2 := integral_Ioc_eq_integral_Ioo.symm
    _ = ∫ r in (0 : ℝ)..1, r ^ 2 := (intervalIntegral.integral_of_le zero_le_one).symm
    _ = 1 / 3 := by rw [h4]; norm_num

private lemma slab_polar_product (G : Vel → ℝ) (k : ℝ → ℝ) :
    (∫ x : Vel, G (‖x‖⁻¹ • x) * k ‖x‖) =
      (∫ s : Metric.sphere (0 : Vel) 1, G s.1 ∂((volume : Measure Vel).toSphere)) *
        ∫ r in Ioi (0 : ℝ), r ^ 2 * k r := by
  have hd : Module.finrank ℝ Vel = 3 := by simp [Vel]
  have MP : MeasurePreserving (homeomorphUnitSphereProd Vel)
      (Measure.comap Subtype.val (volume : Measure Vel))
      ((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := (volume : Measure Vel).measurePreserving_homeomorphUnitSphereProd
    simpa [hd] using h
  have hs : MeasurableSet ({(0 : Vel)}ᶜ : Set Vel) :=
    (measurableSet_singleton (0 : Vel)).compl
  have h0 : (volume : Measure Vel).restrict ({(0 : Vel)}ᶜ : Set Vel) = volume := by
    exact Measure.restrict_eq_self_of_ae_mem (compl_mem_ae_iff.2 (measure_singleton _))
  have A : (∫ x : ({(0 : Vel)}ᶜ : Set Vel), G (‖x.1‖⁻¹ • x.1) * k ‖x.1‖
        ∂(Measure.comap Subtype.val (volume : Measure Vel))) =
      ∫ x in ({(0 : Vel)}ᶜ : Set Vel), G (‖x‖⁻¹ • x) * k ‖x‖ :=
    integral_subtype_comap hs (fun x : Vel => G (‖x‖⁻¹ • x) * k ‖x‖)
  have B : (∫ x : ({(0 : Vel)}ᶜ : Set Vel), G (‖x.1‖⁻¹ • x.1) * k ‖x.1‖
        ∂(Measure.comap Subtype.val (volume : Measure Vel))) =
      ∫ p : Metric.sphere (0 : Vel) 1 × Ioi (0 : ℝ), G p.1.1 * k p.2.1
        ∂((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2)) := by
    have h := MP.integral_comp (homeomorphUnitSphereProd Vel).measurableEmbedding
      (fun p : Metric.sphere (0 : Vel) 1 × Ioi (0 : ℝ) => G p.1.1 * k p.2.1)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun x => ?_)) h
    first
    | rfl
    | simp only [homeomorphUnitSphereProd_apply_fst_coe,
        homeomorphUnitSphereProd_apply_snd_coe]
  have C : (∫ p : Metric.sphere (0 : Vel) 1 × Ioi (0 : ℝ), G p.1.1 * k p.2.1
        ∂((volume : Measure Vel).toSphere.prod (Measure.volumeIoiPow 2))) =
      (∫ s : Metric.sphere (0 : Vel) 1, G s.1 ∂((volume : Measure Vel).toSphere)) *
        ∫ r : Ioi (0 : ℝ), k r.1 ∂(Measure.volumeIoiPow 2) :=
    integral_prod_mul (fun s : Metric.sphere (0 : Vel) 1 => G s.1)
      (fun r : Ioi (0 : ℝ) => k r.1)
  have hm : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.1 ^ 2)) :=
    measurable_real_toNNReal.comp (measurable_subtype_coe.pow_const 2)
  have X : (∫ r : Ioi (0 : ℝ), k r.1
        ∂((Measure.comap Subtype.val (volume : Measure ℝ)).withDensity
          (fun r : Ioi (0 : ℝ) => ((Real.toNNReal (r.1 ^ 2) : NNReal) : ℝ≥0∞)))) =
      ∫ r : Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ)) :=
    integral_withDensity_eq_integral_smul hm _
  have Y : (∫ r : Ioi (0 : ℝ), k r.1 ∂(Measure.volumeIoiPow 2)) =
      ∫ r : Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ)) := by
    first
    | exact X
    | unfold Measure.volumeIoiPow
      exact X
  have Z : (∫ r : Ioi (0 : ℝ), Real.toNNReal (r.1 ^ 2) • k r.1
        ∂(Measure.comap Subtype.val (volume : Measure ℝ))) =
      ∫ r in Ioi (0 : ℝ), Real.toNNReal (r ^ 2) • k r :=
    integral_subtype_comap measurableSet_Ioi (fun r : ℝ => Real.toNNReal (r ^ 2) • k r)
  have W : (∫ r in Ioi (0 : ℝ), Real.toNNReal (r ^ 2) • k r) =
      ∫ r in Ioi (0 : ℝ), r ^ 2 * k r := by
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    show Real.toNNReal (r ^ 2) • k r = r ^ 2 * k r
    rw [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg r), smul_eq_mul]
  rw [h0] at A
  rw [← A, B, C, Y, Z, W]

private lemma slab_sphere_integral {G : Vel → ℝ} (hG : Measurable G) :
    (∫ σ : Vel, G σ ∂sphereSurfaceMeasure 3) =
      3 * ∫ x : Vel, G (‖x‖⁻¹ • x) * (if ‖x‖ < 1 then (1 : ℝ) else 0) := by
  have hπ : Measurable (fun x : Vel => ‖x‖⁻¹ • x) := measurable_norm.inv.smul measurable_id
  have h3 : (ENNReal.ofReal ((3 : ℕ) : ℝ)).toReal = 3 :=
    (ENNReal.toReal_ofReal (by norm_num)).trans (by norm_num)
  have hms : MeasurableSet (puncturedUnitBall 3) := by
    rw [puncturedUnitBall_def]
    exact Metric.isOpen_ball.measurableSet.inter (measurableSet_singleton (0 : Vel)).compl
  have key : (∫ x in puncturedUnitBall 3, G (‖x‖⁻¹ • x)) =
      ∫ x : Vel, G (‖x‖⁻¹ • x) * (if ‖x‖ < 1 then (1 : ℝ) else 0) := by
    rw [← integral_indicator hms]
    apply integral_congr_ae
    have hne : ∀ᵐ x : Vel, x ∈ ({(0 : Vel)}ᶜ : Set Vel) :=
      compl_mem_ae_iff.2 (measure_singleton (0 : Vel))
    filter_upwards [hne] with x hx
    have hx0 : x ≠ 0 := hx
    by_cases h : ‖x‖ < 1
    · have hmem : x ∈ puncturedUnitBall 3 := mem_puncturedUnitBall.2 ⟨h, hx0⟩
      rw [Set.indicator_of_mem hmem, if_pos h, mul_one]
    · have hmem : x ∉ puncturedUnitBall 3 := fun hm => h (mem_puncturedUnitBall.1 hm).1
      rw [Set.indicator_of_notMem hmem, if_neg h, mul_zero]
  rw [sphereSurfaceMeasure_def, integral_smul_measure,
    integral_map hπ.aemeasurable hG.aestronglyMeasurable, h3, smul_eq_mul, key]

private lemma slab_sphere_value (z : Vel) :
    (∫ σ : Vel, |inner ℝ z σ| ∂sphereSurfaceMeasure 3) = 2 * Real.pi * ‖z‖ := by
  let G := fun x : Vel => |inner ℝ z x|
  have hm : Measurable G := by unfold G; fun_prop
  have hg := slab_polar_product G (fun r => r * Real.exp (-r ^ 2))
  have he (x : Vel) :
      G (‖x‖⁻¹ • x) * (‖x‖ * Real.exp (-‖x‖ ^ 2)) =
        |inner ℝ z x| * Real.exp (-‖x‖ ^ 2) := by
    by_cases hx : x = 0
    · simp [hx, G]
    · have hn := norm_pos_iff.mpr hx
      unfold G
      rw [real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hn)]
      field_simp
  simp_rw [he] at hg
  rw [slab_radial_gauss, slab_gauss_inner] at hg
  have hb := slab_polar_product G (fun r => if r < 1 then (1 : ℝ) else 0)
  rw [slab_radial_ball] at hb
  change (∫ σ : Vel, G σ ∂sphereSurfaceMeasure 3) = _
  rw [slab_sphere_integral hm, hb]
  linarith only [hg]

private noncomputable def slabAvg (v : Vel) (P : Vel → Vel → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : Vel,
    ∫ σ : Vel, |inner ℝ (v - u) σ| * P u σ ∂sphereSurfaceMeasure 3

private def SlabAvgInt (v : Vel) (P : Vel → Vel → ℝ) : Prop :=
  (∀ u, Integrable (fun σ : Vel => |inner ℝ (v - u) σ| * P u σ)
    (sphereSurfaceMeasure 3)) ∧
  Integrable (fun u : Vel =>
    ∫ σ : Vel, |inner ℝ (v - u) σ| * P u σ ∂sphereSurfaceMeasure 3)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma slab_avg_info {q C : ℝ} (hq : 0 < q) (v : Vel)
    (P : Vel → Vel → ℝ)
    (hb : ∀ u σ : Vel, ‖σ‖ = 1 →
      |P u σ| ≤ C * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹) :
    (Measurable (fun p : Vel × Vel => P p.1 p.2) → SlabAvgInt v P) ∧
      weightQ0 q v * |slabAvg v P| ≤
        C * collFreq (fun u => (weightQ0 q u)⁻¹) v := by
  let r := C * (weightQ0 q v)⁻¹
  let J := fun u σ : Vel => |inner ℝ (v - u) σ| * P u σ
  let H := fun u σ : Vel =>
    |inner ℝ (v - u) σ| * (r * (weightQ0 q u)⁻¹)
  have hi (u : Vel) : Integrable (H u) (sphereSurfaceMeasure 3) := by
    have h : Integrable (fun σ : Vel => |inner ℝ (v - u) σ|)
        (sphereSurfaceMeasure 3) := by
      refine (integrable_const (μ := sphereSurfaceMeasure 3) ‖v - u‖).mono'
        (by fun_prop) ?_
      filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
      rw [Real.norm_eq_abs, abs_abs]
      simpa only [hσ, mul_one] using abs_real_inner_le_norm (v - u) σ
    exact h.mul_const _
  have hd (u : Vel) : ∀ᵐ σ ∂sphereSurfaceMeasure 3, ‖J u σ‖ ≤ H u σ := by
    filter_upwards [ae_norm_eq_one_sphereSurfaceMeasure (d := 3)] with σ hσ
    dsimp only [J, H]
    rw [Real.norm_eq_abs, abs_mul, abs_abs]
    exact mul_le_mul_of_nonneg_left (hb u σ hσ) (abs_nonneg _)
  have he (u : Vel) : (∫ σ, H u σ ∂sphereSurfaceMeasure 3) =
      (2 * Real.pi * r) * (‖v - u‖ * (weightQ0 q u)⁻¹) := by
    dsimp only [H]
    rw [integral_mul_const, slab_sphere_value]
    ring
  have hd' (u : Vel) :
      ‖∫ σ, J u σ ∂sphereSurfaceMeasure 3‖ ≤
        (2 * Real.pi * r) * (‖v - u‖ * (weightQ0 q u)⁻¹) := by
    rw [← he]
    exact norm_integral_le_of_norm_le (hi u) (hd u)
  have houter := (slab_freq_int hq v).const_mul (2 * Real.pi * r)
  constructor
  · intro hm
    have hinner : Measurable (fun p : Vel × Vel => |inner ℝ (v - p.1) p.2|) := by
      fun_prop
    have hJm : Measurable (fun p : Vel × Vel => J p.1 p.2) :=
      hinner.mul hm
    constructor
    · intro u
      have hmk : Measurable (fun σ : Vel => (u, σ)) :=
        measurable_const.prodMk measurable_id
      have hJu : Measurable (J u) := hJm.comp hmk
      exact (hi u).mono' hJu.aestronglyMeasurable (hd u)
    · have hm' : Measurable (fun u => ∫ σ, J u σ ∂sphereSurfaceMeasure 3) :=
        slab_integral_meas (f := J) (m := sphereSurfaceMeasure 3) hJm
      exact houter.mono' hm'.aestronglyMeasurable (Eventually.of_forall hd')
  · have h := norm_integral_le_of_norm_le houter (Eventually.of_forall hd')
    rw [Real.norm_eq_abs, integral_const_mul] at h
    change weightQ0 q v *
      |(1 / 2 : ℝ) * ∫ u : Vel, ∫ σ, J u σ ∂sphereSurfaceMeasure 3| ≤ _
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hw : 0 < weightQ0 q v := Real.exp_pos _
    apply le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 1 / 2)) hw.le)
    unfold collFreq
    dsimp only [r]
    apply le_of_eq
    field_simp
    <;> ring

private lemma slab_avg_sub {v : Vel} {P Q : Vel → Vel → ℝ}
    (hP : SlabAvgInt v P) (hQ : SlabAvgInt v Q) :
    SlabAvgInt v (fun u σ => P u σ - Q u σ) ∧
      slabAvg v (fun u σ => P u σ - Q u σ) = slabAvg v P - slabAvg v Q := by
  have he (u : Vel) :
      (∫ σ : Vel, |inner ℝ (v - u) σ| * (P u σ - Q u σ) ∂sphereSurfaceMeasure 3) =
      (∫ σ : Vel, |inner ℝ (v - u) σ| * P u σ ∂sphereSurfaceMeasure 3) -
      (∫ σ : Vel, |inner ℝ (v - u) σ| * Q u σ ∂sphereSurfaceMeasure 3) := by
    simp_rw [mul_sub]
    exact integral_sub (hP.1 u) (hQ.1 u)
  constructor
  · constructor
    · intro u
      simp_rw [mul_sub]
      exact (hP.1 u).sub (hQ.1 u)
    · simp_rw [he]
      exact hP.2.sub hQ.2
  · unfold slabAvg
    simp_rw [he]
    rw [integral_sub hP.2 hQ.2, mul_sub]

private lemma slab_prod_pt {q A B : ℝ} {f g : Vel → ℝ}
    (hA : 0 ≤ A) (hf : SlabPt q A f) (hg : SlabPt q B g)
    (v u a b : Vel)
    (he : weightQ0 q a * weightQ0 q b = weightQ0 q v * weightQ0 q u) :
    |f a * g b| ≤ A * B * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ := by
  have ha : 0 < weightQ0 q a := Real.exp_pos _
  have hb : 0 < weightQ0 q b := Real.exp_pos _
  have hv : 0 < weightQ0 q v := Real.exp_pos _
  have hu : 0 < weightQ0 q u := Real.exp_pos _
  have h := mul_le_mul (hf a) (hg b) (mul_nonneg hb.le (abs_nonneg _)) hA
  have h' : |f a * g b| * (weightQ0 q v * weightQ0 q u) ≤ A * B := by
    rw [abs_mul, ← he]
    linarith only [h]
  have h'' : A * B * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ =
      A * B / (weightQ0 q v * weightQ0 q u) := by
    rw [div_eq_mul_inv, mul_inv]
    ring
  rw [h'', le_div_iff₀ (mul_pos hv hu)]
  exact h'

private lemma slab_energy_weight (q : ℝ) (v u σ : Vel) (hσ : ‖σ‖ = 1) :
    weightQ0 q (elasticPostVel v u σ) * weightQ0 q (elasticPostVelStar v u σ) =
      weightQ0 q v * weightQ0 q u := by
  unfold weightQ0
  rw [← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add,
    norm_sq_elasticPostVel_add_norm_sq v u hσ]

private noncomputable def slabQuad (f : Vel → ℝ) (v u σ : Vel) : ℝ :=
  f (elasticPostVel v u σ) * f (elasticPostVelStar v u σ) - f v * f u

private noncomputable def slabLin (μ h : Vel → ℝ) (v u σ : Vel) : ℝ :=
  μ (elasticPostVel v u σ) * h (elasticPostVelStar v u σ) +
    h (elasticPostVel v u σ) * μ (elasticPostVelStar v u σ)

private lemma slab_quad_value (f : Vel → ℝ) (v : Vel) :
    slabAvg v (slabQuad f v) = boltzmannQ f f v := by
  have he (a b c : ℝ) : c * (a + a - b - b) = 2 * (c * (a - b)) := by ring
  unfold slabAvg slabQuad boltzmannQ
  simp_rw [he, integral_const_mul]
  ring

private lemma slab_lin_value (μ h : Vel → ℝ) (v : Vel) :
    slabAvg v (slabLin μ h v) = 2 * boltzmannQPlus μ h v := by
  unfold slabAvg slabLin boltzmannQPlus
  ring

private lemma slab_loss_value (f g : Vel → ℝ) (v : Vel) :
    slabAvg v (fun u _ => f v * g u) = f v * collFreq g v := by
  have he (a b : ℝ) :
      2 * Real.pi * a * (f v * b) = (2 * Real.pi * f v) * (a * b) := by ring
  unfold slabAvg collFreq
  simp_rw [integral_mul_const, slab_sphere_value, he]
  rw [integral_const_mul]
  ring

private lemma slab_quad_int {q A : ℝ} (hq : 0 < q) (hA : 0 ≤ A)
    {f : Vel → ℝ} (hf : Measurable f) (hb : SlabPt q A f) (v : Vel) :
    SlabAvgInt v (slabQuad f v) := by
  have hd (u σ : Vel) (hσ : ‖σ‖ = 1) :
      |slabQuad f v u σ| ≤
        (2 * (A * A)) * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ := by
    unfold slabQuad
    apply (abs_sub _ _).trans
    have h₁ := slab_prod_pt hA hb hb v u _ _ (slab_energy_weight q v u σ hσ)
    have h₂ := slab_prod_pt hA hb hb v u v u rfl
    linarith only [h₁, h₂]
  apply (slab_avg_info hq v (slabQuad f v) hd).1
  dsimp only [slabQuad, elasticPostVel, elasticPostVelStar]
  fun_prop

private lemma slab_lin_int {q A D : ℝ} (hq : 0 < q) (hA : 0 ≤ A) (hD : 0 ≤ D)
    {μ h : Vel → ℝ} (hm : Measurable μ) (hh : Measurable h)
    (hμ : SlabPt q A μ) (hb : SlabPt q D h) (v : Vel) :
    SlabAvgInt v (slabLin μ h v) := by
  have hd (u σ : Vel) (hσ : ‖σ‖ = 1) :
      |slabLin μ h v u σ| ≤
        (2 * (A * D)) * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ := by
    unfold slabLin
    apply (abs_add_le _ _).trans
    have h₁ := slab_prod_pt hA hμ hb v u _ _ (slab_energy_weight q v u σ hσ)
    have h₂ := slab_prod_pt hD hb hμ v u _ _ (slab_energy_weight q v u σ hσ)
    linarith only [h₁, h₂]
  apply (slab_avg_info hq v (slabLin μ h v) hd).1
  dsimp only [slabLin, elasticPostVel, elasticPostVelStar]
  fun_prop

private lemma slab_loss_int {q A B : ℝ} (hq : 0 < q) (hA : 0 ≤ A)
    {f g : Vel → ℝ} (hg : Measurable g)
    (hf' : SlabPt q A f) (hg' : SlabPt q B g) (v : Vel) :
    SlabAvgInt v (fun u _ => f v * g u) := by
  apply (slab_avg_info (C := A * B) hq v (fun u _ => f v * g u)
    (fun u _ _ => slab_prod_pt hA hf' hg' v u v u rfl)).1
  fun_prop

private lemma slab_pt_add_mu {q A ρ : ℝ} {μ f : Vel → ℝ}
    (hμ : SlabPt q A μ) (hf : SlabPt q ρ (fun v => f v - μ v)) :
    SlabPt q (A + ρ) f := by
  intro v
  have hw : 0 < weightQ0 q v := Real.exp_pos _
  have ht : |f v| ≤ |μ v| + |f v - μ v| := by
    simpa only [add_sub_cancel] using abs_add_le (μ v) (f v - μ v)
  apply (mul_le_mul_of_nonneg_left ht hw.le).trans
  rw [mul_add]
  exact add_le_add (hμ v) (hf v)

set_option maxHeartbeats 1200000 in
private lemma slab_velocity_remainder {q A ρ D : ℝ}
    (hq : 0 < q) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    {μ f g : Vel → ℝ} (hm : Measurable μ) (hf : Measurable f) (hg : Measurable g)
    (hμ : SlabPt q A μ)
    (hfb : SlabPt q ρ (fun v => f v - μ v))
    (hgb : SlabPt q ρ (fun v => g v - μ v))
    (hdb : SlabPt q D (fun v => f v - g v)) (v : Vel) :
    weightQ0 q v *
      |boltzmannQ f f v - boltzmannQ g g v + collFreq μ v * (f v - g v) -
        linearK μ (fun z => f z - g z) v| ≤
      4 * ρ * D * collFreq (fun u => (weightQ0 q u)⁻¹) v := by
  let h := fun z => f z - g z
  have hh : Measurable h := hf.sub hg
  let L₁ := fun u (_ : Vel) => μ v * h u
  let L₂ := fun u (_ : Vel) => h v * μ u
  let Z := fun u σ =>
    (slabQuad f v u σ - slabQuad g v u σ) -
      ((slabLin μ h v u σ - L₁ u σ) - L₂ u σ)
  have hi₁ := slab_quad_int hq (add_nonneg hA hρ) hf (slab_pt_add_mu hμ hfb) v
  have hi₂ := slab_quad_int hq (add_nonneg hA hρ) hg (slab_pt_add_mu hμ hgb) v
  have hi₃ := slab_lin_int hq hA hD hm hh hμ hdb v
  have hi₄ : SlabAvgInt v L₁ := slab_loss_int hq hA hh hμ hdb v
  have hi₅ : SlabAvgInt v L₂ := slab_loss_int hq hD hm hdb hμ v
  have hfg := slab_avg_sub hi₁ hi₂
  have hl₁ := slab_avg_sub hi₃ hi₄
  have hl₂ := slab_avg_sub hl₁.1 hi₅
  have hz := slab_avg_sub hfg.1 hl₂.1
  have hid : slabAvg v Z =
      boltzmannQ f f v - boltzmannQ g g v + collFreq μ v * (f v - g v) -
        linearK μ h v := by
    dsimp only [Z]
    rw [hz.2, hfg.2, hl₂.2, hl₁.2, slab_quad_value, slab_quad_value, slab_lin_value]
    have he₁ : slabAvg v L₁ = μ v * collFreq h v := slab_loss_value μ h v
    have he₂ : slabAvg v L₂ = h v * collFreq μ v := slab_loss_value h μ v
    rw [he₁, he₂]
    unfold linearK
    change _ = boltzmannQ f f v - boltzmannQ g g v + collFreq μ v * h v -
      (2 * boltzmannQPlus μ h v - collFreq h v * μ v)
    ring
  have hpair (u a b : Vel)
      (he : weightQ0 q a * weightQ0 q b = weightQ0 q v * weightQ0 q u) :
      |(f a - μ a) * h b + h a * (g b - μ b)| ≤
        2 * ρ * D * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ := by
    apply (abs_add_le _ _).trans
    have h₁ := slab_prod_pt hρ hfb hdb v u a b he
    have h₂ := slab_prod_pt hD hdb hgb v u a b he
    dsimp only [h]
    linarith only [h₁, h₂]
  have hbound (u σ : Vel) (hσ : ‖σ‖ = 1) :
      |Z u σ| ≤ 4 * ρ * D * (weightQ0 q v)⁻¹ * (weightQ0 q u)⁻¹ := by
    let a := elasticPostVel v u σ
    let b := elasticPostVelStar v u σ
    have he : Z u σ =
        ((f a - μ a) * h b + h a * (g b - μ b)) -
          ((f v - μ v) * h u + h v * (g u - μ u)) := by
      dsimp only [Z, L₁, L₂, slabQuad, slabLin, a, b, h]
      ring
    rw [he]
    apply (abs_sub _ _).trans
    have h₁ := hpair u a b (slab_energy_weight q v u σ hσ)
    have h₂ := hpair u v u rfl
    linarith only [h₁, h₂]
  have hres := (slab_avg_info hq v Z hbound).2
  rw [hid] at hres
  exact hres

private lemma slab_center_point_lip {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    ∃ ρ > 0, ∃ C > 0,
      SlabPointLip (localMaxwellian U) (weightQ0 q)
        (collFreq (localMaxwellian U)) ρ C := by
  let μ := localMaxwellian U
  have hm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have ht := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨A, hA, hμ⟩ := slab_pt_mu hU h0 hq2
  obtain ⟨K, hK, hfreq⟩ := slab_freq_compare hq hA.le hm
    (localMaxwellian_pos hU) hμ
  obtain ⟨C, hC, _, _, _, hlin, _, _⟩ :=
    lem_carleman_K hU h0 hq1 hq2 (show (0 : ℝ) < 1 by norm_num)
  let ρ := 1 / (16 * K)
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hρK : 4 * ρ * K = 1 / 4 := by
    unfold ρ
    field_simp
    <;> ring
  refine ⟨ρ, hρ, C + 1, by positivity, ?_⟩
  intro f g D hD hf hg hfb hgb hdb v
  let h := fun z => f z - g z
  have hh : Measurable h := hf.sub hg
  have hw : 0 < weightQ0 q v := Real.exp_pos _
  have hv : 1 ≤ velBracket v := by
    unfold velBracket
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + ‖v‖ ^ 2 by nlinarith [sq_nonneg ‖v‖])
  have hvi : (velBracket v)⁻¹ ≤ 1 := by
    rw [← one_div, div_le_iff₀ (show 0 < velBracket v by linarith)]
    simpa using hv
  have hKlin : weightQ0 q v * |linearK μ h v| ≤ C * D := by
    have hlin' : weightQ0 q v * |linearK μ h v| ≤ C * (velBracket v)⁻¹ * D :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg _)) hw.le).trans
        (hlin h D hD hh hdb v)
    apply hlin'.trans
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC.le hvi) hD
  have hrem := slab_velocity_remainder (μ := μ) (f := f) (g := g)
    hq hA.le hρ.le hD hm hf hg hμ hfb hgb hdb v
  let X := boltzmannQ f f v - boltzmannQ g g v + collFreq μ v * (f v - g v)
  have hsum : weightQ0 q v * |X| ≤
      weightQ0 q v * |X - linearK μ h v| + weightQ0 q v * |linearK μ h v| := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hw.le
    simpa only [sub_add_cancel] using abs_add_le (X - linearK μ h v) (linearK μ h v)
  have hbound : 4 * ρ * D * collFreq (fun u => (weightQ0 q u)⁻¹) v ≤
      (1 / 4 + collFreq μ v / 4) * D := by
    apply (mul_le_mul_of_nonneg_left (hfreq v)
      (show 0 ≤ 4 * ρ * D by positivity)).trans
    calc
      _ = (4 * ρ * K + 4 * ρ * K * collFreq μ v) * D := by ring
      _ ≤ (1 / 4 + collFreq μ v / 4) * D := by
        rw [hρK]
        exact le_of_eq (by ring)
  apply hsum.trans
  apply (add_le_add (hrem.trans hbound) hKlin).trans
  change _ ≤ (C + 1 + collFreq μ v / 4) * D
  linarith only [hD]

lemma slab_velocity_lipschitz {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    ∃ ρ > 0, ∃ C > 0,
      SlabVelocityLip (localMaxwellian Ubar) (weightQ q Ubar.bulkVel)
        (collFreq (localMaxwellian Ubar)) ρ C := by
  obtain ⟨V, hV, h0, ht, hμ⟩ := slab_rest_state hU
  have hq₁ : 1 / (4 * V.temp) < q := by rwa [ht]
  have hq₂ : q < 1 / (2 * V.temp) := by rwa [ht]
  obtain ⟨ρ, hρ, C, hC, hlip⟩ := slab_center_point_lip hV h0 hq₁ hq₂
  refine ⟨ρ, hρ, C, hC, ?_⟩
  apply slab_point_to_ae hρ
  · unfold localMaxwellian
    fun_prop
  · unfold weightQ
    fun_prop
  · exact slab_boost_point_lip hμ hlip

private lemma slab_Q_at_zero {f : Vel → ℝ} (hf : ∀ v, 0 ≤ f v)
    {v : Vel} (hv : f v = 0) : 0 ≤ boltzmannQ f f v := by
  unfold boltzmannQ
  refine mul_nonneg (by norm_num) (integral_nonneg fun u => integral_nonneg fun σ => ?_)
  rw [hv, zero_mul, sub_zero, sub_zero]
  exact mul_nonneg (abs_nonneg _) (add_nonneg
    (mul_nonneg (hf _) (hf _)) (mul_nonneg (hf _) (hf _)))

private lemma slab_lip_control {μ w ν : Vel → ℝ} {ρ C : ℝ}
    (hρ : 0 < ρ) (hμ : ∀ v, 0 < μ v) (hμm : Measurable μ)
    (hw : ∀ v, 0 < w v) (hwm : Measurable w)
    (hν : ∀ v, 0 ≤ ν v) (hνm : Measurable ν)
    (heq : ∀ v, boltzmannQ μ μ v = 0)
    (hlip : SlabVelocityLip μ w ν ρ C) :
    ∃ k : Vel → ℝ, Measurable k ∧
      ∀ f : Vel → ℝ, Measurable f → (∀ᵐ v : Vel, w v * |f v - μ v| ≤ ρ) →
        (∀ᵐ v : Vel, |boltzmannQ f f v| ≤ k v) ∧
        ∀ D : ℝ, 0 ≤ D → (∀ᵐ v : Vel, w v * (-f v) ≤ D) →
          ∀ᵐ v : Vel, D / 2 < w v * (-f v) → w v * (-boltzmannQ f f v) ≤ C * D := by
  let k := fun v => ((C + ν v / 4) * ρ + ν v * ρ) / w v
  have hkm : Measurable k := by
    unfold k
    fun_prop
  refine ⟨k, hkm, ?_⟩
  intro f hf hb
  have hwabs (v : Vel) (x : ℝ) : w v * |x| = |w v * x| := by
    rw [abs_mul, abs_of_pos (hw v)]
  constructor
  · have hμb : ∀ᵐ v : Vel, w v * |μ v - μ v| ≤ ρ :=
      Eventually.of_forall fun v => by simpa using hρ.le
    have hh := hlip f μ ρ hρ.le hf hμm hb hμb hb
    filter_upwards [hh, hb] with v hv hfv
    rw [heq, sub_zero, hwabs, abs_le] at hv
    rw [hwabs, abs_le] at hfv
    change |boltzmannQ f f v| ≤ ((C + ν v / 4) * ρ + ν v * ρ) / w v
    rw [le_div_iff₀ (hw v), mul_comm, hwabs, abs_le]
    have h₁ := mul_le_mul_of_nonneg_left hfv.1 (hν v)
    have h₂ := mul_le_mul_of_nonneg_left hfv.2 (hν v)
    constructor <;> linarith only [hv.1, hv.2, h₁, h₂]
  · intro D hD hn
    let g := fun v => max (f v) 0
    have hgm : Measurable g := by
      unfold g
      fun_prop
    have hgp (v : Vel) : 0 ≤ g v := le_max_right _ _
    have hgb : ∀ᵐ v : Vel, w v * |g v - μ v| ≤ ρ := by
      filter_upwards [hb] with v hv
      apply le_trans _ hv
      apply mul_le_mul_of_nonneg_left _ (hw v).le
      dsimp only [g]
      rcases le_total 0 (f v) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, zero_sub, abs_neg, abs_of_pos (hμ v)]
        linarith [neg_le_abs (f v - μ v)]
    have hd : ∀ᵐ v : Vel, w v * |f v - g v| ≤ D := by
      filter_upwards [hn] with v hv
      dsimp only [g]
      rcases le_total 0 (f v) with h | h
      · simpa only [max_eq_left h, sub_self, abs_zero, mul_zero] using hD
      · rw [max_eq_right h, sub_zero, abs_of_nonpos h]
        exact hv
    have hh := hlip f g D hD hf hgm hb hgb hd
    filter_upwards [hh] with v hv
    intro hcross
    have hneg : f v < 0 := by
      by_contra! h
      have hz := mul_nonpos_of_nonneg_of_nonpos (hw v).le (neg_nonpos.mpr h)
      linarith
    have hz : g v = 0 := max_eq_right hneg.le
    have hgain := mul_nonneg (hw v).le (slab_Q_at_zero hgp hz)
    rw [hz, sub_zero, hwabs, abs_le] at hv
    have hfreq := mul_le_mul_of_nonneg_left hcross.le (hν v)
    have hprod := mul_nonneg (hν v) hD
    linarith only [hv.1, hgain, hfreq, hprod]

private lemma slab_eval_meas {α : Type*} [MeasurableSpace α]
    (F : SlabField)
    (hf : Measurable (fun z : ℝ × ℝ × Vel => F z.1 z.2.1 z.2.2))
    (t x : α → ℝ) (v : α → Vel)
    (h : Measurable (fun p => (t p, x p, v p))) :
    Measurable (fun p => F (t p) (x p) (v p)) :=
  hf.comp h

private lemma slab_pull_meas {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : β → ℝ} {g : α → β} (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun p => f (g p)) :=
  hf.comp hg

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_control_slice {μ w k : Vel → ℝ} {ρ C : ℝ}
    {F : SlabField}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hwm : Measurable w) (hkm : Measurable k)
    (hcontrol : ∀ f : Vel → ℝ, Measurable f →
      (∀ᵐ v : Vel, w v * |f v - μ v| ≤ ρ) →
      (∀ᵐ v : Vel, |boltzmannQ f f v| ≤ k v) ∧
      ∀ D : ℝ, 0 ≤ D → (∀ᵐ v : Vel, w v * (-f v) ≤ D) →
        ∀ᵐ v : Vel, D / 2 < w v * (-f v) →
          w v * (-boltzmannQ f f v) ≤ C * D)
    (s : ℝ)
    (hb : ∀ᵐ p : ℝ × Vel, w p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ) :
    (∀ᵐ p : ℝ × Vel, |boltzmannQ (F s p.1) (F s p.1) p.2| ≤ k p.2) ∧
    ∀ D : ℝ, 0 ≤ D →
      (∀ᵐ p : ℝ × Vel, w p.2 * (-F s p.1 p.2) ≤ D) →
      ∀ᵐ p : ℝ × Vel, D / 2 < w p.2 * (-F s p.1 p.2) →
        w p.2 * (-boltzmannQ (F s p.1) (F s p.1) p.2) ≤ C * D := by
  have hmk : Measurable (fun p : ℝ × Vel => (s, p)) :=
    measurable_const.prodMk measurable_id
  have hf : Measurable (fun p : ℝ × Vel => F s p.1 p.2) := hm.comp hmk
  have hq : Measurable (fun p : ℝ × Vel =>
      boltzmannQ (F s p.1) (F s p.1) p.2) :=
    slab_eval_meas (fun r x v => boltzmannQ (F r x) (F r x) v)
      (slab_Q_meas (F := F) hm) (fun _ => s) Prod.fst Prod.snd hmk
  have hb' : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Vel)),
      w p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ := hb
  have hbase : ∀ᵐ x : ℝ,
      (∀ᵐ v : Vel, |boltzmannQ (F s x) (F s x) v| ≤ k v) ∧
      ∀ D : ℝ, 0 ≤ D → (∀ᵐ v : Vel, w v * (-F s x v) ≤ D) →
        ∀ᵐ v : Vel, D / 2 < w v * (-F s x v) →
          w v * (-boltzmannQ (F s x) (F s x) v) ≤ C * D := by
    filter_upwards [Measure.ae_ae_of_ae_prod hb'] with x hx
    have hmx : Measurable (fun v : Vel => (x, v)) :=
      measurable_const.prodMk measurable_id
    exact hcontrol (F s x) (hf.comp hmx) hx
  constructor
  · apply slab_ae_product (m := (volume : Measure ℝ)) (n := (volume : Measure Vel))
    · exact measurableSet_le hq.abs (hkm.comp measurable_snd)
    · filter_upwards [hbase] with x hx
      exact hx.1
  · intro D hD hn
    have hn' : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Vel)),
        w p.2 * (-F s p.1 p.2) ≤ D := hn
    apply slab_ae_product (m := (volume : Measure ℝ)) (n := (volume : Measure Vel))
    · exact slab_meas_imp
        (measurableSet_lt measurable_const ((hwm.comp measurable_snd).mul hf.neg))
        (measurableSet_le ((hwm.comp measurable_snd).mul hq.neg) measurable_const)
    · filter_upwards [hbase, Measure.ae_ae_of_ae_prod hn'] with x hx hx'
      exact hx.2 D hD hx'

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_negative_characteristic {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    ∃ ρ > 0, ∃ C > 0, ∀ {T ε : ℝ}, 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F : SlabField},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 T F →
        (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 *
            |F t p.1 p.2 - localMaxwellian Ubar p.2| ≤ ρ) →
        ∀ {a b D : ℝ}, 0 ≤ a → a ≤ b → b ≤ T → 0 ≤ D →
          (∀ᵐ p : ℝ × Vel, 0 ≤ F a p.1 p.2) →
          (∀ s ∈ Icc a b, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * (-F s p.1 p.2) ≤ D) →
          ∀ᵐ p : ℝ × Vel, ∃ y : ℝ → ℝ,
            Continuous y ∧ y a ≤ 0 ∧
            y b = weightQ q Ubar.bulkVel p.2 * (-F b p.1 p.2) ∧
            ∀ c ∈ Icc a b, (∀ s ∈ Ioc c b, D / 2 < y s) →
              y b - y c ≤ (C / ε) * D * (b - c) := by
  let μ := localMaxwellian Ubar
  let w := weightQ q Ubar.bulkVel
  let ν := collFreq μ
  have hμm : Measurable μ := by
    unfold μ localMaxwellian
    fun_prop
  have hwm : Measurable w := by
    unfold w weightQ
    fun_prop
  have hνm : Measurable ν := by
    unfold ν collFreq
    apply Measurable.const_mul
    apply slab_integral_meas
    fun_prop
  have hν (v : Vel) : 0 ≤ ν v :=
    mul_nonneg Real.pi_pos.le
      (integral_nonneg fun u => mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU u).le)
  have hw (v : Vel) : 0 < w v := slab_weight_pos _ _ _
  obtain ⟨ρ, hρ, C, hC, hlip⟩ := slab_velocity_lipschitz hU hq1 hq2
  obtain ⟨k, hkm, hcontrol⟩ := slab_lip_control hρ (localMaxwellian_pos hU)
    hμm hw hwm hν hνm (boltzmannQ_localMaxwellian_self Ubar) hlip
  refine ⟨ρ, hρ, C, hC, ?_⟩
  intro T ε _hT hε _hε1 F hm hsol hbound a b D ha hab hbT hD hstart hprev
  have hb := ha.trans hab
  let f := fun z : ℝ × ℝ × Vel => F z.1 z.2.1 z.2.2
  let Q := fun z : ℝ × ℝ × Vel =>
    boltzmannQ (F z.1 z.2.1) (F z.1 z.2.1) z.2.2
  have hfm : Measurable f := hm
  have hqm : Measurable Q := slab_Q_meas hm
  let R := fun (s : ℝ) (p : ℝ × Vel) => (p.1 - (b - s) * p.2 0, p.2)
  let H := fun (p : ℝ × Vel) (s : ℝ) => Q (s, R s p)
  let A := fun p : ℝ × Vel => F 0 (p.1 - b * p.2 0) p.2
  let Y := fun z : ℝ × ℝ × Vel => slabPath (w z.2.2) ε (A z.2) (H z.2) z.1
  have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hRm : Measurable (fun z : ℝ × ℝ × Vel => (z.1, R z.1 z.2)) :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd)
  have hHm : Measurable (fun z : ℝ × ℝ × Vel => H z.2 z.1) :=
    slab_pull_meas (f := Q) (g := fun z : ℝ × ℝ × Vel => (z.1, R z.1 z.2))
      hqm hRm
  have hAm : Measurable A :=
    hfm.comp (measurable_const.prodMk (slab_shear b).measurable)
  have hYm : Measurable Y := by
    have hint := slab_primitive_meas (H := H) hHm
    exact (hwm.comp measurable_snd.snd).mul
      ((hAm.comp measurable_snd).add (hint.const_mul ε⁻¹)).neg
  have heq (s : ℝ) (hs : s ∈ Icc 0 b) :
      ∀ᵐ p : ℝ × Vel, Y (s, p) = w p.2 * (-f (s, R s p)) := by
    have ht : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans hbT⟩
    filter_upwards [(slab_shear (b - s)).quasiMeasurePreserving.ae (hsol s ht)]
      with p hp
    have he (r : ℝ) :
        p.1 - (b - s) * p.2 0 - (s - r) * p.2 0 = p.1 - (b - r) * p.2 0 := by
      ring
    have he₀ : p.1 - (b - s) * p.2 0 - s * p.2 0 = p.1 - b * p.2 0 := by
      ring
    simp only [sub_zero, he₀, he, intervalIntegral.integral_of_le hs.1] at hp
    change slabPath (w p.2) ε (A p) (H p) s =
      w p.2 * (-F s (p.1 - (b - s) * p.2 0) p.2)
    rw [hp]
    <;> rfl
  have hbase (s : ℝ) (hs : s ∈ Icc 0 b) :
      (∀ᵐ p : ℝ × Vel, |Q (s, p)| ≤ k p.2) ∧
        ∀ D' : ℝ, 0 ≤ D' →
          (∀ᵐ p : ℝ × Vel, w p.2 * (-F s p.1 p.2) ≤ D') →
          ∀ᵐ p : ℝ × Vel, D' / 2 < w p.2 * (-F s p.1 p.2) →
            w p.2 * (-Q (s, p)) ≤ C * D' :=
    slab_control_slice (μ := μ) (w := w) (k := k) (ρ := ρ)
      (C := C) (F := F) hm hwm hkm hcontrol s
      (hbound s ⟨hs.1, hs.2.trans hbT⟩)
  have hmajor : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 b),
      |H p s| ≤ k p.2 := by
    apply slab_time_ae (P := fun z => |H z.2 z.1| ≤ k z.2.2)
    · exact measurableSet_le hHm.abs (hkm.comp measurable_snd.snd)
    · intro s hs
      exact (slab_shear (b - s)).quasiMeasurePreserving.ae (hbase s hs).1
  have hforce : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc a b),
      D / 2 < Y (s, p) → w p.2 * (-H p s) ≤ C * D := by
    apply slab_time_ae (P := fun z =>
      D / 2 < Y z → w z.2.2 * (-H z.2 z.1) ≤ C * D)
    · exact slab_meas_imp (measurableSet_lt measurable_const hYm)
        (measurableSet_le ((hwm.comp measurable_snd.snd).mul hHm.neg) measurable_const)
    · intro s hs
      have hs' : s ∈ Icc 0 b := ⟨ha.trans hs.1, hs.2⟩
      have hlocal : ∀ᵐ p : ℝ × Vel, D / 2 < w p.2 * (-f (s, p)) →
          w p.2 * (-Q (s, p)) ≤ C * D :=
        (hbase s hs').2 D hD (hprev s hs)
      filter_upwards [heq s hs',
        (slab_shear (b - s)).quasiMeasurePreserving.ae hlocal] with p hp hq
      intro hy
      rw [hp] at hy
      exact hq hy
  have hstart' : ∀ᵐ p : ℝ × Vel, Y (a, p) ≤ 0 := by
    filter_upwards [heq a ⟨ha, hab⟩,
      (slab_shear (b - a)).quasiMeasurePreserving.ae hstart] with p hp hn
    rw [hp]
    exact mul_nonpos_of_nonneg_of_nonpos (hw _).le (neg_nonpos.mpr hn)
  filter_upwards [hmajor, hforce, hstart', heq b ⟨hb, le_rfl⟩]
    with p hmaj hfo hst hend
  have hms : Measurable (H p) :=
    slab_pull_meas (f := fun z : ℝ × ℝ × Vel => H z.2 z.1)
      (g := fun s : ℝ => (s, p)) hHm (measurable_id.prodMk measurable_const)
  have hi : IntegrableOn (H p) (Icc 0 b) := by
    refine (integrable_const (μ := volume.restrict (Icc 0 b)) (k p.2)).mono'
      hms.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hmaj
  obtain ⟨y, hy, hya, hyb, hinc⟩ :=
    slab_path_barrier (w := w p.2) (A := A p) (C := C) (D := D)
      ha hab hε hi hst hfo
  refine ⟨y, hy, hya, ?_, hinc⟩
  change y b = w p.2 * (-F b p.1 p.2)
  have he : Y (b, p) = w p.2 * (-F b p.1 p.2) := by
    simpa only [f, R, sub_self, zero_mul, sub_zero] using hend
  exact hyb.trans he

private lemma slab_geometric_zero {f : ℝ × Vel → ℝ} {D : ℝ}
    (h : ∀ n : ℕ, ∀ᵐ p : ℝ × Vel, f p ≤ (3 / 4 : ℝ) ^ n * D) :
    ∀ᵐ p : ℝ × Vel, f p ≤ 0 := by
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ, f p ≤ (3 / 4 : ℝ) ^ n * D :=
    ae_all_iff.mpr h
  have ht : Tendsto (fun n : ℕ => (3 / 4 : ℝ) ^ n * D) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) < 1 by norm_num)).mul_const D
  filter_upwards [hall] with p hp
  exact ge_of_tendsto ht (Eventually.of_forall hp)

/-- **Proposition 4.2 (Nonnegativity of small Gaussian signed integral solutions).** -/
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
  dsimp only
  obtain ⟨ρ, hρ, C, hC, hchar⟩ := slab_negative_characteristic hU hq1 hq2
  refine ⟨ρ, hρ, ?_⟩
  intro L T ε _hL hT hε hε1 F hmeas _hper hsol hinit hbound
  let K := C / ε
  have hK : 0 < K := div_pos hC hε
  let τ := 1 / (4 * K)
  have hτ : 0 < τ := by
    dsimp [τ]
    positivity
  have hKτ : K * τ = 1 / 4 := by
    dsimp [τ]
    field_simp
  have hstep (a : ℝ) (ha : 0 ≤ a)
      (hstart : ∀ᵐ p : ℝ × Vel, 0 ≤ F a p.1 p.2) :
      ∀ t ∈ Icc a (min T (a + τ)), ∀ᵐ p : ℝ × Vel, 0 ≤ F t p.1 p.2 := by
    have hind (n : ℕ) : ∀ t ∈ Icc a (min T (a + τ)), ∀ᵐ p : ℝ × Vel,
        weightQ q Ubar.bulkVel p.2 * (-F t p.1 p.2) ≤ (3 / 4 : ℝ) ^ n * ρ := by
      induction n with
      | zero =>
        intro t ht
        have ht' : t ∈ Icc 0 T :=
          ⟨ha.trans ht.1, ht.2.trans (min_le_left _ _)⟩
        filter_upwards [hbound t ht'] with p hp
        rw [pow_zero, one_mul]
        apply le_trans _ hp
        apply mul_le_mul_of_nonneg_left _ (slab_weight_pos _ _ _).le
        have hm := localMaxwellian_pos hU p.2
        linarith [neg_le_abs (F t p.1 p.2 - localMaxwellian Ubar p.2)]
      | succ n ih =>
        intro t ht
        have htT : t ≤ T := ht.2.trans (min_le_left _ _)
        have htτ : t ≤ a + τ := ht.2.trans (min_le_right _ _)
        have hD : 0 ≤ (3 / 4 : ℝ) ^ n * ρ := by positivity
        have hprev : ∀ s ∈ Icc a t, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * (-F s p.1 p.2) ≤ (3 / 4 : ℝ) ^ n * ρ :=
          fun s hs => ih s ⟨hs.1, hs.2.trans ht.2⟩
        have hshort : K * (t - a) ≤ 1 / 4 := by
          rw [← hKτ]
          exact mul_le_mul_of_nonneg_left (by linarith) hK.le
        filter_upwards
          [hchar hT hε hε1 hmeas hsol hbound ha ht.1 htT hD hstart hprev] with p hp
        obtain ⟨y, hy, hya, hyt, hinc⟩ := hp
        have hc := slab_crossing ht.1 hD hK.le hy hya hinc hshort
        rw [← hyt]
        calc
          y t ≤ 3 / 4 * ((3 / 4 : ℝ) ^ n * ρ) := hc
          _ = (3 / 4 : ℝ) ^ (n + 1) * ρ := by rw [pow_succ]; ring
    intro t ht
    have hz := slab_geometric_zero
      (f := fun p : ℝ × Vel => weightQ q Ubar.bulkVel p.2 * (-F t p.1 p.2))
      (D := ρ) (fun n => hind n t ht)
    filter_upwards [hz] with p hp
    by_contra! hn
    exact (not_lt_of_ge hp) (mul_pos (slab_weight_pos _ _ _) (neg_pos.mpr hn))
  have hglobal (n : ℕ) : ∀ t ∈ Icc 0 T, t ≤ (n : ℝ) * τ →
      ∀ᵐ p : ℝ × Vel, 0 ≤ F t p.1 p.2 := by
    induction n with
    | zero =>
      intro t ht htn
      have he : t = 0 := by
        simp only [Nat.cast_zero, zero_mul] at htn
        exact le_antisymm htn ht.1
      simpa [he] using hinit
    | succ n ih =>
      intro t ht htn
      by_cases hle : t ≤ (n : ℝ) * τ
      · exact ih t ht hle
      · have hn : 0 ≤ (n : ℝ) * τ := by positivity
        have hnT : (n : ℝ) * τ ≤ T := (lt_of_not_ge hle).le.trans ht.2
        have hstart := ih ((n : ℝ) * τ) ⟨hn, hnT⟩ le_rfl
        apply hstep ((n : ℝ) * τ) hn hstart t
        refine ⟨(lt_of_not_ge hle).le, le_min ht.2 ?_⟩
        rw [Nat.cast_succ, add_mul, one_mul] at htn
        exact htn
  obtain ⟨n, hn⟩ := exists_nat_gt (T / τ)
  intro t ht
  exact hglobal n t ht (ht.2.trans ((div_lt_iff₀ hτ).mp hn).le)

private lemma slab_shift_ae {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (a : ℝ) :
    ∀ᵐ p : ℝ × Vel, P (p.1 - a, p.2) :=
  (slab_xshift (fun _ => a) measurable_const).quasiMeasurePreserving.ae h

private lemma slab_all_shifts {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) (L : ℝ) :
    ∀ᵐ p : ℝ × Vel, ∀ k : ℤ, P (p.1 - (k : ℝ) * L, p.2) :=
  ae_all_iff.mpr fun k => slab_shift_ae h ((k : ℝ) * L)

private lemma slab_integer_abs (k : ℤ) :
    (k.natAbs : ℝ) = |(k : ℝ)| := by
  cases k with
  | ofNat n => simp
  | negSucc n =>
    simp
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
    ring

private lemma slab_integer_one {k : ℤ} (hk : k ≠ 0) :
    1 ≤ |(k : ℝ)| := by
  rw [← slab_integer_abs]
  have hn : 1 ≤ k.natAbs := by omega
  exact_mod_cast hn

private lemma slab_image_distance {x L : ℝ} (hL : 0 < L) (k : ℤ) :
    |(k : ℝ)| * L ≤ |x| + |x - (k : ℝ) * L| := by
  calc
    |(k : ℝ)| * L = |(k : ℝ) * L| := by rw [abs_mul, abs_of_pos hL]
    _ = |x - (x - (k : ℝ) * L)| := by ring_nf
    _ ≤ |x| + |x - (k : ℝ) * L| := abs_sub _ _

private lemma slab_unique_image {x R L : ℝ} (hL : 0 < L) (hR : 2 * R < L)
    {j k : ℤ} (hj : |x - (j : ℝ) * L| ≤ R)
    (hk : |x - (k : ℝ) * L| ≤ R) : j = k := by
  by_contra hne
  have hd := slab_integer_one (sub_ne_zero.mpr hne)
  have hm := mul_le_mul_of_nonneg_right hd hL.le
  have he :
      |((j - k : ℤ) : ℝ)| * L =
        |(x - (k : ℝ) * L) - (x - (j : ℝ) * L)| := by
    rw [show |((j - k : ℤ) : ℝ)| * L = |((j - k : ℤ) : ℝ) * L| by
      rw [abs_mul, abs_of_pos hL]]
    rw [Int.cast_sub]
    congr 1
    ring
  rw [he] at hm
  have ht := abs_sub (x - (k : ℝ) * L) (x - (j : ℝ) * L)
  linarith

private lemma slab_initial_nonneg {μ : Vel → ℝ} {g : SlabField}
    {R L : ℝ} (hL : 0 < L) (hR : 2 * R < L)
    (hμ : ∀ v, 0 < μ v)
    (hpos : ∀ᵐ p : ℝ × Vel, 0 ≤ μ p.2 + g 0 p.1 p.2)
    (hsupp : ∀ᵐ p : ℝ × Vel, R < |p.1| → g 0 p.1 p.2 = 0) :
    ∀ᵐ p : ℝ × Vel, 0 ≤ μ p.2 + periodizedSum L g 0 p.1 p.2 := by
  filter_upwards [slab_all_shifts hpos L, slab_all_shifts hsupp L] with p hp hs
  change ∀ k : ℤ, 0 ≤ μ p.2 + g 0 (p.1 - (k : ℝ) * L) p.2 at hp
  change ∀ k : ℤ, R < |p.1 - (k : ℝ) * L| →
    g 0 (p.1 - (k : ℝ) * L) p.2 = 0 at hs
  unfold periodizedSum
  by_cases hex : ∃ k : ℤ, |p.1 - (k : ℝ) * L| ≤ R
  · obtain ⟨k, hk⟩ := hex
    have hz : ∀ j : ℤ, j ≠ k → g 0 (p.1 - (j : ℝ) * L) p.2 = 0 := by
      intro j hj
      apply hs j
      by_contra! h
      exact hj (slab_unique_image hL hR h hk)
    rw [tsum_eq_single k hz]
    exact hp k
  · have hz : ∀ k : ℤ, g 0 (p.1 - (k : ℝ) * L) p.2 = 0 :=
      fun k => hs k (lt_of_not_ge fun hk => hex ⟨k, hk⟩)
    simp only [hz, tsum_zero, add_zero]
    exact (hμ p.2).le

private lemma slab_geometry {κ γ Λ R T L : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hR : 0 < R) (hT : 0 < T)
    (hbox : 4 * R + (4 * Λ + 4 * γ / κ) * T + 2 / κ ≤ L) :
    0 < L ∧ 2 * R < L ∧ 2 ≤ κ * L ∧
      γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T) := by
  have hL : 0 < L := lt_of_lt_of_le (by positivity) hbox
  have hr : 2 * R < L := by
    have hz : 0 < (4 * Λ + 4 * γ / κ) * T + 2 / κ := by positivity
    linarith
  have hm := mul_le_mul_of_nonneg_left hbox hκ.le
  have he : κ * (4 * R + (4 * Λ + 4 * γ / κ) * T + 2 / κ) =
      4 * κ * R + 4 * κ * Λ * T + 4 * γ * T + 2 := by
    field_simp
    <;> ring
  rw [he] at hm
  have hkr : 0 < κ * R := by positivity
  have hklt : 0 < κ * Λ * T := by positivity
  have hgt : 0 < γ * T := by positivity
  refine ⟨hL, hr, ?_, ?_⟩
  · linarith
  · linarith

private lemma slab_exp_two {κ L ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκL : 2 ≤ κ * L) :
    Real.exp (-(κ * L / ε)) ≤ 1 / 3 := by
  have he : 2 ≤ κ * L / ε := (le_div_iff₀ hε).mpr (by linarith)
  have hh : 3 ≤ Real.exp (κ * L / ε) := by
    linarith [Real.add_one_le_exp (κ * L / ε)]
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) hh

private lemma slab_image_decay {κ γ Λ R T L ε t x : ℝ}
    (hκ : 0 < κ) (hΛ : 0 < Λ) (hL : 0 < L)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hκL : 2 ≤ κ * L)
    (hgap : γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T))
    (ht : t ≤ T) (hx : |x| ≤ L / 2) {k : ℤ} (hk : k ≠ 0) :
    Real.exp (-(extConeWeight κ R Λ t (x - (k : ℝ) * L) / ε)) ≤
      Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) *
        (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
  have hn : 1 ≤ k.natAbs := by omega
  have hcast : ((k.natAbs - 1 : ℕ) : ℝ) = |(k : ℝ)| - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one, slab_integer_abs]
  have hdist := slab_image_distance (x := x) hL k
  have hd :
      L / 2 - R - Λ * T + ((k.natAbs - 1 : ℕ) : ℝ) * L ≤
        max (|x - (k : ℝ) * L| - R - Λ * t) 0 := by
    apply le_trans _ (le_max_left _ _)
    rw [hcast]
    linarith [mul_le_mul_of_nonneg_left ht hΛ.le]
  have hh :
      γ * T + κ / 4 * L + 1 / 2 + ((k.natAbs - 1 : ℕ) : ℝ) * (κ * L) ≤
        extConeWeight κ R Λ t (x - (k : ℝ) * L) := by
    unfold extConeWeight
    linarith [mul_le_mul_of_nonneg_left hd hκ.le]
  calc
    _ ≤ Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε) +
        ((k.natAbs - 1 : ℕ) : ℝ) * (-(κ * L / ε))) := by
      apply Real.exp_le_exp.mpr
      have hdiv := div_le_div_of_nonneg_right hh hε.le
      rw [add_div, mul_div_assoc] at hdiv
      linarith
    _ = Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) *
        Real.exp (-(κ * L / ε)) ^ (k.natAbs - 1) := by
      rw [Real.exp_add, Real.exp_nat_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (slab_exp_two hε hε1 hκL) _)
      (Real.exp_pos _).le

private lemma slab_side_sum (s : Finset ℤ) (f : ℤ → ℝ) {A : ℝ}
    (hA : 0 ≤ A)
    (hinj : Set.InjOn (fun k : ℤ => k.natAbs - 1) (↑s : Set ℤ))
    (hf : ∀ k ∈ s, f k ≤ A * (1 / 3 : ℝ) ^ (k.natAbs - 1)) :
    ∑ k ∈ s, f k ≤ 3 / 2 * A := by
  have hg := (hasSum_geometric_of_lt_one
    (show (0 : ℝ) ≤ 1 / 3 by norm_num)
    (show (1 / 3 : ℝ) < 1 by norm_num)).mul_left A
  calc
    _ ≤ ∑ k ∈ s, A * (1 / 3 : ℝ) ^ (k.natAbs - 1) := Finset.sum_le_sum hf
    _ = ∑ n ∈ s.image (fun k : ℤ => k.natAbs - 1), A * (1 / 3 : ℝ) ^ n := by
      rw [Finset.sum_image hinj]
    _ ≤ ∑' n : ℕ, A * (1 / 3 : ℝ) ^ n :=
      hg.summable.sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [hg.tsum_eq]; ring

private lemma slab_finite_tail (s : Finset ℤ) (hs : 0 ∉ s)
    (f : ℤ → ℝ) {w A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ k : ℤ, k ≠ 0 → w * |f k| ≤ A * (1 / 3 : ℝ) ^ (k.natAbs - 1)) :
    w * ∑ k ∈ s, |f k| ≤ 3 * A := by
  classical
  rw [Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not s (fun k : ℤ => 0 < k)
    (fun k => w * |f k|)]
  have hp : ∑ k ∈ s.filter (fun k : ℤ => 0 < k), w * |f k| ≤ 3 / 2 * A := by
    apply slab_side_sum _ (fun k => w * |f k|) hA
    · intro i hi j hj hij
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      dsimp only at hij
      omega
    · intro k hk
      exact hf k (ne_of_gt (Finset.mem_filter.mp hk).2)
  have hm : ∑ k ∈ s.filter (fun k : ℤ => ¬0 < k), w * |f k| ≤ 3 / 2 * A := by
    apply slab_side_sum _ (fun k => w * |f k|) hA
    · intro i hi j hj hij
      obtain ⟨his, hi'⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjs, hj'⟩ := Finset.mem_filter.mp hj
      have hi0 : i ≠ 0 := fun h => hs (h ▸ his)
      have hj0 : j ≠ 0 := fun h => hs (h ▸ hjs)
      dsimp only at hij
      omega
    · intro k hk
      have hks := (Finset.mem_filter.mp hk).1
      exact hf k (fun h => hs (h ▸ hks))
  linarith

private lemma slab_sum_tail (f : ℤ → ℝ) {w A : ℝ} (hw : 0 < w) (hA : 0 ≤ A)
    (hf : ∀ k : ℤ, k ≠ 0 → w * |f k| ≤ A * (1 / 3 : ℝ) ^ (k.natAbs - 1)) :
    Summable f ∧ w * |(∑' k : ℤ, f k) - f 0| ≤ 3 * A := by
  classical
  have hall (s : Finset ℤ) :
      ∑ k ∈ s, |f k| ≤ (3 * A + w * |f 0|) / w := by
    apply (le_div_iff₀ hw).mpr
    rw [mul_comm]
    by_cases hs : 0 ∈ s
    · rw [← Finset.sum_erase_add _ _ hs, mul_add]
      exact add_le_add_left
        (slab_finite_tail (s.erase 0) (Finset.notMem_erase _ _) f hA hf) _
    · have h := slab_finite_tail s hs f hA hf
      exact h.trans (le_add_of_nonneg_right (mul_nonneg hw.le (abs_nonneg _)))
  have hsum : Summable (fun k => |f k|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hall
  have hs : Summable f := hsum.of_abs
  refine ⟨hs, ?_⟩
  have ht : Tendsto (fun s : Finset ℤ => w * |(∑ k ∈ s, f k) - f 0|)
      atTop (𝓝 (w * |(∑' k : ℤ, f k) - f 0|)) :=
    (hs.hasSum.sub_const (f 0)).abs.const_mul w
  apply le_of_tendsto ht
  filter_upwards [eventually_ge_atTop ({0} : Finset ℤ)] with s hs0
  have hmem : 0 ∈ s := hs0 (by simp)
  rw [← Finset.sum_erase_add _ _ hmem, add_sub_cancel_right]
  apply le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le)
  exact slab_finite_tail _ (Finset.notMem_erase _ _) f hA hf

private lemma slab_period_tail {κ γ Λ R T L ε M q u : ℝ} {g : SlabField}
    (hκ : 0 < κ) (hΛ : 0 < Λ) (hL : 0 < L)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    (hκL : 2 ≤ κ * L)
    (hgap : γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T))
    (hg : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * |g t p.1 p.2| ≤
        M * Real.exp (-(extConeWeight κ R Λ t p.1 / ε))) :
    ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
      weightQ q u p.2 * |periodizedSum L g t p.1 p.2 - g t p.1 p.2| ≤
        3 * M * Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) := by
  intro t ht
  filter_upwards [slab_all_shifts (hg t ht) L] with p hp
  intro hx
  let f := fun k : ℤ => g t (p.1 - (k : ℝ) * L) p.2
  let A := M * Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
  have hA : 0 ≤ A := mul_nonneg hM (Real.exp_pos _).le
  have hf : ∀ k : ℤ, k ≠ 0 →
      weightQ q u p.2 * |f k| ≤ A * (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
    intro k hk
    have hi := slab_image_decay hκ hΛ hL hε hε1 hκL hgap ht.2 hx hk
    have hj := mul_le_mul_of_nonneg_left hi hM
    rw [← mul_assoc] at hj
    exact (hp k).trans hj
  have hh := (slab_sum_tail f (slab_weight_pos _ _ _) hA hf).2
  simpa only [periodizedSum, f, A, Int.cast_zero, zero_mul, sub_zero, mul_assoc] using hh

private lemma slab_cone_bound {κ R Λ ε M t x w a : ℝ}
    (hκ : 0 < κ) (hε : 0 < ε) (hM : 0 ≤ M)
    (h : w * |a| ≤ M * Real.exp (-(extConeWeight κ R Λ t x / ε))) :
    w * |a| ≤ M := by
  have hc : 0 ≤ extConeWeight κ R Λ t x :=
    mul_nonneg hκ.le (le_max_right _ _)
  have he : Real.exp (-(extConeWeight κ R Λ t x / ε)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg hc hε.le))
  exact h.trans (mul_le_of_le_one_right hM he)

private lemma slab_weight_triangle {w a b c : ℝ} (hw : 0 ≤ w) :
    w * |a - c| ≤ w * |a - b| + w * |b - c| := by
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  simpa only [sub_add_sub_cancel] using abs_add_le (a - b) (b - c)

private lemma slab_periodic_extend {F : SlabField} {L t : ℝ}
    (hL : 0 < L) (hper : IsSpatiallyPeriodic L F)
    {P : Vel → ℝ → Prop}
    (h : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 → P p.2 (F t p.1 p.2)) :
    ∀ᵐ p : ℝ × Vel, P p.2 (F t p.1 p.2) := by
  filter_upwards [slab_all_shifts h L] with p hp
  let k : ℤ := ⌊(p.1 + L / 2) / L⌋
  have hk₁ : (k : ℝ) * L ≤ p.1 + L / 2 :=
    (le_div_iff₀ hL).mp (Int.floor_le _)
  have hk₂ : p.1 + L / 2 < ((k : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hx : |p.1 - (k : ℝ) * L| ≤ L / 2 := by
    rw [abs_le]
    constructor <;> linarith
  have hpf : Function.Periodic (fun x => F t x p.2) L := fun x => hper t x p.2
  have he : F t (p.1 - (k : ℝ) * L) p.2 = F t p.1 p.2 := by
    simpa only [zsmul_eq_mul, Int.cast_neg, neg_mul, sub_eq_add_neg] using
      hpf.zsmul (-k) p.1
  have hh := hp k hx
  change P p.2 (F t (p.1 - (k : ℝ) * L) p.2) at hh
  rwa [he] at hh

private def SlabRegular (L : ℝ) (F : SlabField) : Prop :=
  Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) ∧
  IsSpatiallyPeriodic L F ∧
  ∀ t x, IsTransverselyEven (F t x)

private def SlabNear (T : ℝ) (w : ℝ → Vel → ℝ) (F G : SlabField) (D : ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
    w t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ D

private lemma slab_near_refl {T : ℝ} {w : ℝ → Vel → ℝ} (F : SlabField) :
    SlabNear T w F F 0 := by
  intro t _
  exact Eventually.of_forall fun p => by simp

private lemma slab_near_symm {T D : ℝ} {w : ℝ → Vel → ℝ} {F G : SlabField}
    (h : SlabNear T w F G D) : SlabNear T w G F D := by
  intro t ht
  filter_upwards [h t ht] with p hp
  rwa [abs_sub_comm]

private lemma slab_near_mono {T D E : ℝ} {w : ℝ → Vel → ℝ} {F G : SlabField}
    (h : SlabNear T w F G D) (hle : D ≤ E) : SlabNear T w F G E := by
  intro t ht
  filter_upwards [h t ht] with p hp
  exact hp.trans hle

private lemma slab_near_triangle {T D E : ℝ} {w : ℝ → Vel → ℝ}
    (hw : ∀ t v, 0 < w t v) {F G H : SlabField}
    (h₁ : SlabNear T w F G D) (h₂ : SlabNear T w G H E) :
    SlabNear T w F H (D + E) := by
  intro t ht
  filter_upwards [h₁ t ht, h₂ t ht] with p hp hq
  exact (slab_weight_triangle (b := G t p.1 p.2) (hw t p.2).le).trans
    (add_le_add hp hq)

private lemma slab_near_zero_limit {T : ℝ} {w : ℝ → Vel → ℝ}
    {F G : SlabField} {D : ℕ → ℝ} (hD : Tendsto D atTop (𝓝 0))
    (h : ∀ n, SlabNear T w F G (D n)) : SlabNear T w F G 0 := by
  intro t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n,
      w t p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ D n :=
    ae_all_iff.mpr fun n => h n t ht
  filter_upwards [hall] with p hp
  exact ge_of_tendsto hD (Eventually.of_forall hp)

private lemma slab_regular_limit {L T : ℝ} {w : ℝ → Vel → ℝ}
    (hw : ∀ t v, 0 < w t v)
    (X : ℕ → SlabField) (hX : ∀ n, SlabRegular L (X n))
    (R : ℕ → ℝ) (hR : Tendsto R atTop (𝓝 0))
    (hclose : ∀ n m, n ≤ m → SlabNear T w (X n) (X m) (R n)) :
    ∃ F : SlabField, SlabRegular L F ∧ ∀ n, SlabNear T w (X n) F (R n) := by
  let F : SlabField := fun t x v => limsup (fun n => X n t x v) atTop
  have hreg : SlabRegular L F := by
    refine ⟨?_, ?_, ?_⟩
    · exact Measurable.limsup
        (f := fun n (p : ℝ × ℝ × Vel) => X n p.1 p.2.1 p.2.2)
        (fun n => (hX n).1)
    · intro t x v
      have he : (fun n => X n t (x + L) v) = fun n => X n t x v :=
        funext fun n => (hX n).2.1 t x v
      exact congrArg (fun z : ℕ → ℝ => limsup z atTop) he
    · intro t x
      constructor
      · intro v
        have he : (fun n => X n t x (flipV2 v)) = fun n => X n t x v :=
          funext fun n => ((hX n).2.2 t x).1 v
        exact congrArg (fun z : ℕ → ℝ => limsup z atTop) he
      · intro v
        have he : (fun n => X n t x (flipV3 v)) = fun n => X n t x v :=
          funext fun n => ((hX n).2.2 t x).2 v
        exact congrArg (fun z : ℕ → ℝ => limsup z atTop) he
  refine ⟨F, hreg, ?_⟩
  intro n t ht
  have hall : ∀ᵐ p : ℝ × Vel, ∀ i j : ℕ, i ≤ j →
      w t p.2 * |X i t p.1 p.2 - X j t p.1 p.2| ≤ R i := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    by_cases hij : i ≤ j
    · filter_upwards [hclose i j hij t ht] with p hp
      exact fun _ => hp
    · exact Eventually.of_forall fun _ h => (hij h).elim
  filter_upwards [hall] with p hp
  let z : ℕ → ℝ := fun i => X i t p.1 p.2
  have hc : CauchySeq z := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hev : ∀ᶠ i in atTop, R i < w t p.2 * δ :=
      hR.eventually (gt_mem_nhds (mul_pos (hw t p.2) hδ))
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    refine ⟨N, ?_⟩
    intro i hi j hj
    rw [Real.dist_eq]
    rcases le_total i j with hij | hji
    · exact (mul_lt_mul_iff_right₀ (hw t p.2)).mp
        ((hp i j hij).trans_lt (hN i hi))
    · rw [abs_sub_comm]
      exact (mul_lt_mul_iff_right₀ (hw t p.2)).mp
        ((hp j i hji).trans_lt (hN j hj))
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have he : F t p.1 p.2 = a := ha.limsup_eq
  rw [he]
  have hlim : Tendsto (fun m => w t p.2 * |X n t p.1 p.2 - z m|)
      atTop (𝓝 (w t p.2 * |X n t p.1 p.2 - a|)) :=
    (tendsto_const_nhds.sub ha).abs.const_mul _
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop n] with m hm
  exact hp n m hm

private lemma slab_picard {L T ξ : ℝ} {w : ℝ → Vel → ℝ}
    (hw : ∀ t v, 0 < w t v) (hξ : 0 ≤ ξ)
    (A : SlabField) (P : SlabField → SlabField)
    (hA : SlabRegular L A)
    (hreg : ∀ F, SlabRegular L F → SlabNear T w A F (4 * ξ) →
      SlabRegular L (P F))
    (hseed : SlabNear T w A (P A) ξ)
    (hcontract : ∀ F G D, 0 ≤ D →
      SlabRegular L F → SlabRegular L G →
      SlabNear T w A F (4 * ξ) → SlabNear T w A G (4 * ξ) →
      SlabNear T w F G D → SlabNear T w (P F) (P G) (3 / 4 * D)) :
    ∃ F, SlabRegular L F ∧ SlabNear T w A F (4 * ξ) ∧ SlabNear T w F (P F) 0 := by
  let X : ℕ → SlabField := fun n => P^[n] A
  let R : ℕ → ℝ := fun n => (3 / 4 : ℝ) ^ n * (4 * ξ)
  have hX0 : X 0 = A := rfl
  have hXs (n : ℕ) : X (n + 1) = P (X n) := by
    exact Function.iterate_succ_apply' P n A
  have hR0 : R 0 = 4 * ξ := by simp [R]
  have hRs (n : ℕ) : R (n + 1) = 3 / 4 * R n := by
    dsimp [R]
    rw [pow_succ]
    ring
  have hRpos (n : ℕ) : 0 ≤ R n := by
    dsimp [R]
    positivity
  have hRt : Tendsto R atTop (𝓝 0) := by
    simpa [R] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one
        (show (0 : ℝ) ≤ 3 / 4 by norm_num)
        (show (3 / 4 : ℝ) < 1 by norm_num)).mul_const (4 * ξ)
  have hind (n : ℕ) :
      SlabRegular L (X n) ∧ SlabNear T w A (X n) (4 * ξ - R n) ∧
        SlabNear T w (X n) (X (n + 1)) (R n / 4) := by
    induction n with
    | zero =>
      rw [hXs, hX0, hR0, sub_self]
      refine ⟨hA, slab_near_refl A, ?_⟩
      convert hseed using 1
      <;> ring
    | succ n ih =>
      obtain ⟨hr, hb, hd⟩ := ih
      have hb' := slab_near_mono hb (sub_le_self _ (hRpos n))
      have hr' : SlabRegular L (X (n + 1)) := by
        rw [hXs]
        exact hreg _ hr hb'
      have hnext : SlabNear T w A (X (n + 1)) (4 * ξ - R (n + 1)) := by
        apply slab_near_mono (slab_near_triangle hw hb hd)
        rw [hRs]
        linarith
      have hnext' := slab_near_mono hnext (sub_le_self _ (hRpos (n + 1)))
      refine ⟨hr', hnext, ?_⟩
      have hc := hcontract _ _ _ (div_nonneg (hRpos n) (by norm_num))
        hr hr' hb' hnext' hd
      rw [← hXs n, ← hXs (n + 1)] at hc
      apply slab_near_mono hc
      rw [hRs]
      linarith
  have htail (n m : ℕ) (hnm : n ≤ m) :
      SlabNear T w (X n) (X m) (R n - R m) := by
    induction m, hnm using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact slab_near_refl _
    | succ m _ ih =>
      apply slab_near_mono (slab_near_triangle hw ih (hind m).2.2)
      rw [hRs]
      linarith
  obtain ⟨F, hF, hlim⟩ := slab_regular_limit hw X (fun n => (hind n).1) R hRt
    (fun n m hnm => slab_near_mono (htail n m hnm) (sub_le_self _ (hRpos m)))
  have hball : SlabNear T w A F (4 * ξ) := by
    simpa only [hX0, hR0] using hlim 0
  refine ⟨F, hF, hball, ?_⟩
  have ht : Tendsto (fun n => 3 / 4 * R n + 3 / 4 * R n) atTop (𝓝 0) := by
    simpa using (hRt.const_mul (3 / 4 : ℝ)).add (hRt.const_mul (3 / 4 : ℝ))
  apply slab_near_zero_limit ht
  intro n
  have hbn := slab_near_mono (hind n).2.1 (sub_le_self _ (hRpos n))
  have hc := hcontract _ _ _ (hRpos n) (hind n).1 hF hbn hball (hlim n)
  rw [← hXs n] at hc
  have hh := slab_near_triangle hw (slab_near_symm (hlim (n + 1))) hc
  rwa [hRs] at hh

private noncomputable def slabWeight (q u γ T ε : ℝ) (t : ℝ) (v : Vel) : ℝ :=
  Real.exp (γ * (T - t) / ε) * weightQ q u v

private noncomputable def slabRadius (C M γ T κ L ε : ℝ) : ℝ :=
  C * M ^ 2 * Real.exp (-((γ * T + 2 * (κ / 4) * L + 1) / ε))

private lemma slab_periodized_periodic (L : ℝ) (g : SlabField) :
    IsSpatiallyPeriodic L (periodizedSum L g) := by
  intro t x v
  let f := fun k : ℤ => g t (x - (k : ℝ) * L) v
  have he (k : ℤ) :
      g t (x + L - (k : ℝ) * L) v = f (k - 1) := by
    dsimp only [f]
    rw [Int.cast_sub, Int.cast_one]
    rw [show x + L - (k : ℝ) * L = x - ((k : ℝ) - 1) * L by ring]
  unfold periodizedSum
  simp_rw [he]
  simpa only [Equiv.subRight_apply] using (Equiv.subRight (1 : ℤ)).tsum_eq f

private lemma slab_periodized_even {g : SlabField}
    (he : ∀ t x, IsTransverselyEven (g t x)) (L t x : ℝ) :
    IsTransverselyEven (periodizedSum L g t x) := by
  constructor
  · intro v
    unfold periodizedSum
    exact tsum_congr fun k => (he t (x - (k : ℝ) * L)).1 v
  · intro v
    unfold periodizedSum
    exact tsum_congr fun k => (he t (x - (k : ℝ) * L)).2 v

private lemma slab_periodized_regular {U : EulerState} {g : SlabField}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2))
    (he : ∀ t x, IsTransverselyEven (g t x)) (L : ℝ) :
    SlabRegular L (fun t x v => localMaxwellian U v + periodizedSum L g t x v) := by
  have hμ : Measurable (localMaxwellian U) := by
    unfold localMaxwellian
    fun_prop
  refine ⟨?_, ?_, ?_⟩
  · apply (hμ.comp measurable_snd.snd).add
    unfold periodizedSum
    apply Measurable.tsum
    intro k
    exact hm.comp (measurable_fst.prodMk
      ((measurable_snd.fst.sub measurable_const).prodMk measurable_snd.snd))
  · intro t x v
    exact congrArg (fun a => localMaxwellian U v + a)
      (slab_periodized_periodic L g t x v)
  · intro t x
    have h₁ := localMaxwellian_isTransverselyEven U
    have h₂ := slab_periodized_even he L t x
    constructor
    · intro v
      exact congrArg₂ (· + ·) (h₁.1 v) (h₂.1 v)
    · intro v
      exact congrArg₂ (· + ·) (h₁.2 v) (h₂.2 v)

private lemma slab_weight_ge {q u γ T ε t : ℝ} (hγ : 0 < γ) (hε : 0 < ε)
    (ht : t ≤ T) (v : Vel) :
    weightQ q u v ≤ slabWeight q u γ T ε t v := by
  have he : 1 ≤ Real.exp (γ * (T - t) / ε) :=
    Real.one_le_exp_iff.mpr (div_nonneg
      (mul_nonneg hγ.le (sub_nonneg.mpr ht)) hε.le)
  exact le_mul_of_one_le_left (slab_weight_pos _ _ _).le he

private lemma slab_ball_bound {q u γ T κ ε L R Λ M ξ : ℝ}
    {μ : Vel → ℝ} {g F : SlabField}
    (hγ : 0 < γ) (hκ : 0 < κ) (hΛ : 0 < Λ)
    (hL : 0 < L) (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    (hκL : 2 ≤ κ * L)
    (hgap : γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T))
    (hξ : 4 * ξ ≤ M / 2)
    (hE : Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) ≤ 1 / 2)
    (hg : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * |g t p.1 p.2| ≤
        M * Real.exp (-(extConeWeight κ R Λ t p.1 / ε)))
    (hp : IsSpatiallyPeriodic L F)
    (hb : SlabNear T (slabWeight q u γ T ε)
      (fun t x v => μ v + periodizedSum L g t x v) F (4 * ξ)) :
    ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q u p.2 * |F t p.1 p.2 - μ p.2| ≤ 4 * M := by
  have htail := slab_period_tail hκ hΛ hL hε hε1 hM hκL hgap hg
  intro t ht
  apply slab_periodic_extend (t := t) hL hp
    (P := fun v a => weightQ q u v * |a - μ v| ≤ 4 * M)
  filter_upwards [slab_near_symm hb t ht, htail t ht, hg t ht]
    with p hclose hrest hmain
  intro hx
  let A := μ p.2 + periodizedSum L g t p.1 p.2
  let B := μ p.2 + g t p.1 p.2
  have hw := (slab_weight_pos q u p.2).le
  have hd : weightQ q u p.2 * |F t p.1 p.2 - A| ≤ M / 2 := by
    apply le_trans _ (hclose.trans hξ)
    exact mul_le_mul_of_nonneg_right (slab_weight_ge hγ hε ht.2 _) (abs_nonneg _)
  have hr : weightQ q u p.2 * |A - B| ≤ 3 * M * (1 / 2) := by
    dsimp only [A, B]
    rw [add_sub_add_left_eq_sub]
    exact (hrest hx).trans (mul_le_mul_of_nonneg_left hE (by positivity))
  have hm : weightQ q u p.2 * |B - μ p.2| ≤ M := by
    dsimp only [B]
    rw [add_sub_cancel_left]
    exact slab_cone_bound hκ hε hM hmain
  have h₁ := slab_weight_triangle (a := F t p.1 p.2) (b := A) (c := μ p.2) hw
  have h₂ := slab_weight_triangle (a := A) (b := B) (c := μ p.2) hw
  linarith only [h₁, h₂, hd, hr, hm, hM]

private noncomputable def slabSource (μ : Vel → ℝ) (F : SlabField) : SlabField :=
  fun s x v => boltzmannQ (F s x) (F s x) v +
    collFreq μ v * (F s x v - μ v)

private noncomputable def slabDamped (μ : Vel → ℝ) (ε : ℝ)
    (A F : SlabField) : SlabField :=
  fun t x v => μ v +
    Real.exp (collFreq μ v / ε * (0 - t)) *
      (A 0 (x - t * v 0) v - μ v) +
    ε⁻¹ * ∫ s in Ioc 0 t,
      Real.exp (collFreq μ v / ε * (s - t)) *
        slabSource μ F s (x - (t - s) * v 0) v

lemma slab_freq_meas {μ : Vel → ℝ} (hm : Measurable μ) :
    Measurable (collFreq μ) := by
  unfold collFreq
  apply Measurable.const_mul
  apply slab_integral_meas
  fun_prop

private lemma slab_source_meas {μ : Vel → ℝ} {F : SlabField}
    (hμ : Measurable μ)
    (hf : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel =>
      slabSource μ F p.1 p.2.1 p.2.2) := by
  exact (slab_Q_meas (F := F) hf).add
    (((slab_freq_meas hμ).comp measurable_snd.snd).mul
      (hf.sub (hμ.comp measurable_snd.snd)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_source_slice {μ w : Vel → ℝ} {ρ C D s : ℝ}
    {F G : SlabField} (hμ : Measurable μ) (hw : Measurable w)
    (hlip : SlabVelocityLip μ w (collFreq μ) ρ C)
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    (hFb : ∀ᵐ p : ℝ × Vel, w p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ)
    (hGb : ∀ᵐ p : ℝ × Vel, w p.2 * |G s p.1 p.2 - μ p.2| ≤ ρ)
    (hD : 0 ≤ D)
    (hd : ∀ᵐ p : ℝ × Vel, w p.2 * |F s p.1 p.2 - G s p.1 p.2| ≤ D) :
    ∀ᵐ p : ℝ × Vel, w p.2 *
      |slabSource μ F s p.1 p.2 - slabSource μ G s p.1 p.2| ≤
        (C + collFreq μ p.2 / 4) * D := by
  let m := (volume : Measure ℝ).prod (volume : Measure Vel)
  have h₁ : ∀ᵐ p ∂m, w p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ := hFb
  have h₂ : ∀ᵐ p ∂m, w p.2 * |G s p.1 p.2 - μ p.2| ≤ ρ := hGb
  have h₃ : ∀ᵐ p ∂m, w p.2 * |F s p.1 p.2 - G s p.1 p.2| ≤ D := hd
  have hmk : Measurable (fun p : ℝ × Vel => (s, p)) :=
    measurable_const.prodMk measurable_id
  have hsf : Measurable (fun p : ℝ × Vel => slabSource μ F s p.1 p.2) :=
    slab_eval_meas (slabSource μ F) (slab_source_meas (F := F) hμ hF)
      (fun _ => s) Prod.fst Prod.snd hmk
  have hsg : Measurable (fun p : ℝ × Vel => slabSource μ G s p.1 p.2) :=
    slab_eval_meas (slabSource μ G) (slab_source_meas (F := G) hμ hG)
      (fun _ => s) Prod.fst Prod.snd hmk
  have hν := slab_freq_meas hμ
  apply slab_ae_product (m := (volume : Measure ℝ)) (n := (volume : Measure Vel))
  · apply measurableSet_le ((hw.comp measurable_snd).mul (hsf.sub hsg).abs)
    fun_prop
  · filter_upwards [Measure.ae_ae_of_ae_prod h₁, Measure.ae_ae_of_ae_prod h₂,
      Measure.ae_ae_of_ae_prod h₃] with x hx hy hz
    have hmx : Measurable (fun v : Vel => (s, x, v)) :=
      measurable_const.prodMk (measurable_const.prodMk measurable_id)
    have hf : Measurable (F s x) := hF.comp hmx
    have hg : Measurable (G s x) := hG.comp hmx
    filter_upwards [hlip _ _ D hD hf hg hx hy hz] with v hv
    have he : slabSource μ F s x v - slabSource μ G s x v =
        boltzmannQ (F s x) (F s x) v - boltzmannQ (G s x) (G s x) v +
          collFreq μ v * (F s x v - G s x v) := by
      unfold slabSource
      ring
    change w v * |slabSource μ F s x v - slabSource μ G s x v| ≤ _
    rw [he]
    exact hv

private lemma slab_along_bound {t : ℝ}
    {H : ℝ × ℝ × Vel → ℝ} {K : ℝ → Vel → ℝ}
    (hm : Measurable H)
    (hk : Measurable (fun z : ℝ × Vel => K z.1 z.2))
    (hb : ∀ s ∈ Icc 0 t, ∀ᵐ p : ℝ × Vel, |H (s, p)| ≤ K s p.2) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      |H (s, p.1 - (t - s) * p.2 0, p.2)| ≤ K s p.2 := by
  let R := fun z : ℝ × ℝ × Vel =>
    (z.1, z.2.1 - (t - z.1) * z.2.2 0, z.2.2)
  have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hr : Measurable R :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd)
  have hh : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      |H (s, p.1 - (t - s) * p.2 0, p.2)| ≤ K s p.2 := by
    apply slab_time_ae (P := fun z => |H (R z)| ≤ K z.1 z.2.2)
    · exact measurableSet_le (hm.comp hr).abs
        (hk.comp (measurable_fst.prodMk measurable_snd.snd))
    · intro s hs
      exact (slab_shear (t - s)).quasiMeasurePreserving.ae (hb s hs)
  filter_upwards [hh] with p hp
  exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hp

private lemma slab_kernel_mass {a ε t : ℝ} (ht : 0 ≤ t) :
    (∫ s in Ioc 0 t, a / ε * Real.exp (a / ε * (s - t))) ≤ 1 := by
  let f := fun s : ℝ => Real.exp (a / ε * (s - t))
  let g := fun s : ℝ => a / ε * Real.exp (a / ε * (s - t))
  have hd (s : ℝ) : HasDerivAt f (g s) s := by
    have h := (((hasDerivAt_id' s).sub_const t).const_mul (a / ε)).exp
    simpa only [f, g, mul_one, mul_comm] using h
  have hc : Continuous g := by
    unfold g
    fun_prop
  have he : (∫ s in (0 : ℝ)..t, g s) = f t - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hd s) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le ht] at he
  change (∫ s in Ioc 0 t, g s) ≤ 1
  rw [he]
  have hft : f t = 1 := by simp [f]
  rw [hft]
  exact sub_le_self _ (Real.exp_pos _).le

private lemma slab_damped_int {a ε t B : ℝ} (ha : 0 ≤ a) (hε : 0 < ε)
    {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t), |f s| ≤ B) :
    IntegrableOn (fun s => Real.exp (a / ε * (s - t)) * f s) (Ioc 0 t) := by
  refine (integrable_const (μ := volume.restrict (Ioc 0 t)) B).mono'
    (by fun_prop) ?_
  filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with s hs hst
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (a / ε * (s - t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha hε.le)
        (sub_nonpos.mpr hst.2))
  exact (mul_le_of_le_one_left (abs_nonneg _) he).trans hs

set_option maxHeartbeats 1200000 in
private lemma slab_damped_difference {a C γ ε T t w D : ℝ}
    (ha : 0 ≤ a) (hC : 0 < C) (hγ : γ = 4 * C)
    (hε : 0 < ε) (ht : 0 ≤ t) (hw : 0 < w) (hD : 0 ≤ D)
    {f g : ℝ → ℝ}
    (hf : IntegrableOn (fun s => Real.exp (a / ε * (s - t)) * f s) (Ioc 0 t))
    (hg : IntegrableOn (fun s => Real.exp (a / ε * (s - t)) * g s) (Ioc 0 t))
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      w * |f s - g s| ≤ (C + a / 4) *
        (D / Real.exp (γ * (T - s) / ε))) :
    Real.exp (γ * (T - t) / ε) * w *
      |ε⁻¹ * (∫ s in Ioc 0 t, Real.exp (a / ε * (s - t)) * f s) -
       ε⁻¹ * (∫ s in Ioc 0 t, Real.exp (a / ε * (s - t)) * g s)| ≤
      3 / 4 * D := by
  let b := a + γ
  let K := fun s : ℝ => b / ε * Real.exp (b / ε * (s - t))
  let W := Real.exp (γ * (T - t) / ε) * w
  have hW : 0 < W := mul_pos (Real.exp_pos _) hw
  have hK : Continuous K := by
    unfold K
    fun_prop
  have hi : IntegrableOn K (Ioc 0 t) :=
    (hK.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hmass : (∫ s in Ioc 0 t, K s) ≤ 1 :=
    slab_kernel_mass (a := b) (ε := ε) ht
  have hdom : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ‖(W * ε⁻¹) * (Real.exp (a / ε * (s - t)) * f s -
        Real.exp (a / ε * (s - t)) * g s)‖ ≤ K s * (D / 4) := by
    filter_upwards [hb] with s hs
    have he : Real.exp (γ * (T - t) / ε) *
          Real.exp (a / ε * (s - t)) =
        Real.exp (b / ε * (s - t)) * Real.exp (γ * (T - s) / ε) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp only [b]
      ring
    have hs' : Real.exp (γ * (T - s) / ε) * (w * |f s - g s|) ≤
        (C + a / 4) * D := by
      have hh := mul_le_mul_of_nonneg_left hs
        (Real.exp_pos (γ * (T - s) / ε)).le
      apply hh.trans
      exact le_of_eq (by field_simp)
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (mul_pos hW (inv_pos.mpr hε)), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    calc
      _ = (ε⁻¹ * Real.exp (b / ε * (s - t))) *
          (Real.exp (γ * (T - s) / ε) * (w * |f s - g s|)) := by
        dsimp only [W]
        rw [show Real.exp (γ * (T - t) / ε) * w * ε⁻¹ *
            (Real.exp (a / ε * (s - t)) * |f s - g s|) =
            ε⁻¹ * (Real.exp (γ * (T - t) / ε) *
              Real.exp (a / ε * (s - t))) * (w * |f s - g s|) by ring, he]
        ring
      _ ≤ (ε⁻¹ * Real.exp (b / ε * (s - t))) * ((C + a / 4) * D) :=
        mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = K s * (D / 4) := by
        dsimp only [K, b]
        rw [hγ]
        ring
  have hh := norm_integral_le_of_norm_le (hi.mul_const (D / 4)) hdom
  rw [integral_const_mul, integral_sub hf hg, integral_mul_const,
    Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hW (inv_pos.mpr hε))] at hh
  rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hε), ← mul_assoc]
  apply hh.trans
  have hh' := mul_le_mul_of_nonneg_right hmass (show 0 ≤ D / 4 by positivity)
  linarith only [hh', hD]

private lemma slab_source_majorant {U : EulerState} {q ρ C T t : ℝ}
    (hρ : 0 < ρ)
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C)
    {F : SlabField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hFb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F s p.1 p.2 - localMaxwellian U p.2| ≤ ρ)
    (ht : t ≤ T) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      |slabSource (localMaxwellian U) F s (p.1 - (t - s) * p.2 0) p.2| ≤
        ((C + collFreq (localMaxwellian U) p.2 / 4) * ρ) /
          weightQ q U.bulkVel p.2 := by
  let μ := localMaxwellian U
  let w := weightQ q U.bulkVel
  let G : SlabField := fun _ _ v => μ v
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have hw : Measurable w := by unfold w weightQ; fun_prop
  have hν := slab_freq_meas hμ
  have hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) :=
    hμ.comp measurable_snd.snd
  have hz (s x : ℝ) (v : Vel) : slabSource μ G s x v = 0 := by
    change boltzmannQ (localMaxwellian U) (localMaxwellian U) v +
      collFreq μ v * (μ v - μ v) = 0
    rw [boltzmannQ_localMaxwellian_self, sub_self, mul_zero, add_zero]
  apply slab_along_bound
    (H := fun p => slabSource μ F p.1 p.2.1 p.2.2)
    (K := fun _ v => ((C + collFreq μ v / 4) * ρ) / w v)
    (slab_source_meas (F := F) hμ hF)
  · fun_prop
  · intro s hs
    have hf := hFb s ⟨hs.1, hs.2.trans ht⟩
    have hg : ∀ᵐ p : ℝ × Vel, w p.2 * |G s p.1 p.2 - μ p.2| ≤ ρ :=
      Eventually.of_forall fun p => by simp [G, hρ.le]
    have hh := slab_source_slice (F := F) (G := G) (s := s)
      hμ hw hlip hF hG hf hg hρ.le hf
    filter_upwards [hh] with p hp
    rw [hz, sub_zero] at hp
    change |slabSource μ F s p.1 p.2| ≤
      ((C + collFreq μ p.2 / 4) * ρ) / w p.2
    rw [le_div_iff₀ (show 0 < w p.2 from slab_weight_pos _ _ _), mul_comm]
    exact hp

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_damped_contract {U : EulerState} (hU : U.IsPhysical)
    {q ρ C γ ε T D : ℝ} (hρ : 0 < ρ) (hC : 0 < C)
    (hγ : γ = 4 * C) (hε : 0 < ε) (hD : 0 ≤ D)
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C)
    (A F G : SlabField)
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hG : Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2))
    (hFb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F s p.1 p.2 - localMaxwellian U p.2| ≤ ρ)
    (hGb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |G s p.1 p.2 - localMaxwellian U p.2| ≤ ρ)
    (hd : SlabNear T (slabWeight q U.bulkVel γ T ε) F G D) :
    SlabNear T (slabWeight q U.bulkVel γ T ε)
      (slabDamped (localMaxwellian U) ε A F)
      (slabDamped (localMaxwellian U) ε A G) (3 / 4 * D) := by
  let μ := localMaxwellian U
  let w := weightQ q U.bulkVel
  let ν := collFreq μ
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have hw : Measurable w := by unfold w weightQ; fun_prop
  have hν : Measurable ν := slab_freq_meas hμ
  have hνp (v : Vel) : 0 ≤ ν v :=
    mul_nonneg Real.pi_pos.le
      (integral_nonneg fun u => mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU u).le)
  have hsf := slab_source_meas (F := F) hμ hF
  have hsg := slab_source_meas (F := G) hμ hG
  intro t ht
  let E := fun s : ℝ => Real.exp (γ * (T - s) / ε)
  have hE : Measurable E := by unfold E; fun_prop
  have hEp (s : ℝ) : 0 < E s := Real.exp_pos _
  let H := fun z : ℝ × ℝ × Vel =>
    slabSource μ F z.1 z.2.1 z.2.2 - slabSource μ G z.1 z.2.1 z.2.2
  let K := fun s (v : Vel) => ((C + ν v / 4) * (D / E s)) / w v
  have hHm : Measurable H := hsf.sub hsg
  have hKm : Measurable (fun z : ℝ × Vel => K z.1 z.2) := by
    dsimp only [K]
    fun_prop
  have hdiff : ∀ s ∈ Icc 0 t, ∀ᵐ p : ℝ × Vel, |H (s, p)| ≤ K s p.2 := by
    intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    have hds : ∀ᵐ p : ℝ × Vel,
        w p.2 * |F s p.1 p.2 - G s p.1 p.2| ≤ D / E s := by
      filter_upwards [hd s hs'] with p hp
      rw [le_div_iff₀ (hEp s), mul_comm _ (E s), ← mul_assoc]
      exact hp
    have hh := slab_source_slice (F := F) (G := G) (s := s)
      hμ hw hlip hF hG (hFb s hs') (hGb s hs')
      (div_nonneg hD (hEp s).le) hds
    filter_upwards [hh] with p hp
    change |H (s, p)| ≤ ((C + ν p.2 / 4) * (D / E s)) / w p.2
    rw [le_div_iff₀ (show 0 < w p.2 from slab_weight_pos _ _ _), mul_comm]
    exact hp
  have hpath := slab_along_bound (H := H) (K := K) hHm hKm hdiff
  have hmajF := slab_source_majorant (F := F) hρ hlip hF hFb ht.2
  have hmajG := slab_source_majorant (F := G) hρ hlip hG hGb ht.2
  filter_upwards [hpath, hmajF, hmajG] with p hp hpF hpG
  let f := fun s => slabSource μ F s (p.1 - (t - s) * p.2 0) p.2
  let g := fun s => slabSource μ G s (p.1 - (t - s) * p.2 0) p.2
  have hmk : Measurable (fun s : ℝ => (s, p.1 - (t - s) * p.2 0, p.2)) := by
    fun_prop
  have hfm : Measurable f :=
    slab_eval_meas (slabSource μ F) hsf id
      (fun s => p.1 - (t - s) * p.2 0) (fun _ => p.2) hmk
  have hgm : Measurable g :=
    slab_eval_meas (slabSource μ G) hsg id
      (fun s => p.1 - (t - s) * p.2 0) (fun _ => p.2) hmk
  have hfi := slab_damped_int (t := t) (hνp p.2) hε hfm hpF
  have hgi := slab_damped_int (t := t) (hνp p.2) hε hgm hpG
  have hwp : 0 < w p.2 := slab_weight_pos _ _ _
  have hh : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      w p.2 * |f s - g s| ≤ (C + ν p.2 / 4) * (D / E s) := by
    filter_upwards [hp] with s hs
    change |f s - g s| ≤ ((C + ν p.2 / 4) * (D / E s)) / w p.2 at hs
    rw [le_div_iff₀ hwp, mul_comm] at hs
    exact hs
  have hc := slab_damped_difference (T := T) (f := f) (g := g)
    (hνp p.2) hC hγ hε ht.1 hwp hD hfi hgi hh
  dsimp only [slabDamped]
  rw [add_sub_add_left_eq_sub]
  exact hc

private lemma slab_sphere_isometry (e : Vel ≃ₗᵢ[ℝ] Vel) :
    MeasurePreserving e (sphereSurfaceMeasure 3) (sphereSurfaceMeasure 3) := by
  have he : MeasurePreserving e (volume : Measure Vel) volume :=
    e.measurePreserving
  let S := puncturedUnitBall 3
  let r := fun v : Vel => ‖v‖⁻¹ • v
  have hr : Measurable r := by unfold r; fun_prop
  have hS : MeasurableSet S := by
    unfold S puncturedUnitBall
    exact measurableSet_ball.diff (measurableSet_singleton _)
  have hpre : e ⁻¹' S = S := by
    ext v
    simp [S, mem_puncturedUnitBall]
  have hres : Measure.map e (volume.restrict S) = volume.restrict S := by
    ext s hs
    rw [Measure.map_apply he.measurable hs, Measure.restrict_apply (he.measurable hs),
      Measure.restrict_apply hs]
    have hh := congrArg (fun m : Measure Vel => m (s ∩ S)) he.map_eq
    rw [Measure.map_apply he.measurable (hs.inter hS), preimage_inter, hpre] at hh
    exact hh
  have hcomm : (e : Vel → Vel) ∘ r = r ∘ e := by
    funext v
    simp only [Function.comp_apply, r, map_smul, e.norm_map]
  refine ⟨he.measurable, ?_⟩
  unfold sphereSurfaceMeasure
  rw [Measure.map_smul, Measure.map_map he.measurable hr, hcomm,
    ← Measure.map_map hr he.measurable, hres]
  exact he.measurable.aemeasurable

private lemma slab_isometry_integral {m : Measure Vel} (e : Vel ≃ₗᵢ[ℝ] Vel)
    (he : MeasurePreserving e m m) (f : Vel → ℝ) :
    (∫ v, f (e v) ∂m) = ∫ v, f v ∂m :=
  he.integral_comp e.toHomeomorph.measurableEmbedding f

lemma slab_freq_isometry (e : Vel ≃ₗᵢ[ℝ] Vel)
    {μ : Vel → ℝ} (hμ : ∀ v, μ (e v) = μ v) (v : Vel) :
    collFreq μ (e v) = collFreq μ v := by
  have he : MeasurePreserving e (volume : Measure Vel) volume :=
    e.measurePreserving
  unfold collFreq
  rw [← slab_isometry_integral e he (fun u => ‖e v - u‖ * μ u)]
  simp only [← map_sub, e.norm_map, hμ]

private lemma slab_Q_isometry (e : Vel ≃ₗᵢ[ℝ] Vel)
    {f : Vel → ℝ} (hf : ∀ v, f (e v) = f v) (v : Vel) :
    boltzmannQ f f (e v) = boltzmannQ f f v := by
  have he : MeasurePreserving e (volume : Measure Vel) volume :=
    e.measurePreserving
  have hs := slab_sphere_isometry e
  let J := fun a b σ : Vel => |inner ℝ (a - b) σ| *
    (f (elasticPostVel a b σ) * f (elasticPostVelStar a b σ) +
     f (elasticPostVel a b σ) * f (elasticPostVelStar a b σ) -
     f a * f b - f a * f b)
  have hJ (u σ : Vel) : J (e v) (e u) (e σ) = J v u σ := by
    have hi : inner ℝ (e v - e u) (e σ) = inner ℝ (v - u) σ := by
      rw [← map_sub, e.inner_map_map]
    have hp : elasticPostVel (e v) (e u) (e σ) = e (elasticPostVel v u σ) := by
      unfold elasticPostVel
      rw [hi, map_sub, map_smul]
    have hq : elasticPostVelStar (e v) (e u) (e σ) =
        e (elasticPostVelStar v u σ) := by
      unfold elasticPostVelStar
      rw [hi, map_add, map_smul]
    dsimp only [J]
    rw [hi, hp, hq, hf, hf, hf, hf]
  change (1 / 4 : ℝ) * (∫ u : Vel, ∫ σ, J (e v) u σ ∂sphereSurfaceMeasure 3) =
    (1 / 4 : ℝ) * (∫ u : Vel, ∫ σ, J v u σ ∂sphereSurfaceMeasure 3)
  rw [← slab_isometry_integral e he
    (fun u => ∫ σ, J (e v) u σ ∂sphereSurfaceMeasure 3)]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  rw [← slab_isometry_integral e hs (J (e v) (e u))]
  exact integral_congr_ae (Eventually.of_forall (hJ u))

private lemma slab_flip_equiv (j : Fin 3)
    (hn : ∀ v : Vel,
      ‖(WithLp.toLp 2 (fun i : Fin 3 => if i = j then -v i else v i) : Vel)‖ =
        ‖v‖) :
    ∃ e : Vel ≃ₗᵢ[ℝ] Vel, ∀ v : Vel,
      e v = WithLp.toLp 2 (fun i : Fin 3 => if i = j then -v i else v i) := by
  let f : Vel →ₗ[ℝ] Vel :=
    { toFun := fun v => WithLp.toLp 2 (fun i => if i = j then -v i else v i)
      map_add' := by
        intro v u
        ext i
        change (if i = j then -(v i + u i) else v i + u i) =
          (if i = j then -v i else v i) + (if i = j then -u i else u i)
        split <;> ring
      map_smul' := by
        intro a v
        ext i
        change (if i = j then -(a * v i) else a * v i) =
          a * (if i = j then -v i else v i)
        split <;> ring }
  have hi : Function.Involutive f := by
    intro v
    ext i
    change (if i = j then -(if i = j then -v i else v i)
      else (if i = j then -v i else v i)) = v i
    by_cases h : i = j <;> simp only [h, if_true, if_false, neg_neg]
  let e : Vel ≃ₗᵢ[ℝ] Vel :=
    { toLinearEquiv := LinearEquiv.ofInvolutive f hi
      norm_map' := hn }
  exact ⟨e, fun _ => rfl⟩

private lemma slab_damped_isometry {μ : Vel → ℝ} {A F : SlabField}
    (e : Vel ≃ₗᵢ[ℝ] Vel)
    (he : ∀ v : Vel, e v 0 = v 0)
    (hμ : ∀ v, μ (e v) = μ v)
    (hA : ∀ t x v, A t x (e v) = A t x v)
    (hF : ∀ t x v, F t x (e v) = F t x v)
    (ε t x : ℝ) (v : Vel) :
    slabDamped μ ε A F t x (e v) = slabDamped μ ε A F t x v := by
  have hν := slab_freq_isometry e hμ v
  have hsrc (s y : ℝ) : slabSource μ F s y (e v) = slabSource μ F s y v := by
    unfold slabSource
    rw [slab_Q_isometry e (hF s y), hν, hF, hμ]
  simp only [slabDamped, hν, hμ, he, hA, hsrc]

private lemma slab_varying_integral_meas {α : Type*} [MeasurableSpace α]
    {b : α → ℝ} {H : α → ℝ → ℝ}
    (hb : Measurable b)
    (hm : Measurable (fun z : α × ℝ => H z.1 z.2)) :
    Measurable (fun p => ∫ s in Ioc 0 (b p), H p s) := by
  simp_rw [← integral_indicator measurableSet_Ioc]
  apply slab_integral_meas
  have hs : MeasurableSet {z : α × ℝ | z.2 ∈ Ioc 0 (b z.1)} :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (hb.comp measurable_fst))
  exact hm.indicator hs

set_option maxHeartbeats 1000000 in
private lemma slab_damped_meas {μ : Vel → ℝ} {ε : ℝ} {A F : SlabField}
    (hμ : Measurable μ)
    (hA : Measurable (fun p : ℝ × ℝ × Vel => A p.1 p.2.1 p.2.2))
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel =>
      slabDamped μ ε A F p.1 p.2.1 p.2.2) := by
  let ν := collFreq μ
  let S := fun p : ℝ × ℝ × Vel => slabSource μ F p.1 p.2.1 p.2.2
  have hν : Measurable ν := slab_freq_meas hμ
  have hS : Measurable S := slab_source_meas (F := F) hμ hF
  have hv : Measurable (fun p : ℝ × ℝ × Vel => p.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hm₀ : Measurable (fun p : ℝ × ℝ × Vel =>
      A 0 (p.2.1 - p.1 * p.2.2 0) p.2.2) :=
    hA.comp (measurable_const.prodMk
      ((measurable_snd.fst.sub (measurable_fst.mul hv)).prodMk measurable_snd.snd))
  let H := fun (p : ℝ × ℝ × Vel) (s : ℝ) =>
    Real.exp (ν p.2.2 / ε * (s - p.1)) *
      S (s, p.2.1 - (p.1 - s) * p.2.2 0, p.2.2)
  have hH : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ => H z.1 z.2) := by
    have hr : Measurable (fun z : (ℝ × ℝ × Vel) × ℝ =>
        (z.2, z.1.2.1 - (z.1.1 - z.2) * z.1.2.2 0, z.1.2.2)) :=
      measurable_snd.prodMk
        ((measurable_fst.snd.fst.sub
          ((measurable_fst.fst.sub measurable_snd).mul
            (hv.comp measurable_fst))).prodMk measurable_fst.snd.snd)
    exact (((hν.comp measurable_fst.snd.snd).div_const ε).mul
      (measurable_snd.sub measurable_fst.fst)).exp.mul (hS.comp hr)
  have hint := slab_varying_integral_meas (H := H)
    (b := fun p : ℝ × ℝ × Vel => p.1) measurable_fst hH
  have hm := hμ.comp (measurable_snd.snd :
    Measurable (fun p : ℝ × ℝ × Vel => p.2.2))
  have he : Measurable (fun p : ℝ × ℝ × Vel =>
      Real.exp (ν p.2.2 / ε * (0 - p.1))) :=
    (((hν.comp measurable_snd.snd).div_const ε).mul
      (measurable_const.sub measurable_fst)).exp
  exact (hm.add (he.mul (hm₀.sub hm))).add (hint.const_mul ε⁻¹)

private lemma slab_damped_regular {U : EulerState} {ε L : ℝ} {A F : SlabField}
    (hA : SlabRegular L A) (hF : SlabRegular L F) :
    SlabRegular L (slabDamped (localMaxwellian U) ε A F) := by
  let μ := localMaxwellian U
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  refine ⟨slab_damped_meas (A := A) (F := F) hμ hA.1 hF.1, ?_, ?_⟩
  · intro t x v
    have hs (s y : ℝ) : slabSource μ F s (y + L) v = slabSource μ F s y v := by
      have he : F s (y + L) = F s y := funext (hF.2.1 s y)
      unfold slabSource
      rw [he]
    change slabDamped μ ε A F t (x + L) v = slabDamped μ ε A F t x v
    have ha (y : ℝ) : A 0 (y + L) v = A 0 y v := hA.2.1 0 y v
    simp only [slabDamped, add_sub_right_comm x L, ha, hs]
  · intro t x
    have hμe := localMaxwellian_isTransverselyEven U
    constructor
    · obtain ⟨e, he⟩ := slab_flip_equiv 1 (fun v => by
        simpa only [zero_smul, sub_zero, flipV2] using norm_flipV2_sub_smul_e1 0 v)
      have he' (v : Vel) : e v = flipV2 v := he v
      intro v
      rw [← he']
      apply slab_damped_isometry e
      · intro u
        rw [he']
        rfl
      · intro u
        rw [he']
        exact hμe.1 u
      · intro s y u
        rw [he']
        exact (hA.2.2 s y).1 u
      · intro s y u
        rw [he']
        exact (hF.2.2 s y).1 u
    · obtain ⟨e, he⟩ := slab_flip_equiv 2 (fun v => by
        simpa only [zero_smul, sub_zero, flipV3] using norm_flipV3_sub_smul_e1 0 v)
      have he' (v : Vel) : e v = flipV3 v := he v
      intro v
      rw [← he']
      apply slab_damped_isometry e
      · intro u
        rw [he']
        rfl
      · intro u
        rw [he']
        exact hμe.2 u
      · intro s y u
        rw [he']
        exact (hA.2.2 s y).2 u
      · intro s y u
        rw [he']
        exact (hF.2.2 s y).2 u

private lemma slab_exp_mul_integrable {t : ℝ} {Y : ℝ → ℝ}
    (r : ℝ) (hi : IntegrableOn Y (Ioc 0 t)) :
    IntegrableOn (fun s => Real.exp (r * s) * Y s) (Ioc 0 t) := by
  have hc : Continuous (fun s : ℝ => Real.exp (r * s)) := by fun_prop
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) t) hc.continuousOn
  refine (hi.norm.const_mul B).mono'
    (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB s (Ioc_subset_Icc_self hs)) (norm_nonneg _)

private lemma slab_exp_primitive (r : ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∫ s in Ioc a b, r * Real.exp (r * s)) =
      Real.exp (r * b) - Real.exp (r * a) := by
  have hd (s : ℝ) : HasDerivAt (fun x => Real.exp (r * x))
      (r * Real.exp (r * s)) s := by
    simpa only [mul_one, mul_comm] using ((hasDerivAt_id' s).const_mul r).exp
  have hc : Continuous (fun s => r * Real.exp (r * s)) := by fun_prop
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
    (hc.intervalIntegrable _ _)

set_option maxHeartbeats 1200000 in
private lemma slab_triangular_integral {t : ℝ} {Y : ℝ → ℝ}
    (r : ℝ) (hi : IntegrableOn Y (Ioc 0 t)) :
    IntegrableOn (fun s => r * Real.exp (r * s) * ∫ u in Ioc 0 s, Y u)
      (Ioc 0 t) ∧
    (∫ s in Ioc 0 t, r * Real.exp (r * s) * ∫ u in Ioc 0 s, Y u) =
      ∫ u in Ioc 0 t, (Real.exp (r * t) - Real.exp (r * u)) * Y u := by
  classical
  let m := (volume : Measure ℝ).restrict (Ioc 0 t)
  let d := fun s : ℝ => r * Real.exp (r * s)
  let S := {p : ℝ × ℝ | p.2 ≤ p.1}
  let K := S.indicator (fun p : ℝ × ℝ => d p.1 * Y p.2)
  have hS : MeasurableSet S := measurableSet_le measurable_snd measurable_fst
  have hd : Continuous d := by unfold d; fun_prop
  have hdi : Integrable d m := hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hY : Integrable Y m := hi
  have hk : Integrable K (m.prod m) := (hdi.mul_prod hY).indicator hS
  have hmem : ∀ᵐ s ∂m, s ∈ Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hleft : (fun s => ∫ u, K (s, u) ∂m) =ᵐ[m]
      (fun s => d s * ∫ u in Ioc 0 s, Y u) := by
    filter_upwards [hmem] with s hs
    have hset : Iic s ∩ Ioc (0 : ℝ) t = Ioc 0 s := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioc]
      constructor
      · exact fun h => ⟨h.2.1, h.1⟩
      · exact fun h => ⟨h.2, h.1, h.2.trans hs.2⟩
    have he : (fun u => K (s, u)) = (Iic s).indicator (fun u => d s * Y u) := by
      funext u
      simp only [K, S, Set.indicator, mem_setOf_eq, mem_Iic]
    change (∫ u, K (s, u) ∂m) = _
    rw [he, integral_indicator measurableSet_Iic]
    dsimp only [m]
    rw [Measure.restrict_restrict measurableSet_Iic, hset, integral_const_mul]
  have hright : (fun u => ∫ s, K (s, u) ∂m) =ᵐ[m]
      (fun u => (Real.exp (r * t) - Real.exp (r * u)) * Y u) := by
    filter_upwards [hmem] with u hu
    have hset : Ici u ∩ Ioc (0 : ℝ) t = Icc u t := by
      ext s
      simp only [mem_inter_iff, mem_Ici, mem_Ioc, mem_Icc]
      constructor
      · exact fun h => ⟨h.1, h.2.2⟩
      · exact fun h => ⟨h.1, hu.1.trans_le h.1, h.2⟩
    have he : (fun s => K (s, u)) = (Ici u).indicator (fun s => d s * Y u) := by
      funext s
      simp only [K, S, Set.indicator, mem_setOf_eq, mem_Ici]
    change (∫ s, K (s, u) ∂m) = _
    rw [he, integral_indicator measurableSet_Ici]
    dsimp only [m]
    rw [Measure.restrict_restrict measurableSet_Ici, hset,
      integral_Icc_eq_integral_Ioc, integral_mul_const]
    exact congrArg (fun a => a * Y u) (slab_exp_primitive r hu.2)
  have hinner : Integrable (fun s => ∫ u, K (s, u) ∂m) m := by
    first
    | exact hk.integral_prod_left
    | exact hk.integral_prod_right
  refine ⟨hinner.congr hleft, ?_⟩
  exact (integral_congr_ae hleft.symm).trans
    ((integral_prod _ hk).symm.trans
      ((integral_prod_symm _ hk).trans (integral_congr_ae hright)))

private lemma slab_factor_identity {a t r : ℝ} {X Y : ℝ → ℝ}
    (ht : 0 ≤ t) (hi : IntegrableOn Y (Ioc 0 t))
    (hx : ∀ᵐ s ∂volume.restrict (Ioc 0 t), X s = a + ∫ u in Ioc 0 s, Y u) :
    Real.exp (r * t) * (a + ∫ s in Ioc 0 t, Y s) =
      a + ∫ s in Ioc 0 t, Real.exp (r * s) * (Y s + r * X s) := by
  obtain ⟨htri, hswap⟩ := slab_triangular_integral r hi
  have hE := slab_exp_mul_integrable r hi
  have hd : Continuous (fun s => r * Real.exp (r * s)) := by fun_prop
  have hdi : IntegrableOn (fun s => r * Real.exp (r * s)) (Ioc 0 t) :=
    hd.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have he : (∫ s in Ioc 0 t, Real.exp (r * s) * (Y s + r * X s)) =
      ∫ s in Ioc 0 t, Real.exp (r * s) * Y s +
        (r * Real.exp (r * s) * a +
          r * Real.exp (r * s) * ∫ u in Ioc 0 s, Y u) := by
    apply integral_congr_ae
    filter_upwards [hx] with s hs
    rw [hs]
    ring
  have hdiff :
      (∫ u in Ioc 0 t, (Real.exp (r * t) - Real.exp (r * u)) * Y u) =
        Real.exp (r * t) * (∫ u in Ioc 0 t, Y u) -
          ∫ u in Ioc 0 t, Real.exp (r * u) * Y u := by
    simp_rw [sub_mul]
    rw [integral_sub (hi.const_mul _) hE, integral_const_mul]
  have hcomb : IntegrableOn (fun s =>
      r * Real.exp (r * s) * a +
        r * Real.exp (r * s) * ∫ u in Ioc 0 s, Y u) (Ioc 0 t) :=
    (hdi.mul_const a).add htri
  rw [he, integral_add hE hcomb,
    integral_add (hdi.mul_const a) htri, integral_mul_const,
    slab_exp_primitive r ht, hswap, hdiff, mul_zero, Real.exp_zero]
  ring

private lemma slab_damped_scale (μ : Vel → ℝ) (ε : ℝ)
    (A F : SlabField) (t x : ℝ) (v : Vel) :
    Real.exp (collFreq μ v / ε * t) * (slabDamped μ ε A F t x v - μ v) =
      A 0 (x - t * v 0) v - μ v +
        ∫ s in Ioc 0 t, ε⁻¹ * (Real.exp (collFreq μ v / ε * s) *
          slabSource μ F s (x - (t - s) * v 0) v) := by
  let r := collFreq μ v / ε
  have he (s : ℝ) :
      Real.exp (r * t) * Real.exp (r * (s - t)) = Real.exp (r * s) := by
    rw [← Real.exp_add, show r * t + r * (s - t) = r * s by ring]
  let H := fun s => slabSource μ F s (x - (t - s) * v 0) v
  let a := A 0 (x - t * v 0) v - μ v
  change Real.exp (r * t) *
      (μ v + Real.exp (r * (0 - t)) * a +
        ε⁻¹ * (∫ s in Ioc 0 t, Real.exp (r * (s - t)) * H s) - μ v) =
    a + ∫ s in Ioc 0 t, ε⁻¹ * (Real.exp (r * s) * H s)
  have h₀ := he 0
  rw [mul_zero, Real.exp_zero] at h₀
  have hint :
      Real.exp (r * t) * (∫ s in Ioc 0 t, Real.exp (r * (s - t)) * H s) =
        ∫ s in Ioc 0 t, Real.exp (r * s) * H s := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    rw [← mul_assoc, he]
  rw [integral_const_mul ε⁻¹, ← hint]
  linear_combination a * h₀

private lemma slab_near_eq {w : ℝ → Vel → ℝ} {F G : SlabField} {T : ℝ}
    (hw : ∀ t v, 0 < w t v) (h : SlabNear T w F G 0) :
    ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, F t p.1 p.2 = G t p.1 p.2 := by
  intro t ht
  filter_upwards [h t ht] with p hp
  by_contra hne
  exact (not_lt_of_ge hp)
    (mul_pos (hw t p.2) (abs_pos.mpr (sub_ne_zero.mpr hne)))

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_damped_fixed {U : EulerState} {q ρ C T ε : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ)
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C)
    {A F : SlabField}
    (hA : Measurable (fun p : ℝ × ℝ × Vel => A p.1 p.2.1 p.2.2))
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F s p.1 p.2 - localMaxwellian U p.2| ≤ ρ)
    (hfix : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      F t p.1 p.2 = slabDamped (localMaxwellian U) ε A F t p.1 p.2) :
    IsSignedIntegralSolOn ε 0 T F ∧
      (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = A 0 p.1 p.2) := by
  let μ := localMaxwellian U
  let ν := collFreq μ
  let E := fun (v : Vel) (s : ℝ) => Real.exp (ν v / ε * s)
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have hν : Measurable ν := slab_freq_meas hμ
  have hS := slab_source_meas (F := F) hμ hF
  have hinit : ∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = A 0 p.1 p.2 := by
    filter_upwards [hfix 0 ⟨le_rfl, hT.le⟩] with p hp
    simpa [slabDamped] using hp
  refine ⟨?_, hinit⟩
  intro t ht
  let R := fun (s : ℝ) (p : ℝ × Vel) => p.1 - (t - s) * p.2 0
  let X := fun (p : ℝ × Vel) (s : ℝ) =>
    E p.2 s * (F s (R s p) p.2 - μ p.2)
  let Y := fun (p : ℝ × Vel) (s : ℝ) =>
    ε⁻¹ * (E p.2 s * slabSource μ F s (R s p) p.2)
  let a := fun p : ℝ × Vel => A 0 (p.1 - t * p.2 0) p.2 - μ p.2
  have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hR : Measurable (fun z : ℝ × ℝ × Vel => (z.1, R z.1 z.2, z.2.2)) :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd)
  have hE : Measurable (fun z : ℝ × ℝ × Vel => E z.2.2 z.1) :=
    (((hν.comp measurable_snd.snd).div_const ε).mul measurable_fst).exp
  have hX : Measurable (fun z : ℝ × ℝ × Vel => X z.2 z.1) :=
    hE.mul ((hF.comp hR).sub (hμ.comp measurable_snd.snd))
  have hY : Measurable (fun z : ℝ × ℝ × Vel => Y z.2 z.1) :=
    (hE.mul (hS.comp hR)).const_mul ε⁻¹
  have ha : Measurable a :=
    (hA.comp (measurable_const.prodMk (slab_shear t).measurable)).sub
      (hμ.comp measurable_snd)
  have hpath (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∀ᵐ p : ℝ × Vel, X p s = a p + ∫ u in Ioc 0 s, Y p u := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    filter_upwards [(slab_shear (t - s)).quasiMeasurePreserving.ae
      (hfix s hs')] with p hp
    have he₀ : R s p - s * p.2 0 = p.1 - t * p.2 0 := by
      dsimp only [R]
      ring
    have he (u : ℝ) : R s p - (s - u) * p.2 0 = R u p := by
      dsimp only [R]
      ring
    change F s (R s p) p.2 = slabDamped μ ε A F s (R s p) p.2 at hp
    change Real.exp (collFreq μ p.2 / ε * s) *
      (F s (R s p) p.2 - μ p.2) = _
    rw [hp, slab_damped_scale, he₀]
    simp_rw [he]
    <;> rfl
  have hall : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      X p s = a p + ∫ u in Ioc 0 s, Y p u := by
    apply slab_time_ae (P := fun z =>
      X z.2 z.1 = a z.2 + ∫ u in Ioc 0 z.1, Y z.2 u)
    · exact measurableSet_eq_fun hX
        ((ha.comp measurable_snd).add (slab_primitive_meas (H := Y) hY))
    · exact hpath
  have hmajor := slab_source_majorant (F := F) hρ hlip hF hb ht.2
  filter_upwards [hall, hpath t ⟨ht.1, le_rfl⟩, hmajor,
    (slab_shear t).quasiMeasurePreserving.ae hinit] with p hp hend hmaj hstart
  let H := fun s => slabSource μ F s (R s p) p.2
  have hHm : Measurable H := by
    have hmk : Measurable (fun s : ℝ => (s, R s p, p.2)) := by
      dsimp only [R]
      fun_prop
    exact slab_eval_meas (slabSource μ F) hS id
      (fun s => R s p) (fun _ => p.2) hmk
  have hHi : IntegrableOn H (Ioc 0 t) := by
    refine (integrable_const (μ := volume.restrict (Ioc 0 t))
      (((C + ν p.2 / 4) * ρ) / weightQ q U.bulkVel p.2)).mono'
        hHm.aestronglyMeasurable ?_
    simpa only [H, R, ν, μ, Real.norm_eq_abs] using hmaj
  have hYi : IntegrableOn (Y p) (Ioc 0 t) :=
    (slab_exp_mul_integrable (ν p.2 / ε) hHi).const_mul ε⁻¹
  have hxp : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      X p s = a p + ∫ u in Ioc 0 s, Y p u :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hp
  let r := ν p.2 / ε
  have hf := slab_factor_identity (r := -r) ht.1 hYi hxp
  rw [← hend] at hf
  have hcancel (s : ℝ) : Real.exp (-r * s) * E p.2 s = 1 := by
    change Real.exp (-r * s) * Real.exp (r * s) = 1
    rw [← Real.exp_add, show -r * s + r * s = 0 by ring, Real.exp_zero]
  have hxt : Real.exp (-r * t) * X p t = F t p.1 p.2 - μ p.2 := by
    dsimp only [X]
    rw [← mul_assoc, hcancel, one_mul]
    simp only [R, sub_self, zero_mul, sub_zero]
  let Q := fun s => boltzmannQ (F s (R s p)) (F s (R s p)) p.2
  have hlin (s : ℝ) :
      Real.exp (-r * s) * (Y p s + -r * X p s) = ε⁻¹ * Q s := by
    let z := F s (R s p) p.2 - μ p.2
    change Real.exp (-r * s) *
      (ε⁻¹ * (E p.2 s * (Q s + ν p.2 * z)) + -r * (E p.2 s * z)) = _
    calc
      _ = (Real.exp (-r * s) * E p.2 s) * (ε⁻¹ * Q s) := by
        dsimp only [r]
        ring
      _ = _ := by rw [hcancel, one_mul]
  rw [hxt] at hf
  simp_rw [hlin] at hf
  rw [integral_const_mul] at hf
  change F 0 (p.1 - t * p.2 0) p.2 = A 0 (p.1 - t * p.2 0) p.2 at hstart
  rw [sub_zero, hstart, intervalIntegral.integral_of_le ht.1]
  change F t p.1 p.2 = A 0 (p.1 - t * p.2 0) p.2 +
    ε⁻¹ * ∫ s in Ioc 0 t, Q s
  dsimp only [a] at hf
  linarith only [hf]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_forward {U : EulerState} (hU : U.IsPhysical)
    {q ρ C T ε : ℝ} (hρ : 0 < ρ)
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C)
    {F : SlabField}
    (hF : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hsol : IsSignedIntegralSolOn ε 0 T F)
    (hb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |F s p.1 p.2 - localMaxwellian U p.2| ≤ ρ) :
    ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      F t p.1 p.2 = slabDamped (localMaxwellian U) ε F F t p.1 p.2 := by
  let μ := localMaxwellian U
  let ν := collFreq μ
  let w := weightQ q U.bulkVel
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have hw : Measurable w := by unfold w weightQ; fun_prop
  have hν : Measurable ν := slab_freq_meas hμ
  have hνp (v : Vel) : 0 ≤ ν v :=
    mul_nonneg Real.pi_pos.le
      (integral_nonneg fun u => mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU u).le)
  obtain ⟨k, hkm, hk⟩ := slab_lip_control hρ (localMaxwellian_pos hU)
    hμ (slab_weight_pos q U.bulkVel) hw hνp hν
    (boltzmannQ_localMaxwellian_self U) hlip
  let Q := fun z : ℝ × ℝ × Vel =>
    boltzmannQ (F z.1 z.2.1) (F z.1 z.2.1) z.2.2
  have hQ : Measurable Q := slab_Q_meas hF
  intro t ht
  let R := fun (s : ℝ) (p : ℝ × Vel) => p.1 - (t - s) * p.2 0
  let X := fun (p : ℝ × Vel) (s : ℝ) => F s (R s p) p.2 - μ p.2
  let Y := fun (p : ℝ × Vel) (s : ℝ) => ε⁻¹ * Q (s, R s p, p.2)
  let a := fun p : ℝ × Vel => F 0 (p.1 - t * p.2 0) p.2 - μ p.2
  have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hR : Measurable (fun z : ℝ × ℝ × Vel => (z.1, R z.1 z.2, z.2.2)) :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd)
  have hX : Measurable (fun z : ℝ × ℝ × Vel => X z.2 z.1) :=
    (hF.comp hR).sub (hμ.comp measurable_snd.snd)
  have hY : Measurable (fun z : ℝ × ℝ × Vel => Y z.2 z.1) :=
    (hQ.comp hR).const_mul ε⁻¹
  have ha : Measurable a :=
    (hF.comp (measurable_const.prodMk (slab_shear t).measurable)).sub
      (hμ.comp measurable_snd)
  have hpath (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∀ᵐ p : ℝ × Vel, X p s = a p + ∫ u in Ioc 0 s, Y p u := by
    have hs' : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    filter_upwards [(slab_shear (t - s)).quasiMeasurePreserving.ae
      (hsol s hs')] with p hp
    have he₀ : R s p - s * p.2 0 = p.1 - t * p.2 0 := by
      dsimp only [R]
      ring
    have he (u : ℝ) : R s p - (s - u) * p.2 0 = R u p := by
      dsimp only [R]
      ring
    change F s (R s p) p.2 = F 0 (R s p - (s - 0) * p.2 0) p.2 +
      ε⁻¹ * ∫ u in (0 : ℝ)..s,
        boltzmannQ (F u (R s p - (s - u) * p.2 0))
          (F u (R s p - (s - u) * p.2 0)) p.2 at hp
    rw [sub_zero, he₀, intervalIntegral.integral_of_le hs.1] at hp
    simp_rw [he] at hp
    dsimp only [X, a, Y, Q]
    rw [hp, integral_const_mul]
    ring
  have hall : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 t),
      X p s = a p + ∫ u in Ioc 0 s, Y p u := by
    apply slab_time_ae (P := fun z =>
      X z.2 z.1 = a z.2 + ∫ u in Ioc 0 z.1, Y z.2 u)
    · exact measurableSet_eq_fun hX
        ((ha.comp measurable_snd).add (slab_primitive_meas (H := Y) hY))
    · exact hpath
  have hmajor : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      |Q (s, R s p, p.2)| ≤ k p.2 := by
    apply slab_along_bound (H := Q) (K := fun _ => k) hQ (hkm.comp measurable_snd)
    intro s hs
    exact (slab_control_slice (μ := μ) (w := w) (k := k) (ρ := ρ)
      (C := C) (F := F) hF hw hkm hk s (hb s ⟨hs.1, hs.2.trans ht.2⟩)).1
  filter_upwards [hall, hpath t ⟨ht.1, le_rfl⟩, hmajor] with p hp hend hmaj
  let H := fun s => Q (s, R s p, p.2)
  have hHm : Measurable H := by
    have hmk : Measurable (fun s : ℝ => (s, R s p, p.2)) := by
      dsimp only [R]
      fun_prop
    exact slab_pull_meas (f := Q) (g := fun s => (s, R s p, p.2)) hQ hmk
  have hi : IntegrableOn H (Ioc 0 t) := by
    refine (integrable_const (μ := volume.restrict (Ioc 0 t)) (k p.2)).mono'
      hHm.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs, H] using hmaj
  have hyi : IntegrableOn (Y p) (Ioc 0 t) := hi.const_mul ε⁻¹
  have hxp : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      X p s = a p + ∫ u in Ioc 0 s, Y p u :=
    ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hp
  let r := ν p.2 / ε
  have hf := slab_factor_identity (r := r) ht.1 hyi hxp
  rw [← hend] at hf
  have hxt : X p t = F t p.1 p.2 - μ p.2 := by
    simp only [X, R, sub_self, zero_mul, sub_zero]
  have hlin (s : ℝ) :
      Real.exp (r * s) * (Y p s + r * X p s) =
        ε⁻¹ * (Real.exp (r * s) * slabSource μ F s (R s p) p.2) := by
    dsimp only [Y, Q, X, r, ν, slabSource]
    ring
  rw [hxt] at hf
  simp_rw [hlin] at hf
  have hs := slab_damped_scale μ ε F F t p.1 p.2
  have he : Real.exp (r * t) * (F t p.1 p.2 - μ p.2) =
      Real.exp (r * t) * (slabDamped μ ε F F t p.1 p.2 - μ p.2) :=
    hf.trans hs.symm
  have hh := mul_left_cancel₀ (Real.exp_pos (r * t)).ne' he
  exact sub_left_injective hh

private noncomputable def slabPertSource (μ f : Vel → ℝ) (v : Vel) : ℝ :=
  boltzmannQ (fun z => μ z + f z) (fun z => μ z + f z) v + collFreq μ v * f v

private lemma slab_pert_source_eq (μ : Vel → ℝ) (g : SlabField) (s x : ℝ) (v : Vel) :
    slabSource μ (fun t y z => μ z + g t y z) s x v =
      slabPertSource μ (g s x) v := by
  simp only [slabSource, slabPertSource, add_sub_cancel_left]

private lemma slab_pert_meas {μ : Vel → ℝ} {g : SlabField}
    (hμ : Measurable μ)
    (hg : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2)) :
    Measurable (fun p : ℝ × ℝ × Vel => slabPertSource μ (g p.1 p.2.1) p.2.2) := by
  have h := slab_source_meas (F := fun s x v => μ v + g s x v)
    hμ ((hμ.comp measurable_snd.snd).add hg)
  simpa only [slab_pert_source_eq] using h

private lemma slab_pert_congr {μ f g : Vel → ℝ} (h : ∀ᵐ v : Vel, f v = g v) :
    ∀ᵐ v : Vel, slabPertSource μ f v = slabPertSource μ g v := by
  have he : ∀ᵐ v : Vel, μ v + f v = μ v + g v := by
    filter_upwards [h] with v hv
    rw [hv]
  filter_upwards [h, slab_Q_congr (f := fun v => μ v + f v)
    (g := fun v => μ v + g v) he] with v hv hq
  unfold slabPertSource
  rw [hq, hv]

private lemma slab_pert_lip {μ w : Vel → ℝ} {ρ C D : ℝ}
    (hm : Measurable μ) (hlip : SlabVelocityLip μ w (collFreq μ) ρ C)
    {f g : Vel → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ᵐ v : Vel, w v * |f v| ≤ ρ)
    (hgb : ∀ᵐ v : Vel, w v * |g v| ≤ ρ)
    (hD : 0 ≤ D) (hd : ∀ᵐ v : Vel, w v * |f v - g v| ≤ D) :
    ∀ᵐ v : Vel, w v * |slabPertSource μ f v - slabPertSource μ g v| ≤
      (C + collFreq μ v / 4) * D := by
  have hh := hlip (fun v => μ v + f v) (fun v => μ v + g v) D hD
    (hm.add hf) (hm.add hg)
    (by simpa only [add_sub_cancel_left] using hfb)
    (by simpa only [add_sub_cancel_left] using hgb)
    (by simpa only [add_sub_add_left_eq_sub] using hd)
  filter_upwards [hh] with v hv
  rw [add_sub_add_left_eq_sub] at hv
  unfold slabPertSource
  rw [add_sub_add_comm, ← mul_sub]
  exact hv

private lemma slab_center_increment {U : EulerState} (hU : U.IsPhysical)
    (h0 : U.bulkVel = 0) {q : ℝ}
    (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let μ := localMaxwellian U
    ∃ K > 0, ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
        SlabPt q A f → SlabPt q B g → ∀ v,
        weightQ0 q v * |slabPertSource μ (fun z => f z + g z) v -
          slabPertSource μ f v - slabPertSource μ g v| ≤
          K * (1 + collFreq μ v) * ((A + B) * B) := by
  dsimp only
  let μ := localMaxwellian U
  have hm : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have ht := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  obtain ⟨M, hM, hμ⟩ := slab_pt_mu hU h0 hq2
  obtain ⟨K, hK, hk⟩ := slab_freq_compare hq hM.le hm (localMaxwellian_pos hU) hμ
  refine ⟨8 * K, by positivity, ?_⟩
  intro A B hA hB f g hf hg hfb hgb v
  have hw (z : Vel) : 0 < weightQ0 q z := Real.exp_pos _
  let H := fun z => μ z + (f z + g z)
  let F := fun z => μ z + f z
  let G := fun z => μ z + g z
  have hH : Measurable H := hm.add (hf.add hg)
  have hF : Measurable F := hm.add hf
  have hG : Measurable G := hm.add hg
  have hHb : SlabPt q (A + B) (fun z => H z - μ z) := by
    intro z
    simp only [H, add_sub_cancel_left]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw z).le).trans
    rw [mul_add]
    exact add_le_add (hfb z) (hgb z)
  have hFb : SlabPt q (A + B) (fun z => F z - μ z) := by
    intro z
    simp only [F, add_sub_cancel_left]
    exact (hfb z).trans (le_add_of_nonneg_right hB)
  have hGb : SlabPt q (A + B) (fun z => G z - μ z) := by
    intro z
    simp only [G, add_sub_cancel_left]
    exact (hgb z).trans (le_add_of_nonneg_left hA)
  have hmb : SlabPt q (A + B) (fun z => μ z - μ z) := by
    intro z
    simp only [sub_self, abs_zero, mul_zero]
    exact add_nonneg hA hB
  have h₁ : (fun z => H z - F z) = g := by
    funext z
    dsimp only [H, F]
    ring
  have h₂ : (fun z => G z - μ z) = g := by
    funext z
    simp only [G, add_sub_cancel_left]
  have hd₁ : SlabPt q B (fun z => H z - F z) := by rw [h₁]; exact hgb
  have hd₂ : SlabPt q B (fun z => G z - μ z) := by rw [h₂]; exact hgb
  have hr₁ := slab_velocity_remainder (μ := μ) (f := H) (g := F)
    hq hM.le (add_nonneg hA hB) hB hm hH hF hμ hHb hFb hd₁ v
  have hr₂ := slab_velocity_remainder (μ := μ) (f := G) (g := μ)
    hq hM.le (add_nonneg hA hB) hB hm hG hm hμ hGb hmb hd₂ v
  rw [h₁, show H v - F v = g v from congrFun h₁ v] at hr₁
  rw [h₂, show G v - μ v = g v from congrFun h₂ v,
    show boltzmannQ μ μ v = 0 from boltzmannQ_localMaxwellian_self U v] at hr₂
  let X := boltzmannQ H H v - boltzmannQ F F v + collFreq μ v * g v -
    linearK μ g v
  let Y := boltzmannQ G G v - 0 + collFreq μ v * g v - linearK μ g v
  have he : slabPertSource μ (fun z => f z + g z) v -
      slabPertSource μ f v - slabPertSource μ g v = X - Y := by
    change boltzmannQ H H v + collFreq μ v * (f v + g v) -
      (boltzmannQ F F v + collFreq μ v * f v) -
      (boltzmannQ G G v + collFreq μ v * g v) = X - Y
    dsimp only [X, Y]
    ring
  change weightQ0 q v * |slabPertSource μ (fun z => f z + g z) v -
    slabPertSource μ f v - slabPertSource μ g v| ≤ _
  rw [he]
  apply (mul_le_mul_of_nonneg_left (abs_sub X Y) (hw v).le).trans
  rw [mul_add]
  apply (add_le_add hr₁ hr₂).trans
  have hh := mul_le_mul_of_nonneg_left (hk v)
    (show 0 ≤ 8 * (A + B) * B by positivity)
  change _ ≤ 8 * K * (1 + collFreq μ v) * ((A + B) * B)
  linarith only [hh]

private lemma slab_increment {U : EulerState} (hU : U.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp)) :
    let μ := localMaxwellian U
    let w := weightQ q U.bulkVel
    ∃ K > 0, ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
        (∀ v, w v * |f v| ≤ A) → (∀ v, w v * |g v| ≤ B) → ∀ v,
        w v * |slabPertSource μ (fun z => f z + g z) v -
          slabPertSource μ f v - slabPertSource μ g v| ≤
          K * (1 + collFreq μ v) * ((A + B) * B) := by
  dsimp only
  obtain ⟨V, hV, h0, ht, hμ⟩ := slab_rest_state hU
  obtain ⟨K, hK, hk⟩ := slab_center_increment hV h0
    (q := q) (by rwa [ht]) (by rwa [ht])
  refine ⟨K, hK, ?_⟩
  intro A B hA hB f g hf hg hfb hgb v
  let u := U.bulkVel
  have hfm : Measurable (velShift u f) := by unfold velShift; fun_prop
  have hgm : Measurable (velShift u g) := by unfold velShift; fun_prop
  have h₁ : SlabPt q A (velShift u f) := by
    intro z
    rw [← weightQ_velShift_eq q u]
    exact hfb (z + u • e1)
  have h₂ : SlabPt q B (velShift u g) := by
    intro z
    rw [← weightQ_velShift_eq q u]
    exact hgb (z + u • e1)
  have he (a : Vel → ℝ) (z : Vel) :
      slabPertSource (localMaxwellian V) (velShift u a) z =
        slabPertSource (localMaxwellian U) a (z + u • e1) := by
    rw [← hμ]
    change boltzmannQ (velShift u (fun y => localMaxwellian U y + a y))
      (velShift u (fun y => localMaxwellian U y + a y)) z +
      collFreq (velShift u (localMaxwellian U)) z * velShift u a z = _
    rw [boltzmannQ_velShift, collFreq_velShift]
    rfl
  have hh := hk hA hB hfm hgm h₁ h₂ (v - u • e1)
  change weightQ0 q (v - u • e1) *
    |slabPertSource (localMaxwellian V) (velShift u (fun z => f z + g z)) (v - u • e1) -
      slabPertSource (localMaxwellian V) (velShift u f) (v - u • e1) -
      slabPertSource (localMaxwellian V) (velShift u g) (v - u • e1)| ≤ _ at hh
  rw [he, he, he, ← weightQ_velShift_eq q u, sub_add_cancel, ← hμ,
    collFreq_velShift] at hh
  simpa only [u, sub_add_cancel] using hh

private lemma slab_image_product {κ γ Λ R T L ε t x : ℝ}
    (hκ : 0 < κ) (hΛ : 0 < Λ) (hL : 0 < L)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκL : 2 ≤ κ * L)
    (hgap : γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T))
    (ht : t ≤ T) {k : ℤ} (hk : k ≠ 0) :
    Real.exp (-(extConeWeight κ R Λ t x / ε)) *
      Real.exp (-(extConeWeight κ R Λ t (x - (k : ℝ) * L) / ε)) ≤
      Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) ^ 2 *
        (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
  let b := γ * T + κ / 4 * L + 1 / 2
  let n := k.natAbs - 1
  have hn : 1 ≤ k.natAbs := by omega
  have hcast : (n : ℝ) = |(k : ℝ)| - 1 := by
    dsimp only [n]
    rw [Nat.cast_sub hn, Nat.cast_one, slab_integer_abs]
  have hd : 2 * (L / 2 - R - Λ * T) + (n : ℝ) * L ≤
      max (|x| - R - Λ * t) 0 +
        max (|x - (k : ℝ) * L| - R - Λ * t) 0 := by
    rw [hcast]
    apply le_trans _ (add_le_add (le_max_left _ _) (le_max_left _ _))
    linarith only [slab_image_distance (x := x) hL k,
      mul_le_mul_of_nonneg_left ht hΛ.le]
  have he : 2 * b + (n : ℝ) * (κ * L) ≤
      extConeWeight κ R Λ t x + extConeWeight κ R Λ t (x - (k : ℝ) * L) := by
    dsimp only [b, extConeWeight]
    linarith only [hgap, mul_le_mul_of_nonneg_left hd hκ.le]
  calc
    _ ≤ Real.exp (-(b / ε)) ^ 2 * Real.exp (-(κ * L / ε)) ^ n := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      push_cast
      calc
        _ = -((extConeWeight κ R Λ t x +
            extConeWeight κ R Λ t (x - (k : ℝ) * L)) / ε) := by ring
        _ ≤ -((2 * b + (n : ℝ) * (κ * L)) / ε) :=
          neg_le_neg (div_le_div_of_nonneg_right he hε.le)
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (slab_exp_two hε hε1 hκL) n)
      (sq_nonneg _)

private lemma slab_image_mass {κ γ Λ R T L ε M t : ℝ}
    (hκ : 0 < κ) (hγ : 0 < γ) (hΛ : 0 < Λ) (hT : 0 < T) (hL : 0 < L)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hM : 0 ≤ M)
    (hκL : 2 ≤ κ * L)
    (hgap : γ * T + κ / 4 * L + 1 / 2 ≤ κ * (L / 2 - R - Λ * T))
    (ht : t ≤ T) (x : ℝ) :
    let a := fun k : ℤ => M *
      Real.exp (-(extConeWeight κ R Λ t (x - (k : ℝ) * L) / ε))
    let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
    ∃ j : ℤ, ∃ A : ℝ, HasSum a A ∧ A ≤ 4 * M ∧
      A * (A - a j) ≤ 12 * M ^ 2 * E ^ 2 := by
  dsimp only
  let a := fun k : ℤ => M *
    Real.exp (-(extConeWeight κ R Λ t (x - (k : ℝ) * L) / ε))
  let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  let j : ℤ := ⌊(x + L / 2) / L⌋
  let y := x - (j : ℝ) * L
  have hj₁ : (j : ℝ) * L ≤ x + L / 2 := (le_div_iff₀ hL).mp (Int.floor_le _)
  have hj₂ : x + L / 2 < ((j : ℝ) + 1) * L :=
    (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
  have hy : |y| ≤ L / 2 := by
    unfold y
    rw [abs_le]
    constructor <;> linarith
  let f := fun k : ℤ => a (k + j)
  have hf (k : ℤ) : f k =
      M * Real.exp (-(extConeWeight κ R Λ t (y - (k : ℝ) * L) / ε)) := by
    dsimp only [f, a, y]
    rw [Int.cast_add, show x - ((k : ℝ) + (j : ℝ)) * L =
      x - (j : ℝ) * L - (k : ℝ) * L by ring]
  have h0 : f 0 = a j := by simp [f]
  have hj : a j = M * Real.exp (-(extConeWeight κ R Λ t y / ε)) := rfl
  have ha (k : ℤ) : 0 ≤ a k := mul_nonneg hM (Real.exp_pos _).le
  have htail (k : ℤ) (hk : k ≠ 0) :
      1 * |f k| ≤ M * E * (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
    have hfk : 0 ≤ f k := ha (k + j)
    rw [one_mul, abs_of_nonneg hfk, hf, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (slab_image_decay hκ hΛ hL hε hε1 hκL hgap ht hy hk) hM
  obtain ⟨hs, hb⟩ := slab_sum_tail f zero_lt_one (mul_nonneg hM hE.le) htail
  let A := ∑' k : ℤ, a k
  have hsum : Summable a := by
    exact (Equiv.addRight j).summable_iff.mp hs
  have heq : (∑' k : ℤ, f k) = A := (Equiv.addRight j).tsum_eq a
  rw [heq, h0, one_mul] at hb
  have hjM : a j ≤ M := by
    rw [hj]
    apply mul_le_of_le_one_right hM
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hκ.le (le_max_right _ _)) hε.le)
  have hnon : 0 ≤ A - a j := sub_nonneg.mpr
    (hsum.le_tsum j (fun k _ => ha k))
  have hcross (k : ℤ) (hk : k ≠ 0) :
      a j * |f k| ≤ M ^ 2 * E ^ 2 * (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
    have hfk : 0 ≤ f k := ha (k + j)
    rw [abs_of_nonneg hfk, hf, hj, mul_mul_mul_comm, ← sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (slab_image_product (x := y) hκ hΛ hL hε hε1 hκL hgap ht hk)
      (sq_nonneg _)
  have hprod : a j * (A - a j) ≤ 3 * (M ^ 2 * E ^ 2) := by
    rcases (ha j).eq_or_lt with hz | hp
    · rw [← hz, zero_mul]
      positivity
    · have hh := (slab_sum_tail f hp (show 0 ≤ M ^ 2 * E ^ 2 by positivity) hcross).2
      rw [heq, h0, abs_of_nonneg hnon] at hh
      exact hh
  have hrest : A - a j ≤ 3 * (M * E) := (le_abs_self _).trans hb
  have hsq := pow_le_pow_left₀ hnon hrest 2
  refine ⟨j, A, hsum.hasSum, ?_, ?_⟩
  · linarith only [hjM, hrest, mul_le_of_le_one_right hM hE1]
  · nlinarith only [hsq, hprod]

private lemma slab_sum_bound {a f : ℤ → ℝ} {A w : ℝ}
    (hw : 0 < w) (ha : HasSum a A) (hn : ∀ k, 0 ≤ a k)
    (hf : ∀ k, w * |f k| ≤ a k) :
    Summable f ∧ ∀ s : Finset ℤ,
      w * |(∑' k : ℤ, f k) - ∑ k ∈ s, f k| ≤ A - ∑ k ∈ s, a k := by
  have hfin (s : Finset ℤ) :
      w * ∑ k ∈ s, |f k| ≤ ∑ k ∈ s, a k := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => hf k
  have hle (s : Finset ℤ) : ∑ k ∈ s, a k ≤ A := by
    rw [← ha.tsum_eq]
    exact ha.summable.sum_le_tsum s (fun k _ => hn k)
  have habs : Summable (fun k => |f k|) := by
    apply summable_of_sum_le (fun _ => abs_nonneg _) (c := A / w)
    intro s
    rw [le_div_iff₀ hw, mul_comm]
    exact (hfin s).trans (hle s)
  have hs := habs.of_abs
  refine ⟨hs, ?_⟩
  intro s
  have hl : Tendsto (fun r : Finset ℤ =>
      w * |(∑ k ∈ r, f k) - ∑ k ∈ s, f k|)
      atTop (𝓝 (w * |(∑' k : ℤ, f k) - ∑ k ∈ s, f k|)) :=
    (hs.hasSum.sub_const _).abs.const_mul w
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop s] with r hr
  have hef : (∑ k ∈ r, f k) - ∑ k ∈ s, f k = ∑ k ∈ r \ s, f k := by
    exact sub_eq_of_eq_add (Finset.sum_sdiff hr).symm
  have hea : (∑ k ∈ r \ s, a k) + ∑ k ∈ s, a k = ∑ k ∈ r, a k :=
    Finset.sum_sdiff hr
  rw [hef]
  apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw.le).trans
  apply (hfin _).trans
  linarith only [hea, hle r]

private lemma slab_finite_source_error {μ w : Vel → ℝ} {K : ℝ}
    (hw : ∀ v, 0 < w v) (hK : 0 < K)
    (hν : ∀ v, 0 ≤ collFreq μ v)
    (hinc : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
        (∀ v, w v * |f v| ≤ A) → (∀ v, w v * |g v| ≤ B) → ∀ v,
        w v * |slabPertSource μ (fun z => f z + g z) v -
          slabPertSource μ f v - slabPertSource μ g v| ≤
          K * (1 + collFreq μ v) * ((A + B) * B))
    {f : ℤ → Vel → ℝ} {a : ℤ → ℝ} {A : ℝ}
    (hm : ∀ k, Measurable (f k))
    (hb : ∀ k v, w v * |f k v| ≤ a k)
    (hn : ∀ k, 0 ≤ a k) (ha : HasSum a A)
    (j : ℤ) (s : Finset ℤ) (hj : j ∈ s) (v : Vel) :
    w v * |slabPertSource μ (fun z => ∑ k ∈ s, f k z) v -
      ∑ k ∈ s, slabPertSource μ (f k) v| ≤
      K * (1 + collFreq μ v) * (A * ((∑ k ∈ s, a k) - a j)) := by
  classical
  have hle (r : Finset ℤ) : ∑ k ∈ r, a k ≤ A := by
    rw [← ha.tsum_eq]
    exact ha.summable.sum_le_tsum r (fun k _ => hn k)
  have hcoeff : 0 ≤ K * (1 + collFreq μ v) :=
    mul_nonneg hK.le (add_nonneg zero_le_one (hν v))
  have hind (r : Finset ℤ) (hr : j ∉ r) :
      w v * |slabPertSource μ (fun z => ∑ k ∈ insert j r, f k z) v -
        ∑ k ∈ insert j r, slabPertSource μ (f k) v| ≤
        K * (1 + collFreq μ v) * (A * ((∑ k ∈ insert j r, a k) - a j)) := by
    induction r using Finset.induction_on with
    | empty => simp
    | @insert i r hi ih =>
      have hij : i ≠ j := by
        intro he
        exact hr (by simp [he])
      have hjr : j ∉ r := fun h => hr (Finset.mem_insert_of_mem h)
      have hir : i ∉ insert j r := by simp [hi, hij]
      have hprev := ih hjr
      let F := fun z => ∑ k ∈ insert j r, f k z
      let B := ∑ k ∈ insert j r, a k
      let D := ∑ k ∈ insert j r, slabPertSource μ (f k) v
      have hB : 0 ≤ B := Finset.sum_nonneg fun k _ => hn k
      have hBA : B + a i ≤ A := by
        have hh := hle (insert i (insert j r))
        rw [Finset.sum_insert hir, add_comm] at hh
        exact hh
      have hFm : Measurable F := by
        unfold F
        exact Finset.measurable_sum _ fun k _ => hm k
      have hFb (z : Vel) : w z * |F z| ≤ B := by
        apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw z).le).trans
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ => hb k z
      have hh := hinc hB (hn i) hFm (hm i) hFb (hb i) v
      have hstep := hh.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hBA (hn i)) hcoeff)
      have he : (fun z => ∑ k ∈ insert j (insert i r), f k z) =
          fun z => F z + f i z := by
        funext z
        rw [Finset.insert_comm, Finset.sum_insert hir, add_comm]
      rw [he, Finset.insert_comm, Finset.sum_insert hir, Finset.sum_insert hir]
      change w v * |slabPertSource μ (fun z => F z + f i z) v -
          (slabPertSource μ (f i) v + D)| ≤
        K * (1 + collFreq μ v) * (A * (a i + B - a j))
      have hsplit : slabPertSource μ (fun z => F z + f i z) v -
          (slabPertSource μ (f i) v + D) =
          (slabPertSource μ (fun z => F z + f i z) v -
            slabPertSource μ F v - slabPertSource μ (f i) v) +
          (slabPertSource μ F v - D) := by ring
      rw [hsplit]
      apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (hw v).le).trans
      rw [mul_add]
      change w v * |slabPertSource μ F v - D| ≤
        K * (1 + collFreq μ v) * (A * (B - a j)) at hprev
      exact (add_le_add hstep hprev).trans (le_of_eq (by ring))
  have hh := hind (s.erase j) (Finset.notMem_erase _ _)
  rwa [Finset.insert_erase hj] at hh

private def SlabIncrement (μ w : Vel → ℝ) (K : ℝ) : Prop :=
  ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
    ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
      (∀ v, w v * |f v| ≤ A) → (∀ v, w v * |g v| ≤ B) → ∀ v,
      w v * |slabPertSource μ (fun z => f z + g z) v -
        slabPertSource μ f v - slabPertSource μ g v| ≤
        K * (1 + collFreq μ v) * ((A + B) * B)

private def SlabSeriesOK (w D B z : ℝ) (f : ℤ → ℝ) : Prop :=
  (∀ r : Finset ℤ, w * ∑ k ∈ r, |f k| ≤ D) ∧
    w * |z - ∑' k : ℤ, f k| ≤ B

private lemma slab_series_meas {α : Type*} [MeasurableSpace α]
    {w D B z : α → ℝ} {f : ℤ → α → ℝ}
    (hw : Measurable w) (hD : Measurable D) (hB : Measurable B)
    (hz : Measurable z) (hf : ∀ k, Measurable (f k)) :
    MeasurableSet {p | SlabSeriesOK (w p) (D p) (B p) (z p) (fun k => f k p)} := by
  have h₁ : MeasurableSet {p | ∀ r : Finset ℤ,
      w p * ∑ k ∈ r, |f k p| ≤ D p} := by
    rw [setOf_forall]
    apply MeasurableSet.iInter
    intro r
    exact measurableSet_le
      (hw.mul (Finset.measurable_sum r fun k _ => (hf k).abs)) hD
  have ht : Measurable (fun p => ∑' k : ℤ, f k p) := Measurable.tsum hf
  exact h₁.inter (measurableSet_le (hw.mul (hz.sub ht).abs) hB)

private lemma slab_series_scalar {w D : ℝ} (hw : 0 < w) {f : ℤ → ℝ}
    (h : ∀ r : Finset ℤ, w * ∑ k ∈ r, |f k| ≤ D) :
    Summable (fun k => |f k|) ∧ (∑' k : ℤ, |f k|) ≤ D / w ∧
      |∑' k : ℤ, f k| ≤ D / w := by
  have hf (r : Finset ℤ) : ∑ k ∈ r, |f k| ≤ D / w := by
    rw [le_div_iff₀ hw, mul_comm]
    exact h r
  have hs : Summable (fun k => |f k|) :=
    summable_of_sum_le (fun _ => abs_nonneg _) hf
  have ht : Tendsto (fun r : Finset ℤ => ∑ k ∈ r, |f k|) atTop
      (𝓝 (∑' k : ℤ, |f k|)) := hs.hasSum
  have ht' : Tendsto (fun r : Finset ℤ => ∑ k ∈ r, f k) atTop
      (𝓝 (∑' k : ℤ, f k)) := hs.of_abs.hasSum
  refine ⟨hs, le_of_tendsto ht (Eventually.of_forall hf), ?_⟩
  exact le_of_tendsto ht'.abs (Eventually.of_forall fun r =>
    (Finset.abs_sum_le_sum_abs _ _).trans (hf r))

set_option maxHeartbeats 1200000 in
private lemma slab_finite_source_ae {μ w : Vel → ℝ} {K : ℝ}
    (hw : ∀ v, 0 < w v) (hwm : Measurable w)
    (hK : 0 < K) (hν : ∀ v, 0 ≤ collFreq μ v)
    (hinc : SlabIncrement μ w K)
    {f : ℤ → Vel → ℝ} {a : ℤ → ℝ} {A : ℝ}
    (hm : ∀ k, Measurable (f k))
    (hb : ∀ k, ∀ᵐ v : Vel, w v * |f k v| ≤ a k)
    (hn : ∀ k, 0 ≤ a k) (ha : HasSum a A)
    (j : ℤ) (r : Finset ℤ) (hj : j ∈ r) :
    ∀ᵐ v : Vel, w v * |slabPertSource μ (fun z => ∑ k ∈ r, f k z) v -
      ∑ k ∈ r, slabPertSource μ (f k) v| ≤
      K * (1 + collFreq μ v) * (A * ((∑ k ∈ r, a k) - a j)) := by
  classical
  let S := fun k : ℤ => {v : Vel | w v * |f k v| ≤ a k}
  let g := fun k : ℤ => (S k).indicator (f k)
  have hS (k : ℤ) : MeasurableSet (S k) :=
    measurableSet_le (hwm.mul (hm k).abs) measurable_const
  have hgm (k : ℤ) : Measurable (g k) := (hm k).indicator (hS k)
  have hgb (k : ℤ) (v : Vel) : w v * |g k v| ≤ a k := by
    by_cases hv : v ∈ S k
    · dsimp only [g]
      rw [Set.indicator_of_mem hv]
      exact hv
    · dsimp only [g]
      rw [Set.indicator_of_notMem hv, abs_zero, mul_zero]
      exact hn k
  have he (k : ℤ) : ∀ᵐ v : Vel, f k v = g k v := by
    filter_upwards [hb k] with v hv
    exact (Set.indicator_of_mem (show v ∈ S k from hv) (f k)).symm
  have hall : ∀ᵐ v : Vel, ∀ k, f k v = g k v := ae_all_iff.mpr he
  have hsum : ∀ᵐ v : Vel, (∑ k ∈ r, f k v) = ∑ k ∈ r, g k v := by
    filter_upwards [hall] with v hv
    exact Finset.sum_congr rfl fun k _ => hv k
  have ht : ∀ᵐ v : Vel, ∀ k,
      slabPertSource μ (f k) v = slabPertSource μ (g k) v :=
    ae_all_iff.mpr fun k => slab_pert_congr (μ := μ) (he k)
  have hr := slab_pert_congr (μ := μ)
    (f := fun v => ∑ k ∈ r, f k v) (g := fun v => ∑ k ∈ r, g k v) hsum
  filter_upwards [ht, hr] with v hv hv'
  rw [hv', Finset.sum_congr rfl (fun k (_ : k ∈ r) => hv k)]
  exact slab_finite_source_error hw hK hν hinc hgm hgb hn ha j r hj v

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private lemma slab_velocity_series {μ w : Vel → ℝ} {ρ C K B : ℝ}
    (hμ : Measurable μ) (hw : ∀ v, 0 < w v) (hwm : Measurable w)
    (hρ : 0 < ρ) (hC : 0 < C) (hK : 0 < K)
    (hν : ∀ v, 0 ≤ collFreq μ v)
    (hzero : ∀ v, boltzmannQ μ μ v = 0)
    (hlip : SlabVelocityLip μ w (collFreq μ) ρ C)
    (hinc : SlabIncrement μ w K)
    {f : ℤ → Vel → ℝ} {a : ℤ → ℝ} {A : ℝ}
    (hm : ∀ k, Measurable (f k))
    (hb : ∀ k, ∀ᵐ v : Vel, w v * |f k v| ≤ a k)
    (hn : ∀ k, 0 ≤ a k) (ha : HasSum a A)
    (hA : A ≤ ρ) (j : ℤ) (hj : A * (A - a j) ≤ B) :
    ∀ᵐ v : Vel, SlabSeriesOK (w v) ((C + collFreq μ v / 4) * ρ)
      (K * (1 + collFreq μ v) * B)
      (slabPertSource μ (fun z => ∑' k : ℤ, f k z) v)
      (fun k => slabPertSource μ (f k) v) := by
  classical
  let S := slabPertSource μ
  let F := fun v => ∑' k : ℤ, f k v
  let G := fun (r : Finset ℤ) v => ∑ k ∈ r, f k v
  let d := fun v => C + collFreq μ v / 4
  let b := fun v => K * (1 + collFreq μ v)
  have hd (v : Vel) : 0 ≤ d v :=
    add_nonneg hC.le (div_nonneg (hν v) (by norm_num))
  have hbp (v : Vel) : 0 ≤ b v :=
    mul_nonneg hK.le (add_nonneg zero_le_one (hν v))
  have hle (r : Finset ℤ) : ∑ k ∈ r, a k ≤ A := by
    rw [← ha.tsum_eq]
    exact ha.summable.sum_le_tsum r (fun k _ => hn k)
  have hka (k : ℤ) : a k ≤ ρ := by
    have h := hle {k}
    simpa only [Finset.sum_singleton] using h.trans hA
  have hAp : 0 ≤ A := by simpa using hle ∅
  have hfm : Measurable F := Measurable.tsum hm
  have hgm (r : Finset ℤ) : Measurable (G r) :=
    Finset.measurable_sum r fun k _ => hm k
  have hall : ∀ᵐ v : Vel, ∀ k, w v * |f k v| ≤ a k :=
    ae_all_iff.mpr hb
  have htail (r : Finset ℤ) :
      ∀ᵐ v : Vel, w v * |F v - G r v| ≤ A - ∑ k ∈ r, a k := by
    filter_upwards [hall] with v hv
    exact (slab_sum_bound (f := fun k => f k v) (hw v) ha hn hv).2 r
  have hfb : ∀ᵐ v : Vel, w v * |F v| ≤ ρ := by
    filter_upwards [htail ∅] with v hv
    simp only [G, Finset.sum_empty, sub_zero] at hv
    exact hv.trans hA
  have hgb (r : Finset ℤ) : ∀ᵐ v : Vel, w v * |G r v| ≤ ρ := by
    filter_upwards [hall] with v hv
    apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hw v).le).trans
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ => hv k).trans ((hle r).trans hA)
  have hz (v : Vel) : S (fun _ => 0) v = 0 := by
    simp only [S, slabPertSource, add_zero, hzero, mul_zero]
  have hterm (k : ℤ) : ∀ᵐ v : Vel, w v * |S (f k) v| ≤ d v * a k := by
    have h₁ : ∀ᵐ v : Vel, w v * |f k v| ≤ ρ := by
      filter_upwards [hb k] with v hv
      exact hv.trans (hka k)
    have h₂ : ∀ᵐ v : Vel, w v * |(0 : ℝ)| ≤ ρ :=
      Eventually.of_forall fun v => by simp [hρ.le]
    have h₃ : ∀ᵐ v : Vel, w v * |f k v - 0| ≤ a k := by
      simpa only [sub_zero] using hb k
    have hh := slab_pert_lip (f := f k) (g := fun _ => 0)
      hμ hlip (hm k) measurable_const h₁ h₂ (hn k) h₃
    filter_upwards [hh] with v hv
    change w v * |S (f k) v - S (fun _ => 0) v| ≤ d v * a k at hv
    rwa [hz, sub_zero] at hv
  have hterms : ∀ᵐ v : Vel, ∀ k, w v * |S (f k) v| ≤ d v * a k :=
    ae_all_iff.mpr hterm
  have hdiff (r : Finset ℤ) :
      ∀ᵐ v : Vel, w v * |S F v - S (G r) v| ≤ d v * (A - ∑ k ∈ r, a k) :=
    slab_pert_lip hμ hlip hfm (hgm r) hfb (hgb r)
      (sub_nonneg.mpr (hle r)) (htail r)
  have hdiffs : ∀ᵐ v : Vel, ∀ r : Finset ℤ,
      w v * |S F v - S (G r) v| ≤ d v * (A - ∑ k ∈ r, a k) :=
    ae_all_iff.mpr hdiff
  have herrors : ∀ᵐ v : Vel, ∀ r : Finset ℤ, j ∈ r →
      w v * |S (G r) v - ∑ k ∈ r, S (f k) v| ≤
        b v * (A * ((∑ k ∈ r, a k) - a j)) := by
    apply ae_all_iff.mpr
    intro r
    by_cases hr : j ∈ r
    · filter_upwards [slab_finite_source_ae hw hwm hK hν hinc hm hb hn ha j r hr]
        with v hv
      exact fun _ => hv
    · exact Eventually.of_forall fun _ h => (hr h).elim
  filter_upwards [hterms, hdiffs, herrors] with v hv hdiffv herr
  let z := fun k => S (f k) v
  have hfin (r : Finset ℤ) : w v * ∑ k ∈ r, |z k| ≤ d v * ρ := by
    rw [Finset.mul_sum]
    apply (Finset.sum_le_sum (s := r) (fun k _ => hv k)).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hle r).trans hA) (hd v)
  refine ⟨hfin, ?_⟩
  have hs : Summable z := (slab_series_scalar (hw v) hfin).1.of_abs
  have ht : Tendsto (fun r : Finset ℤ => ∑ k ∈ r, z k) atTop
      (𝓝 (∑' k : ℤ, z k)) := hs.hasSum
  have hat : Tendsto (fun r : Finset ℤ => ∑ k ∈ r, a k) atTop (𝓝 A) := ha
  have hl : Tendsto (fun r : Finset ℤ => w v * |S F v - ∑ k ∈ r, z k|)
      atTop (𝓝 (w v * |S F v - ∑' k : ℤ, z k|)) :=
    (tendsto_const_nhds.sub ht).abs.const_mul _
  have hr : Tendsto (fun r : Finset ℤ =>
      d v * (A - ∑ k ∈ r, a k) + b v * B) atTop (𝓝 (b v * B)) := by
    simpa using ((tendsto_const_nhds (x := A)).sub hat).const_mul (d v)
      |>.add_const (b v * B)
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [eventually_ge_atTop ({j} : Finset ℤ)] with r hr'
  have hjr : j ∈ r := hr' (by simp)
  have hrest : A * ((∑ k ∈ r, a k) - a j) ≤ B :=
    (mul_le_mul_of_nonneg_left (sub_le_sub (hle r) (le_refl (a j))) hAp).trans hj
  apply (slab_weight_triangle (b := S (G r) v) (hw v).le).trans
  exact add_le_add (hdiffv r)
    ((herr r hjr).trans (mul_le_mul_of_nonneg_left hrest (hbp v)))

private lemma slab_series_path {t : ℝ}
    {w D B : Vel → ℝ} {Z : SlabField} {H : ℤ → SlabField}
    (hw : Measurable w) (hD : Measurable D) (hB : Measurable B)
    (hZ : Measurable (fun z : ℝ × ℝ × Vel => Z z.1 z.2.1 z.2.2))
    (hH : ∀ k, Measurable (fun z : ℝ × ℝ × Vel => H k z.1 z.2.1 z.2.2))
    (h : ∀ s ∈ Icc 0 t, ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
      SlabSeriesOK (w v) (D v) (B v) (Z s x v) (fun k => H k s x v)) :
    ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      SlabSeriesOK (w p.2) (D p.2) (B p.2)
        (Z s (p.1 - (t - s) * p.2 0) p.2)
        (fun k => H k s (p.1 - (t - s) * p.2 0) p.2) := by
  let P := fun z : ℝ × ℝ × Vel =>
    SlabSeriesOK (w z.2.2) (D z.2.2) (B z.2.2)
      (Z z.1 z.2.1 z.2.2) (fun k => H k z.1 z.2.1 z.2.2)
  have hP : MeasurableSet {z | P z} :=
    slab_series_meas (hw.comp measurable_snd.snd) (hD.comp measurable_snd.snd)
      (hB.comp measurable_snd.snd) hZ hH
  have hslice (s : ℝ) (hs : s ∈ Icc 0 t) :
      ∀ᵐ p : ℝ × Vel, P (s, p) := by
    apply slab_ae_product (m := (volume : Measure ℝ)) (n := (volume : Measure Vel))
    · exact hP.preimage (measurable_const.prodMk measurable_id)
    · exact h s hs
  let R := fun z : ℝ × ℝ × Vel =>
    (z.1, z.2.1 - (t - z.1) * z.2.2 0, z.2.2)
  have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
    slab_coord_meas.comp measurable_snd.snd
  have hR : Measurable R :=
    measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd)
  have hh : ∀ᵐ p : ℝ × Vel, ∀ᵐ s ∂volume.restrict (Icc 0 t), P (R (s, p)) := by
    apply slab_time_ae (P := fun z => P (R z)) (hP.preimage hR)
    intro s hs
    exact (slab_shear (t - s)).quasiMeasurePreserving.ae (hslice s hs)
  filter_upwards [hh] with p hp
  exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hp

private lemma slab_series_coefficient {C K M a T κ L ε s : ℝ}
    (hC : 0 < C) (hK : 0 < K) (ha : 0 ≤ a) (hε : 0 < ε) (hs : 0 ≤ s) :
    let γ := 4 * C
    let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
    K * (1 + a) * (12 * M ^ 2 * E ^ 2) ≤
      (C + a / 4) * (slabRadius (48 * K * (1 + γ⁻¹)) M γ T κ L ε /
        Real.exp (γ * (T - s) / ε)) := by
  let γ := 4 * C
  let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
  let W := Real.exp (γ * (T - s) / ε)
  let V := Real.exp (-((γ * T + 2 * (κ / 4) * L + 1) / ε))
  have hγ : 0 < γ := by unfold γ; positivity
  have hW : 0 < W := Real.exp_pos _
  have hV : 0 < V := Real.exp_pos _
  have hE : E ^ 2 * W ≤ V := by
    dsimp only [E, W, V]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh : 0 ≤ γ * s / ε := div_nonneg (mul_nonneg hγ.le hs) hε.le
    have he :
        2 * -((γ * T + κ / 4 * L + 1 / 2) / ε) + γ * (T - s) / ε =
          -((γ * T + 2 * (κ / 4) * L + 1) / ε) - γ * s / ε := by ring
    rw [he]
    exact sub_le_self _ hh
  have hcoeff : 1 + a ≤ (4 * C + a) * (1 + γ⁻¹) := by
    change 1 + a ≤ (γ + a) * (1 + γ⁻¹)
    rw [add_mul, mul_add, mul_inv_cancel₀ hγ.ne', mul_one, mul_add, mul_one]
    linarith [mul_nonneg ha (inv_nonneg.mpr hγ.le)]
  change K * (1 + a) * (12 * M ^ 2 * E ^ 2) ≤
    (C + a / 4) * (48 * K * (1 + γ⁻¹) * M ^ 2 * V / W)
  rw [← mul_div_assoc, le_div_iff₀ hW]
  calc
    _ = 12 * K * M ^ 2 * ((1 + a) * (E ^ 2 * W)) := by ring
    _ ≤ 12 * K * M ^ 2 * (((4 * C + a) * (1 + γ⁻¹)) * V) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul hcoeff hE (by positivity) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1200000 in
private lemma slab_series_integral {w D B a ε t : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hε : 0 < ε)
    {f : ℤ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      SlabSeriesOK w D B (g s) (fun k => f k s)) :
    let E := fun s => Real.exp (a / ε * (s - t))
    let F := fun s => ∑' k : ℤ, f k s
    IntegrableOn (fun s => E s * F s) (Ioc 0 t) ∧
    IntegrableOn (fun s => E s * g s) (Ioc 0 t) ∧
    HasSum (fun k => ∫ s in Ioc 0 t, E s * f k s)
      (∫ s in Ioc 0 t, E s * F s) := by
  let m := (volume : Measure ℝ).restrict (Ioc 0 t)
  let E := fun s => Real.exp (a / ε * (s - t))
  let F := fun s => ∑' k : ℤ, f k s
  have hE : Measurable E := by unfold E; fun_prop
  have hF : Measurable F := Measurable.tsum hf
  have hall : ∀ᵐ s ∂m, Summable (fun k => |f k s|) ∧
      (∑' k : ℤ, |f k s|) ≤ D / w ∧ |F s| ≤ D / w := by
    filter_upwards [hb] with s hs
    exact slab_series_scalar hw hs.1
  have hFb : ∀ᵐ s ∂m, |F s| ≤ D / w := by
    filter_upwards [hall] with s hs
    exact hs.2.2
  have hgb : ∀ᵐ s ∂m, |g s| ≤ B / w + D / w := by
    filter_upwards [hb, hFb] with s hs hfs
    have hd : |g s - F s| ≤ B / w := by
      rw [le_div_iff₀ hw, mul_comm]
      exact hs.2
    have h := abs_add_le (g s - F s) (F s)
    rw [sub_add_cancel] at h
    exact h.trans (add_le_add hd hfs)
  refine ⟨slab_damped_int ha hε hF hFb, slab_damped_int ha hε hg hgb, ?_⟩
  have hsummeas : Measurable (fun s => ∑' k : ℤ, |f k s|) :=
    Measurable.tsum fun k => (hf k).abs
  have hsumint : Integrable (fun s => ∑' k : ℤ, |f k s|) m := by
    refine (integrable_const (μ := m) (D / w)).mono'
      hsummeas.aestronglyMeasurable ?_
    filter_upwards [hall] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (tsum_nonneg fun _ => abs_nonneg _)]
    exact hs.2.1
  apply hasSum_integral_of_dominated_convergence
    (μ := m) (F := fun k s => E s * f k s) (f := fun s => E s * F s)
    (fun k s => |f k s|)
  · intro k
    exact (hE.mul (hf k)).aestronglyMeasurable
  · intro k
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < E s from Real.exp_pos _)]
    apply mul_le_of_le_one_left (abs_nonneg _)
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos (div_nonneg ha hε.le) (sub_nonpos.mpr hs.2))
  · filter_upwards [hall] with s hs
    exact hs.1
  · exact hsumint
  · filter_upwards [hall] with s hs
    exact hs.1.of_abs.hasSum.mul_left (E s)

set_option maxHeartbeats 1200000 in
private lemma slab_series_compare {w D C K M a ε t T κ L : ℝ}
    (hw : 0 < w) (ha : 0 ≤ a) (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (ht : 0 ≤ t)
    {f : ℤ → ℝ → ℝ} {g : ℝ → ℝ} {u d : ℤ → ℝ}
    (hf : ∀ k, Measurable (f k)) (hg : Measurable g)
    (hd : Summable d)
    (he : ∀ k, u k = Real.exp (a / ε * (0 - t)) * d k +
      ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (a / ε * (s - t)) * f k s)
    (hb : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      SlabSeriesOK w D
        (K * (1 + a) * (12 * M ^ 2 *
          Real.exp (-((4 * C * T + κ / 4 * L + 1 / 2) / ε)) ^ 2))
        (g s) (fun k => f k s)) :
    let γ := 4 * C
    Real.exp (γ * (T - t) / ε) * w *
      |(∑' k : ℤ, u k) -
        (Real.exp (a / ε * (0 - t)) * (∑' k : ℤ, d k) +
          ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (a / ε * (s - t)) * g s)| ≤
      slabRadius (48 * K * (1 + γ⁻¹)) M γ T κ L ε := by
  let γ := 4 * C
  let ξ := slabRadius (48 * K * (1 + γ⁻¹)) M γ T κ L ε
  let F := fun s => ∑' k : ℤ, f k s
  let E := fun s => Real.exp (a / ε * (s - t))
  have hγ : 0 < γ := by unfold γ; positivity
  have hξ : 0 ≤ ξ := by unfold ξ slabRadius; positivity
  obtain ⟨hiF, hig, hsum⟩ := slab_series_integral hw ha hε hf hg hb
  have hu : (∑' k : ℤ, u k) =
      E 0 * (∑' k : ℤ, d k) + ε⁻¹ * ∫ s in Ioc 0 t, E s * F s := by
    have hh := (hd.hasSum.mul_left (E 0)).add (hsum.mul_left ε⁻¹)
    refine Eq.trans (tsum_congr he) ?_
    exact hh.tsum_eq
  have hforce : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      w * |F s - g s| ≤ (C + a / 4) * (ξ / Real.exp (γ * (T - s) / ε)) := by
    filter_upwards [hb, ae_restrict_mem measurableSet_Ioc] with s hs hs'
    rw [abs_sub_comm]
    exact hs.2.trans (slab_series_coefficient hC hK ha hε hs'.1.le)
  have hdiff := slab_damped_difference (T := T) (f := F) (g := g)
    ha hC (show γ = 4 * C from rfl) hε ht hw hξ hiF hig hforce
  change Real.exp (γ * (T - t) / ε) * w *
    |(∑' k : ℤ, u k) - (E 0 * (∑' k : ℤ, d k) +
      ε⁻¹ * ∫ s in Ioc 0 t, E s * g s)| ≤ ξ
  rw [hu, add_sub_add_left_eq_sub]
  exact hdiff.trans (by linarith only [hξ])

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
private lemma slab_seed_series {U : EulerState} (hU : U.IsPhysical)
    {q ρ C K ε T M κ R Λ L : ℝ}
    (hρ : 0 < ρ) (hC : 0 < C) (hK : 0 < K)
    (hε : 0 < ε) (hT : 0 < T) (hM : 0 ≤ M) (hMρ : 4 * M ≤ ρ)
    {g : SlabField}
    (hμ : Measurable (localMaxwellian U))
    (hgm : Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2))
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C)
    (hinc : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      ∀ {f g : Vel → ℝ}, Measurable f → Measurable g →
        (∀ v, weightQ q U.bulkVel v * |f v| ≤ A) →
        (∀ v, weightQ q U.bulkVel v * |g v| ≤ B) → ∀ v,
        weightQ q U.bulkVel v *
          |slabPertSource (localMaxwellian U) (fun z => f z + g z) v -
            slabPertSource (localMaxwellian U) f v -
            slabPertSource (localMaxwellian U) g v| ≤
          K * (1 + collFreq (localMaxwellian U) v) * ((A + B) * B))
    (hmass : ∀ s ∈ Icc 0 T, ∀ x : ℝ,
      let a := fun k : ℤ => M *
        Real.exp (-(extConeWeight κ R Λ s (x - (k : ℝ) * L) / ε))
      let E := Real.exp (-((4 * C * T + κ / 4 * L + 1 / 2) / ε))
      ∃ j : ℤ, ∃ A : ℝ, HasSum a A ∧ A ≤ 4 * M ∧
        A * (A - a j) ≤ 12 * M ^ 2 * E ^ 2)
    (hgb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q U.bulkVel p.2 * |g s p.1 p.2| ≤
        M * Real.exp (-(extConeWeight κ R Λ s p.1 / ε)))
    (hforward : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      localMaxwellian U p.2 + g t p.1 p.2 =
        slabDamped (localMaxwellian U) ε
          (fun s x v => localMaxwellian U v + g s x v)
          (fun s x v => localMaxwellian U v + g s x v) t p.1 p.2)
    (hsum : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      Summable (fun k : ℤ => g s (p.1 - (k : ℝ) * L) p.2)) :
    let μ := localMaxwellian U
    let γ := 4 * C
    let A : SlabField := fun t x v => μ v + periodizedSum L g t x v
    SlabNear T (slabWeight q U.bulkVel γ T ε) A
      (slabDamped μ ε A A)
      (slabRadius (48 * K * (1 + γ⁻¹)) M γ T κ L ε) := by
  dsimp only
  let μ := localMaxwellian U
  let w := weightQ q U.bulkVel
  let ν := collFreq μ
  let γ := 4 * C
  let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
  let B := 12 * M ^ 2 * E ^ 2
  let D := fun v => (C + ν v / 4) * ρ
  let J := fun v => K * (1 + ν v) * B
  let F : SlabField := fun s x v => μ v + g s x v
  let A : SlabField := fun s x v => μ v + periodizedSum L g s x v
  let H : ℤ → SlabField := fun k s x v =>
    slabPertSource μ (g s (x - (k : ℝ) * L)) v
  let Z : SlabField := fun s x v => slabPertSource μ (periodizedSum L g s x) v
  have hw (v : Vel) : 0 < w v := slab_weight_pos _ _ _
  have hwm : Measurable w := by unfold w weightQ; fun_prop
  have hνm : Measurable ν := slab_freq_meas hμ
  have hν (v : Vel) : 0 ≤ ν v :=
    mul_nonneg Real.pi_pos.le
      (integral_nonneg fun u => mul_nonneg (norm_nonneg _) (localMaxwellian_pos hU u).le)
  have hDm : Measurable D := by unfold D; fun_prop
  have hJm : Measurable J := by unfold J; fun_prop
  have hpm : Measurable (fun z : ℝ × ℝ × Vel =>
      periodizedSum L g z.1 z.2.1 z.2.2) := by
    unfold periodizedSum
    apply Measurable.tsum
    intro k
    exact slab_eval_meas g hgm Prod.fst
      (fun z : ℝ × ℝ × Vel => z.2.1 - (k : ℝ) * L)
      (fun z => z.2.2)
      (measurable_fst.prodMk
        ((measurable_snd.fst.sub measurable_const).prodMk measurable_snd.snd))
  have hZm : Measurable (fun z : ℝ × ℝ × Vel => Z z.1 z.2.1 z.2.2) :=
    slab_pert_meas (g := periodizedSum L g) hμ hpm
  have hHm (k : ℤ) :
      Measurable (fun z : ℝ × ℝ × Vel => H k z.1 z.2.1 z.2.2) := by
    let gk : SlabField := fun s x v => g s (x - (k : ℝ) * L) v
    have hgm' : Measurable (fun z : ℝ × ℝ × Vel => gk z.1 z.2.1 z.2.2) :=
      slab_eval_meas g hgm Prod.fst
        (fun z : ℝ × ℝ × Vel => z.2.1 - (k : ℝ) * L)
        (fun z => z.2.2)
        (measurable_fst.prodMk
          ((measurable_snd.fst.sub measurable_const).prodMk measurable_snd.snd))
    exact slab_pert_meas (g := gk) hμ hgm'
  have hslice (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∀ᵐ x : ℝ, ∀ᵐ v : Vel,
        SlabSeriesOK (w v) (D v) (J v) (Z s x v) (fun k => H k s x v) := by
    have hshift : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Vel)),
        ∀ k : ℤ, w p.2 * |g s (p.1 - (k : ℝ) * L) p.2| ≤
          M * Real.exp (-(extConeWeight κ R Λ s (p.1 - (k : ℝ) * L) / ε)) :=
      slab_all_shifts (hgb s hs) L
    filter_upwards [Measure.ae_ae_of_ae_prod hshift] with x hx
    let a := fun k : ℤ =>
      M * Real.exp (-(extConeWeight κ R Λ s (x - (k : ℝ) * L) / ε))
    let f := fun k : ℤ => g s (x - (k : ℝ) * L)
    obtain ⟨j, N, ha, hN, hj⟩ := hmass s hs x
    have hn (k : ℤ) : 0 ≤ a k := mul_nonneg hM (Real.exp_pos _).le
    have hfm (k : ℤ) : Measurable (f k) :=
      slab_eval_meas g hgm (fun _ => s) (fun _ => x - (k : ℝ) * L) id
        (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    have hfb (k : ℤ) : ∀ᵐ v : Vel, w v * |f k v| ≤ a k := by
      filter_upwards [hx] with v hv
      exact hv k
    exact slab_velocity_series (μ := μ) (w := w) (B := B)
      hμ hw hwm hρ hC hK hν (boltzmannQ_localMaxwellian_self U)
      hlip hinc hfm hfb hn ha (hN.trans hMρ) j hj
  intro t ht
  have hpath := slab_series_path (t := t) (w := w) (D := D) (B := J)
    (Z := Z) (H := H) hwm hDm hJm hZm hHm
    (fun s hs => hslice s ⟨hs.1, hs.2.trans ht.2⟩)
  have hstart := (slab_shear t).quasiMeasurePreserving.ae
    (hsum 0 ⟨le_rfl, hT.le⟩)
  have hshift := slab_all_shifts (hforward t ht) L
  filter_upwards [hpath, hstart, hshift] with p hp hinit he
  let X := fun s : ℝ => p.1 - (t - s) * p.2 0
  let f := fun (k : ℤ) (s : ℝ) => H k s (X s) p.2
  let z := fun s : ℝ => Z s (X s) p.2
  let u := fun k : ℤ => g t (p.1 - (k : ℝ) * L) p.2
  let d := fun k : ℤ => g 0 (p.1 - t * p.2 0 - (k : ℝ) * L) p.2
  have hmk : Measurable (fun s : ℝ => (s, X s, p.2)) := by
    unfold X
    fun_prop
  have hfm (k : ℤ) : Measurable (f k) :=
    slab_eval_meas (H k) (hHm k) id X (fun _ => p.2) hmk
  have hzm : Measurable z :=
    slab_eval_meas Z hZm id X (fun _ => p.2) hmk
  have hd : Summable d := hinit
  have hformula (k : ℤ) :
      u k = Real.exp (ν p.2 / ε * (0 - t)) * d k +
        ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (ν p.2 / ε * (s - t)) * f k s := by
    have hh := he k
    change μ p.2 + g t (p.1 - (k : ℝ) * L) p.2 =
      slabDamped μ ε F F t (p.1 - (k : ℝ) * L) p.2 at hh
    have h₀ : p.1 - (k : ℝ) * L - t * p.2 0 =
        p.1 - t * p.2 0 - (k : ℝ) * L := by ring
    have h₁ (s : ℝ) : p.1 - (k : ℝ) * L - (t - s) * p.2 0 =
        X s - (k : ℝ) * L := by unfold X; ring
    have h₂ (s y : ℝ) :
        slabSource μ F s y p.2 = slabPertSource μ (g s y) p.2 :=
      slab_pert_source_eq μ g s y p.2
    unfold slabDamped at hh
    rw [h₀] at hh
    simp_rw [h₁, h₂] at hh
    change μ p.2 + u k = μ p.2 +
      Real.exp (ν p.2 / ε * (0 - t)) * (μ p.2 + d k - μ p.2) +
        ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (ν p.2 / ε * (s - t)) * f k s at hh
    rw [add_sub_cancel_left, add_assoc] at hh
    exact add_left_cancel hh
  have hc := slab_series_compare (D := D p.2) (M := M)
    (T := T) (κ := κ) (L := L) (u := u) (d := d) (f := f) (g := z)
    (hw p.2) (hν p.2) hC hK hε ht.1 hfm hzm hd hformula hp
  have hA : slabDamped μ ε A A t p.1 p.2 =
      μ p.2 + (Real.exp (ν p.2 / ε * (0 - t)) * (∑' k : ℤ, d k) +
        ε⁻¹ * ∫ s in Ioc 0 t, Real.exp (ν p.2 / ε * (s - t)) * z s) := by
    have hsrc (s y : ℝ) : slabSource μ A s y p.2 = Z s y p.2 :=
      slab_pert_source_eq μ (periodizedSum L g) s y p.2
    unfold slabDamped
    simp_rw [hsrc]
    change μ p.2 + Real.exp (ν p.2 / ε * (0 - t)) *
        (μ p.2 + (∑' k : ℤ, d k) - μ p.2) +
        ε⁻¹ * (∫ s in Ioc 0 t, Real.exp (ν p.2 / ε * (s - t)) * z s) = _
    rw [add_sub_cancel_left, add_assoc]
  change Real.exp (γ * (T - t) / ε) * w p.2 *
    |μ p.2 + (∑' k : ℤ, u k) - slabDamped μ ε A A t p.1 p.2| ≤
      slabRadius (48 * K * (1 + γ⁻¹)) M γ T κ L ε
  rw [hA, add_sub_add_left_eq_sub]
  exact hc

private lemma slab_seed {U : EulerState} (hU : U.IsPhysical)
    {q ρ C : ℝ} (hq1 : 1 / (4 * U.temp) < q) (hq2 : q < 1 / (2 * U.temp))
    (hρ : 0 < ρ) (hC : 0 < C)
    (hlip : SlabVelocityLip (localMaxwellian U) (weightQ q U.bulkVel)
      (collFreq (localMaxwellian U)) ρ C) :
    let μ := localMaxwellian U
    let κ := nuLowerConst U / 2
    let γ := 4 * C
    ∃ K > 0, ∀ {Λ R T L ε M : ℝ},
      0 < Λ → 0 < R → 0 < T → 0 < ε → ε ≤ 1 → 0 ≤ M → 4 * M ≤ ρ →
      4 * R + (4 * Λ + 4 * γ / κ) * T + 2 / κ ≤ L →
      ∀ {g : SlabField},
        Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) →
        IsSignedIntegralSolOn ε 0 T (fun t x v => μ v + g t x v) →
        (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q U.bulkVel p.2 * |g t p.1 p.2| ≤
            M * Real.exp (-(extConeWeight κ R Λ t p.1 / ε))) →
        let A : SlabField := fun t x v => μ v + periodizedSum L g t x v
        SlabNear T (slabWeight q U.bulkVel γ T ε) A
          (slabDamped μ ε A A) (slabRadius K M γ T κ L ε) := by
  dsimp only
  let μ := localMaxwellian U
  let κ := nuLowerConst U / 2
  let γ := 4 * C
  let w := weightQ q U.bulkVel
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  have hγ : 0 < γ := by unfold γ; positivity
  have hμ : Measurable μ := by unfold μ localMaxwellian; fun_prop
  have hw (v : Vel) : 0 < w v := slab_weight_pos _ _ _
  obtain ⟨K, hK, hinc⟩ := slab_increment hU hq1 hq2
  let K' := 48 * K * (1 + γ⁻¹)
  have hK' : 0 < K' := by unfold K'; positivity
  refine ⟨K', hK', ?_⟩
  intro Λ R T L ε M hΛ hR hT hε hε1 hM hMρ hbox g hgm hsol hgb
  obtain ⟨hL, _, hκL, hgap⟩ := slab_geometry hκ hγ hΛ hR hT hbox
  let F : SlabField := fun s x v => μ v + g s x v
  let A : SlabField := fun s x v => μ v + periodizedSum L g s x v
  have hFm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) :=
    (hμ.comp measurable_snd.snd).add hgm
  have hFb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      w p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ := by
    intro s hs
    filter_upwards [hgb s hs] with p hp
    dsimp only [F]
    rw [add_sub_cancel_left]
    exact (slab_cone_bound hκ hε hM hp).trans (by linarith only [hM, hMρ])
  have hforward := slab_forward hU hρ hlip hFm hsol hFb
  have hmass (s : ℝ) (hs : s ∈ Icc 0 T) (x : ℝ) :=
    slab_image_mass hκ hγ hΛ hT hL hε hε1 hM hκL hgap hs.2 x
  have hsum (s : ℝ) (hs : s ∈ Icc 0 T) :
      ∀ᵐ p : ℝ × Vel, Summable (fun k : ℤ => g s (p.1 - (k : ℝ) * L) p.2) := by
    filter_upwards [slab_all_shifts (hgb s hs) L] with p hp
    obtain ⟨j, B, ha, _, _⟩ := hmass s hs p.1
    exact (slab_sum_bound (f := fun k : ℤ => g s (p.1 - (k : ℝ) * L) p.2)
      (hw p.2) ha (fun _ => mul_nonneg hM (Real.exp_pos _).le) hp).1
  exact slab_seed_series hU hρ hC hK hε hT hM hMρ hμ hgm hlip hinc
    hmass hgb hforward hsum

private lemma slab_operator {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    let μ := localMaxwellian Ubar
    let κ := nuLowerConst Ubar / 2
    ∃ γ > 0, ∃ C > 0, ∃ M₀ > 0,
      ∀ {Λ R T L ε M : ℝ},
        0 < Λ → 0 < R → 0 < T → 0 < ε → ε ≤ 1 → 0 ≤ M → M ≤ M₀ →
        4 * R + (4 * Λ + 4 * γ / κ) * T + 2 / κ ≤ L →
        ∀ {g : SlabField},
          Measurable (fun p : ℝ × ℝ × Vel => g p.1 p.2.1 p.2.2) →
          IsMildSolOn ε 0 T (fun t x v => μ v + g t x v) →
          (∀ t x, IsTransverselyEven (g t x)) →
          (∀ᵐ p : ℝ × Vel, R < |p.1| → g 0 p.1 p.2 = 0) →
          (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
            weightQ q Ubar.bulkVel p.2 * |g t p.1 p.2| ≤
              M * Real.exp (-(extConeWeight κ R Λ t p.1 / ε))) →
          let A : SlabField := fun t x v => μ v + periodizedSum L g t x v
          let w := slabWeight q Ubar.bulkVel γ T ε
          let ξ := slabRadius C M γ T κ L ε
          ∃ P : SlabField → SlabField,
            SlabRegular L A ∧
            (∀ F, SlabRegular L F → SlabNear T w A F (4 * ξ) →
              SlabRegular L (P F)) ∧
            SlabNear T w A (P A) ξ ∧
            (∀ F G D, 0 ≤ D →
              SlabRegular L F → SlabRegular L G →
              SlabNear T w A F (4 * ξ) → SlabNear T w A G (4 * ξ) →
              SlabNear T w F G D → SlabNear T w (P F) (P G) (3 / 4 * D)) ∧
            (∀ F, SlabRegular L F → SlabNear T w A F (4 * ξ) →
              SlabNear T w F (P F) 0 →
              IsSignedIntegralSolOn ε 0 T F ∧
              (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = A 0 p.1 p.2)) := by
  dsimp only
  let μ := localMaxwellian Ubar
  let κ := nuLowerConst Ubar / 2
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  obtain ⟨ρ, hρ, C, hC, hlip⟩ := slab_velocity_lipschitz hU hq1 hq2
  let γ := 4 * C
  have hγ : 0 < γ := by unfold γ; positivity
  obtain ⟨K, hK, hseed⟩ := slab_seed hU hq1 hq2 hρ hC hlip
  let M₀ := min (ρ / 4) (1 / (8 * K))
  have hM₀ : 0 < M₀ := by unfold M₀; positivity
  refine ⟨γ, hγ, K, hK, M₀, hM₀, ?_⟩
  intro Λ R T L ε M hΛ hR hT hε hε1 hM hsmall hbox
  intro g hgm hgsol hgeven _hgsupp hgb
  let A : SlabField := fun t x v => μ v + periodizedSum L g t x v
  let w := slabWeight q Ubar.bulkVel γ T ε
  let ξ := slabRadius K M γ T κ L ε
  let P := slabDamped μ ε A
  have hw (t : ℝ) (v : Vel) : 0 < w t v :=
    mul_pos (Real.exp_pos _) (slab_weight_pos _ _ _)
  have hA : SlabRegular L A :=
    slab_periodized_regular (U := Ubar) hgm hgeven L
  have hMρ : 4 * M ≤ ρ := by
    have hh : M ≤ ρ / 4 := hsmall.trans (min_le_left _ _)
    linarith
  have hMK : M ≤ 1 / (8 * K) := hsmall.trans (min_le_right _ _)
  obtain ⟨hL, _, hκL, hgap⟩ := slab_geometry hκ hγ hΛ hR hT hbox
  have hξ : 4 * ξ ≤ M / 2 := by
    have hcoeff : 4 * K * M ^ 2 ≤ M / 2 := by
      have hh := (le_div_iff₀ (show 0 < 8 * K by positivity)).mp hMK
      nlinarith only [mul_le_mul_of_nonneg_right hh hM]
    have he : Real.exp (-((γ * T + 2 * (κ / 4) * L + 1) / ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    dsimp only [ξ, slabRadius]
    rw [← mul_assoc, ← mul_assoc]
    exact (mul_le_of_le_one_right (by positivity) he).trans hcoeff
  have hE : Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) ≤ 1 / 2 := by
    have h₁ : 1 ≤ (γ * T + κ / 4 * L + 1 / 2) / ε := by
      apply (le_div_iff₀ hε).mpr
      linarith [mul_pos hγ hT]
    have h₂ : 2 ≤ Real.exp ((γ * T + κ / 4 * L + 1 / 2) / ε) := by
      linarith [Real.add_one_le_exp ((γ * T + κ / 4 * L + 1 / 2) / ε)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) h₂
  have hball (F : SlabField) (hF : SlabRegular L F)
      (hb : SlabNear T w A F (4 * ξ)) :
      ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        weightQ q Ubar.bulkVel p.2 * |F s p.1 p.2 - μ p.2| ≤ ρ := by
    have hh := slab_ball_bound (μ := μ) (F := F) (g := g)
      hγ hκ hΛ hL hε hε1 hM hκL hgap hξ hE hgb hF.2.1 hb
    intro s hs
    filter_upwards [hh s hs] with p hp
    exact hp.trans hMρ
  refine ⟨P, hA, ?_, ?_, ?_, ?_⟩
  · intro F hF _
    exact slab_damped_regular (U := Ubar) hA hF
  · exact hseed hΛ hR hT hε hε1 hM hMρ hbox hgm hgsol.2 hgb
  · intro F G D hD hF hG hFb hGb hd
    exact slab_damped_contract hU hρ hC (show γ = 4 * C from rfl)
      hε hD hlip A F G hF.1 hG.1 (hball F hF hFb) (hball G hG hGb) hd
  · intro F hF hFb hfix
    exact slab_damped_fixed (A := A) (F := F) hT hρ hlip hA.1 hF.1
      (hball F hF hFb) (slab_near_eq hw hfix)

private lemma slab_interior_unique {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp)) :
    ∃ B > 0, ∀ {T ε : ℝ}, 0 < T → 0 < ε → ε ≤ 1 →
      ∀ {F G : SlabField},
        Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2) →
        Measurable (fun p : ℝ × ℝ × Vel => G p.1 p.2.1 p.2.2) →
        IsMildSolOn ε 0 T F → IsMildSolOn ε 0 T G →
        (∀ᵐ p : ℝ × Vel, F 0 p.1 p.2 = G 0 p.1 p.2) →
        (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 *
            |F t p.1 p.2 - localMaxwellian Ubar p.2| ≤ B) →
        (∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
          weightQ q Ubar.bulkVel p.2 *
            |G t p.1 p.2 - localMaxwellian Ubar p.2| ≤ B) →
        ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, F t p.1 p.2 = G t p.1 p.2 := by
  obtain ⟨Λ₀, hΛ₀, B, hB, hcone⟩ := cor_int_cone hU hq1 hq2
  refine ⟨B, hB, ?_⟩
  intro T ε hT hε hε1 F G hFm hGm hF hG hinit hFb hGb t ht
  let Λ := Λ₀ + |Ubar.bulkVel|
  let κ := nuLowerConst Ubar / 2
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  have hn (n : ℕ) : ∀ᵐ p : ℝ × Vel,
      Real.exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε) *
        weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ 4 * B := by
    have h0 : ∀ᵐ p : ℝ × Vel, |p.1| ≤ (n : ℝ) + 1 →
        F 0 p.1 p.2 = G 0 p.1 p.2 := by
      filter_upwards [hinit] with p hp
      exact fun _ => hp
    have hc := hcone (Λ := Λ) le_rfl
      hT (show 0 < (n : ℝ) + 1 by positivity) hε hε1 hB.le le_rfl
      hFm hGm hF hG h0 hFb hGb t ht
    filter_upwards [hc] with p hp
    exact hp.1.trans hp.2
  have hall : ∀ᵐ p : ℝ × Vel, ∀ n : ℕ,
      Real.exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε) *
        weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2| ≤ 4 * B :=
    ae_all_iff.mpr hn
  filter_upwards [hall] with p hp
  by_contra hne
  let D := weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - G t p.1 p.2|
  have hD : 0 < D :=
    mul_pos (slab_weight_pos _ _ _) (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨n, hn'⟩ := exists_nat_gt ((4 * B / D) * ε / κ + Λ * t + |p.1|)
  have h₁ : (4 * B / D) * ε / κ < (n : ℝ) + 1 - Λ * t - |p.1| := by
    linarith
  have h₂ : (4 * B / D) * ε <
      κ * max ((n : ℝ) + 1 - Λ * t - |p.1|) 0 := by
    rw [mul_comm κ]
    exact (div_lt_iff₀ hκ).mp (h₁.trans_le (le_max_left _ _))
  have h₃ : 4 * B / D < intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε :=
    (lt_div_iff₀ hε).mpr h₂
  have h₄ : 4 * B / D <
      Real.exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε) := by
    linarith [Real.add_one_le_exp (intConeWeight κ ((n : ℝ) + 1) Λ t p.1 / ε)]
  have h₅ := (div_lt_iff₀ hD).mp h₄
  have h₆ := hp n
  rw [mul_assoc] at h₆
  exact (not_lt_of_ge h₆) h₅

private lemma slab_cell_ae {S : Set ℝ} {P : ℝ × Vel → Prop}
    (h : ∀ᵐ p : ℝ × Vel, P p) :
    ∀ᵐ p ∂((volume.restrict S).prod (volume : Measure Vel)), P p := by
  have hh : ∀ᵐ p ∂(((volume : Measure ℝ).prod (volume : Measure Vel)).restrict
      (S ×ˢ (univ : Set Vel))), P p :=
    ae_restrict_of_ae h
  simpa only [← Measure.prod_restrict, Measure.restrict_univ] using hh

private lemma slab_cell_majorant {L : ℝ} {g : Vel → ℝ} (hg : Integrable g) :
    Integrable (fun p : ℝ × Vel => g p.2)
      ((volume.restrict (Icc (-(L / 2)) (L / 2))).prod volume) := by
  have h₁ : Integrable (fun _ : ℝ => (1 : ℝ))
      (volume.restrict (Icc (-(L / 2)) (L / 2))) := integrable_const _
  simpa only [one_mul] using h₁.mul_prod hg

private lemma slab_period_integral {L : ℝ} (hL : 0 < L)
    (f : ℝ → ℝ) (hp : Function.Periodic f L) (d : ℝ) :
    (∫ x in Icc (-(L / 2)) (L / 2), f (x - d)) =
      ∫ x in Icc (-(L / 2)) (L / 2), f x := by
  have hl : -(L / 2) ≤ L / 2 := by linarith
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hl, ← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_comp_sub_right]
  have he := hp.intervalIntegral_add_eq (-(L / 2) - d) (-(L / 2))
  rw [show -(L / 2) - d + L = L / 2 - d by ring,
    show -(L / 2) + L = L / 2 by ring] at he
  exact he

private lemma slab_stream_integral {L : ℝ} (hL : 0 < L)
    {H : ℝ × Vel → ℝ} (hm : Measurable H)
    (hp : ∀ v, Function.Periodic (fun x => H (x, v)) L)
    {g : Vel → ℝ} (hg : Integrable g)
    (hb : ∀ᵐ p : ℝ × Vel, ‖H p‖ ≤ g p.2) (a : ℝ) :
    let m := (volume.restrict (Icc (-(L / 2)) (L / 2))).prod (volume : Measure Vel)
    Integrable (fun p => H (p.1 - a * p.2 0, p.2)) m ∧
      (∫ p, H (p.1 - a * p.2 0, p.2) ∂m) =
        ∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, H (x, v) := by
  let m := (volume.restrict (Icc (-(L / 2)) (L / 2))).prod (volume : Measure Vel)
  have hi : Integrable H m :=
    (slab_cell_majorant (L := L) hg).mono' hm.aestronglyMeasurable (slab_cell_ae hb)
  have hia : Integrable (fun p : ℝ × Vel => H (p.1 - a * p.2 0, p.2)) m := by
    refine (slab_cell_majorant (L := L) hg).mono'
      (hm.comp (slab_shear a).measurable).aestronglyMeasurable ?_
    exact slab_cell_ae ((slab_shear a).quasiMeasurePreserving.ae hb)
  refine ⟨hia, ?_⟩
  calc
    _ = ∫ v : Vel, ∫ x in Icc (-(L / 2)) (L / 2), H (x - a * v 0, v) :=
      integral_prod_symm _ hia
    _ = ∫ v : Vel, ∫ x in Icc (-(L / 2)) (L / 2), H (x, v) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun v =>
        slab_period_integral hL (fun x => H (x, v)) (hp v) (a * v 0)
    _ = ∫ p, H p ∂m := (integral_prod_symm _ hi).symm
    _ = _ := integral_prod _ hi

private lemma slab_transport_balance {L t ε : ℝ} (hL : 0 < L) (ht : 0 ≤ t)
    (F Q : ℝ × ℝ × Vel → ℝ)
    (hFm : Measurable F) (hQm : Measurable Q)
    (hFp : ∀ s x v, F (s, x + L, v) = F (s, x, v))
    (hQp : ∀ s x v, Q (s, x + L, v) = Q (s, x, v))
    {g k : Vel → ℝ} (hg : Integrable g) (hk : Integrable k) (hkm : Measurable k)
    (hFb : ∀ s ∈ Icc 0 t, ∀ᵐ p : ℝ × Vel, ‖F (s, p)‖ ≤ g p.2)
    (hQb : ∀ s ∈ Icc 0 t, ∀ᵐ p : ℝ × Vel, ‖Q (s, p)‖ ≤ k p.2)
    (hQ0 : ∀ s ∈ Icc 0 t, ∀ᵐ x : ℝ, (∫ v : Vel, Q (s, x, v)) = 0)
    (he : ∀ᵐ p : ℝ × Vel, F (t, p) = F (0, p.1 - t * p.2 0, p.2) +
      ε⁻¹ * ∫ s in (0 : ℝ)..t, Q (s, p.1 - (t - s) * p.2 0, p.2)) :
    (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, F (t, x, v)) =
      ∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, F (0, x, v) := by
  let S := Icc (-(L / 2)) (L / 2)
  let m := (volume.restrict S).prod (volume : Measure Vel)
  let n := (volume : Measure ℝ).restrict (Ioc 0 t)
  let R := fun s (p : ℝ × Vel) => Q (s, p.1 - (t - s) * p.2 0, p.2)
  have hR : Measurable (Function.uncurry R) := by
    have hv : Measurable (fun z : ℝ × ℝ × Vel => z.2.2 0) :=
      slab_coord_meas.comp measurable_snd.snd
    exact hQm.comp (measurable_fst.prodMk
      ((measurable_snd.fst.sub ((measurable_const.sub measurable_fst).mul hv)).prodMk
        measurable_snd.snd))
  have hsn : ∀ᵐ s ∂n, s ∈ Icc 0 t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact Ioc_subset_Icc_self hs
  have hRi : Integrable (Function.uncurry R) (n.prod m) := by
    have h₁ : Integrable (fun _ : ℝ => (1 : ℝ)) n := integrable_const _
    have h₂ : Integrable (fun z : ℝ × ℝ × Vel => k z.2.2) (n.prod m) := by
      simpa only [one_mul] using h₁.mul_prod (slab_cell_majorant (L := L) hk)
    refine h₂.mono' hR.aestronglyMeasurable ?_
    apply slab_ae_product
    · exact measurableSet_le hR.norm (hkm.comp measurable_snd.snd)
    · filter_upwards [hsn] with s hs
      exact slab_cell_ae ((slab_shear (t - s)).quasiMeasurePreserving.ae (hQb s hs))
  have hzero : (∫ p, ∫ s, R s p ∂n ∂m) = 0 := by
    refine (integral_prod_symm _ hRi).symm.trans ((integral_prod _ hRi).trans ?_)
    apply integral_eq_zero_of_ae
    filter_upwards [hsn] with s hs
    have hh := slab_stream_integral hL
      (H := fun p => Q (s, p))
      (hQm.comp (measurable_const.prodMk measurable_id))
      (fun v x => hQp s x v) hk (hQb s hs) (t - s)
    refine hh.2.trans ?_
    exact integral_eq_zero_of_ae (ae_restrict_of_ae (hQ0 s hs))
  have hi₀ := slab_stream_integral hL
    (H := fun p => F (0, p))
    (hFm.comp (measurable_const.prodMk measurable_id))
    (fun v x => hFp 0 x v) hg (hFb 0 ⟨le_rfl, ht⟩) t
  have hit : Integrable (fun p : ℝ × Vel => F (t, p)) m :=
    (slab_cell_majorant (L := L) hg).mono'
      (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (slab_cell_ae (hFb t ⟨ht, le_rfl⟩))
  have hinner : Integrable (fun p => ∫ s, R s p ∂n) m := by
    first
    | exact hRi.integral_prod_right
    | exact hRi.integral_prod_left
  calc
    _ = ∫ p, F (t, p) ∂m := (integral_prod _ hit).symm
    _ = ∫ p, (F (0, p.1 - t * p.2 0, p.2) + ε⁻¹ * ∫ s, R s p ∂n) ∂m := by
      apply integral_congr_ae
      filter_upwards [slab_cell_ae (S := S) he] with p hp
      rw [hp, intervalIntegral.integral_of_le ht]
    _ = _ := by
      rw [integral_add hi₀.1 (hinner.const_mul _), integral_const_mul, hzero,
        mul_zero, add_zero]
      exact hi₀.2

private lemma slab_gaussian_bound {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q B : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    (hB : 0 ≤ B) :
    ∃ d > 0, ∃ A > 0, ∀ v : Vel, ∀ a : ℝ,
      weightQ q Ubar.bulkVel v * |a - localMaxwellian Ubar v| ≤ B →
      |a| ≤ A * Real.exp (-d * ‖v‖ ^ 2) := by
  have hθ := EulerState.temp_pos hU
  have hq : 0 < q := lt_trans (by positivity) hq1
  let d := q / 2
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨c, hc, _, _, he⟩ := weightQ_equiv_unshifted
    (ubar := Ubar.bulkVel) hd (show d < q by dsimp [d]; linarith)
    (show q < q + 1 by linarith)
  let A := Ubar.ρ / (2 * Real.pi * Ubar.temp) ^ ((3 : ℝ) / 2)
  have hA : 0 < A := by
    have hρ := hU.1
    dsimp [A]
    positivity
  refine ⟨d, hd, (B + A) / c, by positivity, ?_⟩
  intro v a ha
  have hμ : weightQ q Ubar.bulkVel v * localMaxwellian Ubar v ≤ A := by
    let r := ‖v - Ubar.bulkVel • e1‖ ^ 2
    have hr : 0 ≤ r := sq_nonneg _
    change Real.exp (q * r) * (A * Real.exp (-r / (2 * Ubar.temp))) ≤ A
    rw [mul_left_comm, ← Real.exp_add]
    apply mul_le_of_le_one_right hA.le
    apply Real.exp_le_one_iff.mpr
    have hh := mul_le_mul_of_nonneg_right hq2.le hr
    rw [div_eq_mul_inv, one_mul] at hh
    rw [div_eq_mul_inv]
    linarith
  have hwa : weightQ q Ubar.bulkVel v * |a| ≤ B + A := by
    have ht : |a| ≤ |a - localMaxwellian Ubar v| + localMaxwellian Ubar v := by
      simpa only [sub_add_cancel, abs_of_pos (localMaxwellian_pos hU v)] using
        abs_add_le (a - localMaxwellian Ubar v) (localMaxwellian Ubar v)
    have hh := mul_le_mul_of_nonneg_left ht (slab_weight_pos q Ubar.bulkVel v).le
    rw [mul_add] at hh
    exact hh.trans (add_le_add ha hμ)
  have hh := (mul_le_mul_of_nonneg_right (he v).1 (abs_nonneg a)).trans hwa
  unfold weightQ0 at hh
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (Real.exp_pos _), le_div_iff₀ hc]
  nlinarith only [hh]

private noncomputable def slabGaussian (d : ℝ) (v : Vel) : ℝ :=
  (1 + ‖v‖ ^ 2) ^ 2 * Real.exp (-d * ‖v‖ ^ 2)

private lemma slab_gaussian_meas (d : ℝ) : Measurable (slabGaussian d) := by
  unfold slabGaussian
  fun_prop

private lemma slab_gaussian_integrable {d : ℝ} (hd : 0 < d) :
    Integrable (slabGaussian d) := by
  have hi := slab_exp_integrable hd
  refine (hi.const_mul ((1 + 4 / d) ^ 2)).mono'
    (slab_gaussian_meas d).aestronglyMeasurable ?_
  filter_upwards with v
  let r := ‖v‖ ^ 2
  have hr : 0 ≤ r := sq_nonneg _
  have he := Real.add_one_le_exp (d / 4 * r)
  have he₁ : 1 ≤ Real.exp (d / 4 * r) :=
    Real.one_le_exp_iff.mpr (by positivity)
  have he₂ : r ≤ 4 / d * Real.exp (d / 4 * r) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have hle : 1 + r ≤ (1 + 4 / d) * Real.exp (d / 4 * r) := by
    rw [add_mul, one_mul]
    exact add_le_add he₁ he₂
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ slabGaussian d v by
    unfold slabGaussian
    positivity)]
  change (1 + r) ^ 2 * Real.exp (-d * r) ≤
    (1 + 4 / d) ^ 2 * Real.exp (-(d / 2) * r)
  calc
    _ ≤ ((1 + 4 / d) * Real.exp (d / 4 * r)) ^ 2 * Real.exp (-d * r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle 2)
        (Real.exp_pos _).le
    _ = _ := by
      rw [mul_pow, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 2
      push_cast
      ring

private lemma slab_gaussian_observable {A d : ℝ} (hA : 0 ≤ A)
    {φ : Vel → ℝ} (hφ : ∀ v, |φ v| ≤ 1 + ‖v‖ ^ 2)
    {v : Vel} {a : ℝ} (ha : |a| ≤ A * Real.exp (-d * ‖v‖ ^ 2)) :
    ‖φ v * a‖ ≤ A * slabGaussian d v := by
  rw [Real.norm_eq_abs, abs_mul]
  have hr : 1 + ‖v‖ ^ 2 ≤ (1 + ‖v‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖v‖ ^ 2)]
  apply le_trans (mul_le_mul ((hφ v).trans hr) ha (abs_nonneg _) (by positivity))
  unfold slabGaussian
  exact le_of_eq (by ring)

private def slabSwap (z : SlabPair) : SlabPair := (z.1.swap, z.2)

private lemma slab_swap_mp : MeasurePreserving slabSwap slabPairVol slabPairVol := by
  exact (Measure.measurePreserving_swap (μ := (volume : Measure Vel))
    (ν := (volume : Measure Vel))).prod (MeasurePreserving.id (sphereSurfaceMeasure 3))

private noncomputable def slabRaw (f : Vel → ℝ) (z : SlabPair) : ℝ :=
  |inner ℝ (z.1.1 - z.1.2) z.2| *
    (f (elasticPostVel z.1.1 z.1.2 z.2) * f (elasticPostVelStar z.1.1 z.1.2 z.2) +
     f (elasticPostVel z.1.1 z.1.2 z.2) * f (elasticPostVelStar z.1.1 z.1.2 z.2) -
     f z.1.1 * f z.1.2 - f z.1.1 * f z.1.2)

private lemma slab_raw_swap (f : Vel → ℝ) (z : SlabPair) :
    slabRaw f (slabSwap z) = slabRaw f z := by
  obtain ⟨⟨v, u⟩, σ⟩ := z
  simp only [slabRaw, slabSwap, Prod.swap]
  rw [elasticPostVel_swap v u σ, elasticPostVelStar_swap v u σ,
    ← neg_sub v u, inner_neg_left, abs_neg]
  ring

private lemma slab_raw_post (f : Vel → ℝ) (z : SlabPair) (hσ : ‖z.2‖ = 1) :
    slabRaw f (slabPost z) = -slabRaw f z := by
  obtain ⟨⟨v, u⟩, σ⟩ := z
  change ‖σ‖ = 1 at hσ
  simp only [slabRaw, slabPost]
  rw [inner_elasticPostVel_sub_eq_neg v u hσ, abs_neg,
    elasticPostVel_involutive v u hσ, elasticPostVelStar_involutive v u hσ]
  ring

private lemma slab_pair_unit :
    ∀ᵐ z ∂slabPairVol, ‖z.2‖ = 1 := by
  apply slab_ae_product
  · exact measurableSet_eq_fun measurable_snd.norm measurable_const
  · exact Eventually.of_forall fun _ => ae_norm_eq_one_sphereSurfaceMeasure

private lemma slab_pair_integral {P : SlabPair → SlabPair}
    (hp : MeasurePreserving P slabPairVol slabPairVol)
    {J : SlabPair → ℝ} (hm : Measurable J) :
    (∫ z, J (P z) ∂slabPairVol) = ∫ z, J z ∂slabPairVol := by
  rw [← integral_map hp.measurable.aemeasurable hm.aestronglyMeasurable, hp.map_eq]

private lemma slab_pair_cancel (f φ : Vel → ℝ)
    (hφ : ∀ v u σ : Vel, ‖σ‖ = 1 →
      φ (elasticPostVel v u σ) + φ (elasticPostVelStar v u σ) = φ v + φ u)
    (hm : Measurable (fun z : SlabPair => φ z.1.1 * slabRaw f z))
    (hi : Integrable (fun z : SlabPair => φ z.1.1 * slabRaw f z) slabPairVol) :
    (∫ z, φ z.1.1 * slabRaw f z ∂slabPairVol) = 0 := by
  let J := fun z : SlabPair => φ z.1.1 * slabRaw f z
  let S := fun z : SlabPair => J z + J (slabSwap z)
  have hJ : Measurable J := hm
  have hS : Measurable S := hJ.add (hJ.comp slab_swap_mp.measurable)
  have hswap : Integrable (fun z => J (slabSwap z)) slabPairVol := by
    have hmap : Integrable J (Measure.map slabSwap slabPairVol) := by
      rw [slab_swap_mp.map_eq]
      exact hi
    exact (integrable_map_measure hJ.aestronglyMeasurable
      slab_swap_mp.measurable.aemeasurable).mp hmap
  have hneg : ∀ᵐ z ∂slabPairVol, S (slabPost z) = -S z := by
    filter_upwards [slab_pair_unit] with z hz
    dsimp only [S, J]
    rw [slab_raw_swap, slab_raw_swap, slab_raw_post f z hz]
    change φ (elasticPostVel z.1.1 z.1.2 z.2) * (-slabRaw f z) +
      φ (elasticPostVelStar z.1.1 z.1.2 z.2) * (-slabRaw f z) =
        -(φ z.1.1 * slabRaw f z + φ z.1.2 * slabRaw f z)
    rw [← add_mul, hφ _ _ _ hz]
    ring
  have hzero : (∫ z, S z ∂slabPairVol) = -(∫ z, S z ∂slabPairVol) := by
    calc
      _ = ∫ z, S (slabPost z) ∂slabPairVol :=
        (slab_pair_integral slab_post_mp hS).symm
      _ = ∫ z, -S z ∂slabPairVol := integral_congr_ae hneg
      _ = _ := integral_neg _
  have he : (∫ z, S z ∂slabPairVol) =
      (∫ z, J z ∂slabPairVol) + (∫ z, J z ∂slabPairVol) := by
    dsimp only [S]
    rw [integral_add hi hswap, slab_pair_integral slab_swap_mp hJ]
  change (∫ z, J z ∂slabPairVol) = 0
  linarith

private lemma slab_raw_dominate {d A : ℝ} (hA : 0 < A)
    {f φ : Vel → ℝ} (hφ : ∀ v, |φ v| ≤ 1 + ‖v‖ ^ 2)
    (v u σ : Vel) (hσ : ‖σ‖ = 1)
    (hv : |f v| ≤ A * Real.exp (-d * ‖v‖ ^ 2))
    (hu : |f u| ≤ A * Real.exp (-d * ‖u‖ ^ 2))
    (hv' : |f (elasticPostVel v u σ)| ≤
      A * Real.exp (-d * ‖elasticPostVel v u σ‖ ^ 2))
    (hu' : |f (elasticPostVelStar v u σ)| ≤
      A * Real.exp (-d * ‖elasticPostVelStar v u σ‖ ^ 2)) :
    ‖φ v * slabRaw f ((v, u), σ)‖ ≤
      4 * A ^ 2 * (slabGaussian d v * slabGaussian d u) := by
  let E := A ^ 2 * (Real.exp (-d * ‖v‖ ^ 2) * Real.exp (-d * ‖u‖ ^ 2))
  have hprod (a b : Vel)
      (ha : |f a| ≤ A * Real.exp (-d * ‖a‖ ^ 2))
      (hb : |f b| ≤ A * Real.exp (-d * ‖b‖ ^ 2))
      (he : ‖a‖ ^ 2 + ‖b‖ ^ 2 = ‖v‖ ^ 2 + ‖u‖ ^ 2) :
      |f a * f b| ≤ E := by
    rw [abs_mul]
    apply le_trans (mul_le_mul ha hb (abs_nonneg _) (by positivity))
    dsimp only [E]
    rw [mul_mul_mul_comm, ← sq, ← Real.exp_add, ← Real.exp_add,
      ← mul_add, ← mul_add, he]
  have h₁ := hprod v u hv hu rfl
  have h₂ := hprod _ _ hv' hu' (norm_sq_elasticPostVel_add_norm_sq v u hσ)
  have h₃ :
      |f (elasticPostVel v u σ) * f (elasticPostVelStar v u σ) +
       f (elasticPostVel v u σ) * f (elasticPostVelStar v u σ) -
       f v * f u - f v * f u| ≤ 4 * E := by
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith
  have hz : |inner ℝ (v - u) σ| ≤ (1 + ‖v‖ ^ 2) * (1 + ‖u‖ ^ 2) := by
    have hh := abs_real_inner_le_norm (v - u) σ
    rw [hσ, mul_one] at hh
    apply le_trans hh
    apply le_trans (norm_sub_le _ _)
    nlinarith [sq_nonneg (‖v‖ - 1 / 2), sq_nonneg (‖u‖ - 1 / 2),
      mul_nonneg (sq_nonneg ‖v‖) (sq_nonneg ‖u‖)]
  have hz' : |inner ℝ (v - u) σ| ≤ (1 + ‖v‖ ^ 2) * (1 + ‖u‖ ^ 2) ^ 2 := by
    apply hz.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [sq_nonneg (‖u‖ ^ 2)]
  simp only [slabRaw, Real.norm_eq_abs, abs_mul, abs_abs]
  apply le_trans (mul_le_mul (hφ v)
    (mul_le_mul hz' h₃ (abs_nonneg _) (by positivity))
    (by positivity) (by positivity))
  dsimp only [E, slabGaussian]
  exact le_of_eq (by ring)

private lemma slab_pair_bound {d A : ℝ} (hA : 0 < A)
    {f φ : Vel → ℝ} (hf : Measurable f)
    (hφ : ∀ v, |φ v| ≤ 1 + ‖v‖ ^ 2)
    (hb : ∀ᵐ v : Vel, |f v| ≤ A * Real.exp (-d * ‖v‖ ^ 2)) :
    ∀ᵐ z ∂slabPairVol, ‖φ z.1.1 * slabRaw f z‖ ≤
      4 * A ^ 2 * (slabGaussian d z.1.1 * slabGaussian d z.1.2) := by
  let P := fun v : Vel => |f v| ≤ A * Real.exp (-d * ‖v‖ ^ 2)
  have hP : MeasurableSet {v | P v} := by
    apply measurableSet_le hf.abs
    fun_prop
  have hp : ∀ᵐ p ∂((volume : Measure Vel).prod (volume : Measure Vel)),
      P p.1 ∧ P p.2 := by
    apply slab_ae_product
    · exact (hP.preimage measurable_fst).inter (hP.preimage measurable_snd)
    · filter_upwards [hb] with v hv
      filter_upwards [hb] with u hu
      exact ⟨hv, hu⟩
  have hp' : ∀ᵐ z ∂slabPairVol, P z.1.1 ∧ P z.1.2 := by
    apply slab_ae_product
    · exact (hP.preimage measurable_fst.fst).inter (hP.preimage measurable_fst.snd)
    · filter_upwards [hp] with p h
      exact Eventually.of_forall fun _ => h
  filter_upwards [hp', slab_post_mp.quasiMeasurePreserving.ae hp', slab_pair_unit]
    with z h h' hσ
  exact slab_raw_dominate hA hφ z.1.1 z.1.2 z.2 hσ h.1 h.2 h'.1 h'.2

private lemma slab_Q_raw (f φ : Vel → ℝ) (v : Vel) :
    φ v * boltzmannQ f f v =
      (1 / 4 : ℝ) * ∫ u : Vel,
        ∫ σ, φ v * slabRaw f ((v, u), σ) ∂sphereSurfaceMeasure 3 := by
  simp only [slabRaw, boltzmannQ, integral_const_mul]
  ring

set_option maxHeartbeats 800000 in
private lemma slab_collision_observable {d A : ℝ} (hd : 0 < d) (hA : 0 < A)
    {φ : Vel → ℝ} (hφm : Measurable φ)
    (hφ : ∀ v, |φ v| ≤ 1 + ‖v‖ ^ 2)
    (hφc : ∀ v u σ : Vel, ‖σ‖ = 1 →
      φ (elasticPostVel v u σ) + φ (elasticPostVelStar v u σ) = φ v + φ u) :
    ∃ k : Vel → ℝ, Measurable k ∧ Integrable k ∧
      ∀ f : Vel → ℝ, Measurable f →
        (∀ᵐ v : Vel, |f v| ≤ A * Real.exp (-d * ‖v‖ ^ 2)) →
        (∀ᵐ v : Vel, ‖φ v * boltzmannQ f f v‖ ≤ k v) ∧
          (∫ v : Vel, φ v * boltzmannQ f f v) = 0 := by
  let H := fun z : SlabPair =>
    4 * A ^ 2 * (slabGaussian d z.1.1 * slabGaussian d z.1.2)
  have hG := slab_gaussian_integrable hd
  have hH : Integrable H slabPairVol := by
    have h₁ : Integrable (fun _ : Vel => (1 : ℝ)) (sphereSurfaceMeasure 3) :=
      integrable_const _
    simpa only [H, mul_one] using
      ((hG.mul_prod hG).const_mul (4 * A ^ 2)).mul_prod h₁
  let K := fun p : Vel × Vel => ∫ σ, H (p, σ) ∂sphereSurfaceMeasure 3
  let k := fun v : Vel => ‖(1 / 4 : ℝ)‖ * ∫ u : Vel, K (v, u)
  have hK : Integrable K ((volume : Measure Vel).prod (volume : Measure Vel)) := by
    first
    | exact hH.integral_prod_left
    | exact hH.integral_prod_right
  have hk : Integrable k := by
    first
    | exact hK.integral_prod_left.const_mul _
    | exact hK.integral_prod_right.const_mul _
  have hkm : Measurable k := by
    dsimp only [k, K, H]
    apply Measurable.const_mul
    apply slab_integral_meas
    apply slab_integral_meas
    have hg := slab_gaussian_meas d
    fun_prop
  refine ⟨k, hkm, hk, ?_⟩
  intro f hf hb
  let J := fun z : SlabPair => φ z.1.1 * slabRaw f z
  have hJm : Measurable J := by
    dsimp only [J, slabRaw, elasticPostVel, elasticPostVelStar]
    fun_prop
  have hdom : ∀ᵐ z ∂slabPairVol, ‖J z‖ ≤ H z :=
    slab_pair_bound hA hf hφ hb
  have hJ : Integrable J slabPairVol := hH.mono' hJm.aestronglyMeasurable hdom
  constructor
  · have h₁ := Measure.ae_ae_of_ae_prod hdom
    have h₂ := Measure.ae_ae_of_ae_prod h₁
    have h₃ := Measure.ae_ae_of_ae_prod hH.prod_right_ae
    filter_upwards [h₂, h₃, hK.prod_right_ae] with v hv hv' hv''
    rw [slab_Q_raw, norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply norm_integral_le_of_norm_le hv''
    filter_upwards [hv, hv'] with u hu hu'
    exact norm_integral_le_of_norm_le hu' hu
  · have hz := slab_pair_cancel f φ hφc hJm hJ
    have hJi : Integrable (fun p : Vel × Vel =>
        ∫ σ, J (p, σ) ∂sphereSurfaceMeasure 3)
        ((volume : Measure Vel).prod (volume : Measure Vel)) := by
      first
      | exact hJ.integral_prod_left
      | exact hJ.integral_prod_right
    have he : (∫ v : Vel, ∫ u : Vel, ∫ σ, J ((v, u), σ) ∂sphereSurfaceMeasure 3) = 0 :=
      (integral_prod _ hJi).symm.trans ((integral_prod _ hJ).symm.trans hz)
    calc
      _ = ∫ v : Vel, (1 / 4 : ℝ) *
          ∫ u : Vel, ∫ σ, J ((v, u), σ) ∂sphereSurfaceMeasure 3 := by
        apply integral_congr_ae
        exact Eventually.of_forall fun v => slab_Q_raw f φ v
      _ = 0 := by rw [integral_const_mul, he, mul_zero]

set_option maxHeartbeats 800000 in
private lemma slab_one_conserved {T L ε d A : ℝ} (hL : 0 < L)
    (hd : 0 < d) (hA : 0 < A) {F : SlabField}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hp : IsSpatiallyPeriodic L F) (hs : IsSignedIntegralSolOn ε 0 T F)
    (hb : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |F s p.1 p.2| ≤ A * Real.exp (-d * ‖p.2‖ ^ 2))
    {φ : Vel → ℝ} (hφm : Measurable φ)
    (hφ : ∀ v, |φ v| ≤ 1 + ‖v‖ ^ 2)
    (hφc : ∀ v u σ : Vel, ‖σ‖ = 1 →
      φ (elasticPostVel v u σ) + φ (elasticPostVelStar v u σ) = φ v + φ u)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, φ v * F t x v) =
      ∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, φ v * F 0 x v := by
  obtain ⟨k, hkm, hk, hcoll⟩ := slab_collision_observable hd hA hφm hφ hφc
  let U := fun p : ℝ × ℝ × Vel => φ p.2.2 * F p.1 p.2.1 p.2.2
  let V := fun p : ℝ × ℝ × Vel =>
    φ p.2.2 * boltzmannQ (F p.1 p.2.1) (F p.1 p.2.1) p.2.2
  have hUm : Measurable U := (hφm.comp measurable_snd.snd).mul hm
  have hVm : Measurable V := (hφm.comp measurable_snd.snd).mul (slab_Q_meas hm)
  have hlocal (s : ℝ) (hs' : s ∈ Icc 0 t) :
      ∀ᵐ x : ℝ, (∀ᵐ v : Vel, ‖V (s, x, v)‖ ≤ k v) ∧
        (∫ v : Vel, V (s, x, v)) = 0 := by
    have hh : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure Vel)),
        |F s p.1 p.2| ≤ A * Real.exp (-d * ‖p.2‖ ^ 2) :=
      hb s ⟨hs'.1, hs'.2.trans ht.2⟩
    filter_upwards [Measure.ae_ae_of_ae_prod hh] with x hx
    have hfx : Measurable (F s x) :=
      hm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    exact hcoll (F s x) hfx hx
  refine slab_transport_balance (ε := ε) hL ht.1 U V hUm hVm ?_ ?_
    ((slab_gaussian_integrable hd).const_mul A) hk hkm ?_ ?_ ?_ ?_
  · intro s x v
    change φ v * F s (x + L) v = φ v * F s x v
    rw [hp]
  · intro s x v
    have he : F s (x + L) = F s x := funext (hp s x)
    change φ v * boltzmannQ (F s (x + L)) (F s (x + L)) v =
      φ v * boltzmannQ (F s x) (F s x) v
    rw [he]
  · intro s hs'
    filter_upwards [hb s ⟨hs'.1, hs'.2.trans ht.2⟩] with p h
    exact slab_gaussian_observable hA.le hφ h
  · intro s hs'
    have hv : Measurable (fun p : ℝ × Vel => V (s, p)) :=
      hVm.comp (measurable_const.prodMk measurable_id)
    apply slab_ae_product (m := (volume : Measure ℝ)) (n := (volume : Measure Vel))
    · exact measurableSet_le hv.norm (hkm.comp measurable_snd)
    · filter_upwards [hlocal s hs'] with x hx
      exact hx.1
  · intro s hs'
    filter_upwards [hlocal s hs'] with x hx
    exact hx.2
  · filter_upwards [hs t ht] with p h
    dsimp only [U, V]
    rw [h, sub_zero, mul_add, mul_left_comm (φ p.2) ε⁻¹,
      intervalIntegral.integral_const_mul]
    
private lemma slab_conservation {Ubar : EulerState} (hU : Ubar.IsPhysical)
    {q : ℝ} (hq1 : 1 / (4 * Ubar.temp) < q) (hq2 : q < 1 / (2 * Ubar.temp))
    {T L ε B : ℝ} (hT : 0 < T) (hL : 0 < L) (hε : 0 < ε)
    (hB : 0 ≤ B) {F : SlabField}
    (hm : Measurable (fun p : ℝ × ℝ × Vel => F p.1 p.2.1 p.2.2))
    (hp : IsSpatiallyPeriodic L F) (hs : IsSignedIntegralSolOn ε 0 T F)
    (hb : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - localMaxwellian Ubar p.2| ≤ B) :
    ∀ t ∈ Icc 0 T,
      (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, F t x v) =
        (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, F 0 x v) ∧
      (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * F t x v) =
        (∫ x in Icc (-(L / 2)) (L / 2), ∫ v : Vel, v 0 * F 0 x v) ∧
      (∫ x in Icc (-(L / 2)) (L / 2),
          ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F t x v) =
        (∫ x in Icc (-(L / 2)) (L / 2),
          ∫ v : Vel, (1 / 2 : ℝ) * ‖v‖ ^ 2 * F 0 x v) := by
  obtain ⟨d, hd, A, hA, hgauss⟩ := slab_gaussian_bound hU hq1 hq2 hB
  have hg : ∀ s ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      |F s p.1 p.2| ≤ A * Real.exp (-d * ‖p.2‖ ^ 2) := by
    intro s hs'
    filter_upwards [hb s hs'] with p h
    exact hgauss _ _ h
  intro t ht
  refine ⟨?_, ?_, ?_⟩
  · have hh := slab_one_conserved hL hd hA hm hp hs hg
      (φ := fun _ => 1) measurable_const
      (fun v => by simp [sq_nonneg]) (fun _ _ _ _ => rfl) ht
    simpa only [one_mul] using hh
  · apply slab_one_conserved hL hd hA hm hp hs hg
      (φ := fun v => v 0) slab_coord_meas _ _ ht
    · intro v
      have hv : |v 0| ≤ ‖v‖ := by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 3)
      nlinarith [sq_nonneg (‖v‖ - 1 / 2)]
    · intro v u σ _
      have hh := congrArg (fun z : Vel => z 0)
        (elasticPostVel_add_elasticPostVelStar v u σ)
      exact hh
  · apply slab_one_conserved hL hd hA hm hp hs hg
      (φ := fun v => (1 / 2 : ℝ) * ‖v‖ ^ 2) (by fun_prop) _ _ ht
    · intro v
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg ‖v‖]
    · intro v u σ hσ
      linarith [norm_sq_elasticPostVel_add_norm_sq v u hσ]

private lemma slab_defect_bounds {C M γ T κ L ε : ℝ}
    (hC : 0 < C) (hM : 0 ≤ M) (hsmall : M ≤ 1 / (4 * C))
    (hγ : 0 < γ) (hT : 0 < T) (hκ : 0 < κ) (hL : 0 < L)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hκL : 2 ≤ κ * L) :
    let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
    4 * slabRadius C M γ T κ L ε ≤ M * E ∧ E ≤ 1 / 2 := by
  dsimp only
  have hcoeff : 4 * C * M ^ 2 ≤ M := by
    have h := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp hsmall
    have hh := mul_le_mul_of_nonneg_right h hM
    nlinarith only [hh]
  have hgap : 1 ≤ (γ * T + κ / 4 * L + 1 / 2) / ε := by
    apply (le_div_iff₀ hε).mpr
    have hz : 0 < γ * T := mul_pos hγ hT
    linarith
  have hexp : Real.exp (-((γ * T + 2 * (κ / 4) * L + 1) / ε)) ≤
      Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε)) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ hε.le
    linarith [mul_pos hκ hL]
  constructor
  · unfold slabRadius
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul hcoeff hexp (Real.exp_pos _).le hM
  · have hh : 2 ≤ Real.exp ((γ * T + κ / 4 * L + 1 / 2) / ε) := by
      linarith [Real.add_one_le_exp ((γ * T + κ / 4 * L + 1 / 2) / ε)]
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hh

/-- **Theorem 4.1 (Nonlinear periodic-slab defect contraction on $\mathbb{T}^1_L$, Parts (i)–(ii), eqs. 4.5–4.7).** -/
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
  dsimp only
  let μ := localMaxwellian Ubar
  let κ := nuLowerConst Ubar / 2
  have hκ : 0 < κ := div_pos (nuLowerConst_pos hU) (by norm_num)
  obtain ⟨ρ, hρ, hnonneg⟩ := prop_nonneg hU hq1 hq2
  obtain ⟨B, hB, huniq⟩ := slab_interior_unique hU hq1 hq2
  obtain ⟨γ, hγ, C, hC, M₀, hM₀, hop⟩ := slab_operator hU hq1 hq2
  let δ := min ρ B
  let Mmax := min (δ / 4) (min M₀ (1 / (4 * C)))
  have hδ : 0 < δ := lt_min hρ hB
  have hmax : 0 < Mmax := by
    dsimp [Mmax]
    positivity
  have hsmall : 4 * Mmax ≤ δ := by
    have h : Mmax ≤ δ / 4 := min_le_left _ _
    linarith
  refine ⟨γ, hγ, δ, hδ, Mmax, hmax, C, hC, 4, by norm_num, hsmall, ?_⟩
  intro Λ R T L ε M hΛ hR hT hε hε1 hM hMmax hbox
  intro g hgm hgsol hgeven hgsupp hgb
  have hM₁ : M ≤ M₀ :=
    hMmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hM₂ : M ≤ 1 / (4 * C) :=
    hMmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hMδ : 4 * M ≤ δ := by linarith
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδB : δ ≤ B := min_le_right _ _
  obtain ⟨hL, hRL, hκL, hgap⟩ := slab_geometry hκ hγ hΛ hR hT hbox
  let A : SlabField := fun t x v => μ v + periodizedSum L g t x v
  let w := slabWeight q Ubar.bulkVel γ T ε
  let ξ := slabRadius C M γ T κ L ε
  let E := Real.exp (-((γ * T + κ / 4 * L + 1 / 2) / ε))
  have hw : ∀ t v, 0 < w t v :=
    fun _ _ => mul_pos (Real.exp_pos _) (slab_weight_pos _ _ _)
  have hξ : 0 ≤ ξ := by
    dsimp [ξ, slabRadius]
    positivity
  have hξE : 4 * ξ ≤ M * E ∧ E ≤ 1 / 2 :=
    slab_defect_bounds hC hM hM₂ hγ hT hκ hL hε hε1 hκL
  obtain ⟨P, hA, hreg, hseed, hcontr, hfixed⟩ :=
    hop hΛ hR hT hε hε1 hM hM₁ hbox hgm hgsol hgeven hgsupp hgb
  obtain ⟨F, hF, hclose, hfix⟩ := slab_picard hw hξ A P hA hreg hseed hcontr
  obtain ⟨hsol, hinit⟩ := hfixed F hF hclose hfix
  obtain ⟨hFm, hFp, hFe⟩ := hF
  have hdefect : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - A t p.1 p.2| ≤ 4 * ξ := by
    intro t ht
    have hexp : 1 ≤ Real.exp (γ * (T - t) / ε) :=
      Real.one_le_exp_iff.mpr (div_nonneg
        (mul_nonneg hγ.le (sub_nonneg.mpr ht.2)) hε.le)
    filter_upwards [slab_near_symm hclose t ht] with p hp
    have hle : weightQ q Ubar.bulkVel p.2 ≤ w t p.2 := by
      change weightQ q Ubar.bulkVel p.2 ≤
        Real.exp (γ * (T - t) / ε) * weightQ q Ubar.bulkVel p.2
      exact le_mul_of_one_le_left (slab_weight_pos _ _ _).le hexp
    exact (mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans hp
  have htail := slab_period_tail hκ hΛ hL hε hε1 hM hκL hgap hgb
  have hcompare : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
      weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - (μ p.2 + g t p.1 p.2)| ≤
        4 * M * E := by
    intro t ht
    filter_upwards [hdefect t ht, htail t ht] with p hd htailp
    intro hx
    have hh : weightQ q Ubar.bulkVel p.2 *
        |A t p.1 p.2 - (μ p.2 + g t p.1 p.2)| ≤ 3 * M * E := by
      simpa only [A, add_sub_add_left_eq_sub] using htailp hx
    apply le_trans
      (slab_weight_triangle (b := A t p.1 p.2) (slab_weight_pos _ _ _).le)
    linarith [hξE.1]
  have hbound : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ 4 * M := by
    intro t ht
    apply slab_periodic_extend (t := t) hL hFp
      (P := fun v a => weightQ q Ubar.bulkVel v * |a - μ v| ≤ 4 * M)
    filter_upwards [hcompare t ht, hgb t ht] with p hc hg
    intro hx
    have hh : weightQ q Ubar.bulkVel p.2 *
        |(μ p.2 + g t p.1 p.2) - μ p.2| ≤ M := by
      rw [add_sub_cancel_left]
      exact slab_cone_bound hκ hε hM hg
    apply le_trans
      (slab_weight_triangle (b := μ p.2 + g t p.1 p.2) (slab_weight_pos _ _ _).le)
    have he := mul_le_mul_of_nonneg_left hξE.2 hM
    linarith [hc hx]
  have hA0 : ∀ᵐ p : ℝ × Vel, 0 ≤ A 0 p.1 p.2 :=
    slab_initial_nonneg hL hRL (localMaxwellian_pos hU)
      (hgsol.1 0 ⟨le_rfl, hT.le⟩) hgsupp
  have hF0 : ∀ᵐ p : ℝ × Vel, 0 ≤ F 0 p.1 p.2 := by
    filter_upwards [hinit, hA0] with p hp ha
    exact hp.symm ▸ ha
  have hρbound : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      weightQ q Ubar.bulkVel p.2 * |F t p.1 p.2 - μ p.2| ≤ ρ := by
    intro t ht
    filter_upwards [hbound t ht] with p hp
    exact hp.trans (hMδ.trans hδρ)
  have hmild : IsMildSolOn ε 0 T F :=
    ⟨hnonneg hL hT hε hε1 hFm hFp hsol hF0 hρbound, hsol⟩
  have hpart1_per : IsSpatiallyPeriodic L A := (slab_periodized_regular hgm hgeven L).2.1
  have hpart1_init : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
      A 0 p.1 p.2 = μ p.2 + g 0 p.1 p.2 := by
    filter_upwards [slab_all_shifts hgsupp L] with p hp hx
    dsimp only [A, periodizedSum]
    congr 1
    have hzero : ∀ k : ℤ, k ≠ 0 → g 0 (p.1 - (k : ℝ) * L) p.2 = 0 := by
      intro k hk
      apply hp k
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk
      have h1 : |p.1 - (k : ℝ) * L| ≥ |(k : ℝ) * L| - |p.1| := by
        have := abs_sub_abs_le_abs_sub ((k : ℝ) * L) p.1
        rw [abs_sub_comm] at this
        linarith
      rw [abs_mul, abs_of_pos hL] at h1
      nlinarith
    rw [tsum_eq_single (0 : ℤ) hzero]
    simp
  have hpart1_sum : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
      Summable (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ∧
      (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ≤ 3 * M ∧
      weightQ q Ubar.bulkVel p.2 * |periodizedSum L g t p.1 p.2| ≤ 3 * M := by
    intro t ht
    have hbase : ∀ᵐ p : ℝ × Vel, |p.1| ≤ L / 2 →
        Summable (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ∧
        (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ≤ 3 * M := by
      filter_upwards [slab_all_shifts (hgb t ht) L] with p hp hx
      let f := fun k : ℤ => g t (p.1 - (k : ℝ) * L) p.2
      let A0 := M * E
      have hA0 : 0 ≤ A0 := mul_nonneg hM (Real.exp_pos _).le
      have hf : ∀ k : ℤ, k ≠ 0 →
          weightQ q Ubar.bulkVel p.2 * |f k| ≤ A0 * (1 / 3 : ℝ) ^ (k.natAbs - 1) := by
        intro k hk
        have hi := slab_image_decay hκ hΛ hL hε hε1 hκL hgap ht.2 hx hk
        have hj := mul_le_mul_of_nonneg_left hi hM
        rw [← mul_assoc] at hj
        exact (hp k).trans hj
      have hw0 : 0 < weightQ q Ubar.bulkVel p.2 := slab_weight_pos _ _ _
      have hall (s : Finset ℤ) :
          ∑ k ∈ s, weightQ q Ubar.bulkVel p.2 * |f k| ≤ 3 * A0 + weightQ q Ubar.bulkVel p.2 * |f 0| := by
        by_cases hs : 0 ∈ s
        · rw [← Finset.sum_erase_add _ _ hs, ← Finset.mul_sum]
          linarith [slab_finite_tail (s.erase 0) (Finset.notMem_erase _ _) f hA0 hf]
        · rw [← Finset.mul_sum]
          linarith [slab_finite_tail s hs f hA0 hf, mul_nonneg hw0.le (abs_nonneg (f 0))]
      have hsum : Summable (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |f k|) :=
        summable_of_sum_le (fun _ => mul_nonneg hw0.le (abs_nonneg _)) hall
      have h0 : weightQ q Ubar.bulkVel p.2 * |f 0| ≤ M := by
        have h0' := hp 0
        simp only [Int.cast_zero, zero_mul, sub_zero] at h0'
        simpa only [f, Int.cast_zero, zero_mul, sub_zero] using slab_cone_bound hκ hε hM h0'
      have htsum : (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |f k|) ≤ 3 * M := by
        have hle := hsum.tsum_le_of_sum_le hall
        have hA0_le : A0 ≤ M * (1 / 2) := mul_le_mul_of_nonneg_left hξE.2 hM
        linarith
      exact ⟨hsum, htsum⟩
    filter_upwards [slab_all_shifts hbase L] with p hp
    let m : ℤ := ⌊(p.1 + L / 2) / L⌋
    have hm1 : (m : ℝ) * L ≤ p.1 + L / 2 := (le_div_iff₀ hL).mp (Int.floor_le _)
    have hm2 : p.1 + L / 2 < ((m : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one _)
    have hxm : |p.1 - (m : ℝ) * L| ≤ L / 2 := by rw [abs_le]; constructor <;> linarith
    obtain ⟨hsm, htm⟩ := hp m hxm
    have hshift : (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) =
        (fun k : ℤ => weightQ q Ubar.bulkVel p.2 *
          |g t ((p.1 - (m : ℝ) * L) - (k : ℝ) * L) p.2|) ∘ (Equiv.subRight m) := by
      ext k
      simp only [Function.comp_apply, Equiv.subRight_apply, Int.cast_sub]
      ring_nf
    have hsum : Summable (fun k : ℤ => weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) := by
      rw [hshift]
      exact (Equiv.subRight m).summable_iff.mpr hsm
    have htsum : (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) ≤ 3 * M := by
      have heq : (∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (k : ℝ) * L) p.2|) =
          ∑' k : ℤ, weightQ q Ubar.bulkVel p.2 * |g t (p.1 - (m : ℝ) * L - (k : ℝ) * L) p.2| := by
        rw [← Equiv.tsum_eq (Equiv.addRight m)]
        refine tsum_congr fun k => ?_
        change weightQ q Ubar.bulkVel p.2 * |g t (p.1 - ((k + m : ℤ) : ℝ) * L) p.2| = _
        rw [Int.cast_add]
        ring_nf
      rw [heq]
      exact htm
    have hwg : weightQ q Ubar.bulkVel p.2 * |periodizedSum L g t p.1 p.2| ≤ 3 * M := by
      have hw0 : 0 < weightQ q Ubar.bulkVel p.2 := slab_weight_pos _ _ _
      have hsum_abs : Summable (fun k : ℤ => ‖g t (p.1 - (k : ℝ) * L) p.2‖) := by
        have := hsum.mul_left (weightQ q Ubar.bulkVel p.2)⁻¹
        refine this.congr fun k => ?_
        rw [Real.norm_eq_abs, ← mul_assoc, inv_mul_cancel₀ hw0.ne', one_mul]
      have htri : |periodizedSum L g t p.1 p.2| ≤ ∑' k : ℤ, |g t (p.1 - (k : ℝ) * L) p.2| := by
        simpa only [periodizedSum, Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_abs
      have hmul := mul_le_mul_of_nonneg_left htri hw0.le
      rw [← tsum_mul_left] at hmul
      exact hmul.trans htsum
    exact ⟨hsum, htsum, hwg⟩
  refine ⟨hpart1_per, hpart1_init, hpart1_sum, F, hFm, hFp, hmild, hFe, hinit, ?_, hcompare, ?_, ?_⟩
  · intro t ht
    filter_upwards [hbound t ht, hdefect t ht] with p hb hd
    refine ⟨hb, ?_⟩
    simpa only [ξ, slabRadius, mul_assoc] using hd
  · intro G hGm hGp hGs hGi hGb
    have hG0 : ∀ᵐ p : ℝ × Vel, 0 ≤ G 0 p.1 p.2 := by
      filter_upwards [hGi, hA0] with p hp ha
      exact hp.symm ▸ ha
    have hGρ : ∀ t ∈ Icc 0 T, ∀ᵐ p : ℝ × Vel,
        weightQ q Ubar.bulkVel p.2 * |G t p.1 p.2 - μ p.2| ≤ ρ := by
      intro t ht
      filter_upwards [hGb t ht] with p hp
      exact hp.trans hδρ
    have hGmild : IsMildSolOn ε 0 T G :=
      ⟨hnonneg hL hT hε hε1 hGm hGp hGs hG0 hGρ, hGs⟩
    have heq : ∀ᵐ p : ℝ × Vel, G 0 p.1 p.2 = F 0 p.1 p.2 := by
      filter_upwards [hGi, hinit] with p hg hf
      exact hg.trans hf.symm
    apply huniq hT hε hε1 hGm hFm hGmild hmild heq
    · intro t ht
      filter_upwards [hGb t ht] with p hp
      exact hp.trans hδB
    · intro t ht
      filter_upwards [hbound t ht] with p hp
      exact hp.trans (hMδ.trans hδB)
  · exact slab_conservation hU hq1 hq2 hT hL hε
      (show 0 ≤ 4 * M by positivity) hFm hFp hsol hbound

end HardSphereEuler
