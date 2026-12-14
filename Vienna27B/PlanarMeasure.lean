module

public import Vienna27B.PlanarSlice

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Set
open scoped Real ENNReal

namespace Vienna27B

def complexPoint (p : ℝ × ℝ) := (p.1:ℂ) + p.2 * Complex.I

def planeProjection (t : ℝ) (z : ℂ) := z.re + t*z.im

theorem measurable_complexPoint : Measurable complexPoint := by
  unfold complexPoint
  fun_prop

theorem measurable_planeProjection (t : ℝ) : Measurable (planeProjection t) := by
  unfold planeProjection
  fun_prop

theorem lintegral_affine {t : ℝ} (ht : t ≠ 0) (a : ℝ) {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ b, f b) = ∫⁻ r, ENNReal.ofReal |t⁻¹| * f ((r-a)/t) := by
  let g := fun r : ℝ => f (r/t)
  have hg : Measurable g := hf.comp (measurable_id.div_const _)
  calc
    _ = ∫⁻ b, g (t*b) := by simp [g, mul_div_cancel_left₀ _ ht]
    _ = ∫⁻ r, g r ∂Measure.map (fun b => t*b) volume :=
      (lintegral_map hg (by fun_prop)).symm
    _ = _ := by
      rw [Real.map_volume_mul_left ht, lintegral_smul_measure,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      simp only [smul_eq_mul]
      exact congrArg (fun u => ENNReal.ofReal |t⁻¹| * u) (lintegral_sub_right_eq_self g a).symm

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {t M : ℝ}

/-- The planar measure has density given by the imaginary parts of the roots
of the pencil, divided by twice pi. -/
def planeMeasure (x : ι → ℝ) (H : Matrix ι ι ℂ) : Measure ℂ :=
  Measure.map complexPoint ((volume.prod volume).withDensity
    (fun p => ENNReal.ofReal (planeDensity x H p)))

theorem planeMeasure_supported (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) :
    ∀ᵐ z ∂planeMeasure x H, z ∈ stripCompact M (M + entrySum H) := by
  have hm : Measurable (fun p => ENNReal.ofReal (planeDensity x H p)) :=
    (planeDensity_measurable x H).ennreal_ofReal
  rw [planeMeasure, ae_map_iff (p := fun z => z ∈ stripCompact M (M + entrySum H)) measurable_complexPoint.aemeasurable
    (stripCompact_isCompact _ _).measurableSet, ae_withDensity_iff hm]
  have ha : ∀ᵐ p : ℝ × ℝ ∂volume.prod volume, ∀ i, (p.1:ℂ) ≠ x i :=
    Measure.quasiMeasurePreserving_fst.ae (ae_avoid (fun i => (x i:ℂ)))
  filter_upwards [ha] with p hp
  intro hn
  have h₁ : |p.1| ≤ M := by
    by_contra! hh
    exact hn (by simp only [planeDensity, pencil_support hx (hermitian_shift h p.2) hh, zero_div, ENNReal.ofReal_zero])
  have h₂ : |p.2| ≤ entrySum H := by
    by_contra! hh
    exact hn (by simp only [planeDensity, pencil_vertical_support hp h hh, zero_div, ENNReal.ofReal_zero])
  have he : (complexPoint p).re = p.1 := by simp [complexPoint]
  have hi : (complexPoint p).im = p.2 := by simp [complexPoint]
  apply stripCompact_mem.mpr
  rw [he]
  exact ⟨(Complex.norm_le_abs_re_add_abs_im _).trans (by rw [he, hi]; exact add_le_add h₁ h₂),h₁⟩

theorem planeMeasure_projection (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ht : t ≠ 0) :
    Measure.map (planeProjection t) (planeMeasure x H) =
      volume.withDensity (fun r => ENNReal.ofReal (projectedGap x H t r)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  let d := fun p => ENNReal.ofReal (planeDensity x H p)
  have hd : Measurable d := (planeDensity_measurable x H).ennreal_ofReal
  have hg : Measurable (fun r => ENNReal.ofReal (projectedGap x H t r)) :=
    (projectedGap_continuous x h t).measurable.ennreal_ofReal
  rw [lintegral_map hf (measurable_planeProjection t), planeMeasure,
    lintegral_map (f := fun z => f (planeProjection t z)) (hf.comp (measurable_planeProjection t)) measurable_complexPoint,
    lintegral_withDensity_eq_lintegral_mul (g := fun p => f (planeProjection t (complexPoint p))) _ hd
      ((hf.comp (measurable_planeProjection t)).comp measurable_complexPoint),
    lintegral_withDensity_eq_lintegral_mul _ hg hf]
  let F := fun p : ℝ × ℝ => d p * f (p.1 + t*p.2)
  let G := fun p : ℝ × ℝ => ENNReal.ofReal (|t⁻¹| * planeDensity x H (p.1,(p.2-p.1)/t)) * f p.2
  have hm : Measurable F := hd.mul (hf.comp (by fun_prop))
  have hm' : Measurable G := by
    exact (measurable_const.mul ((planeDensity_measurable x H).comp
      (show Measurable (fun p : ℝ × ℝ => (p.1,(p.2-p.1)/t)) by fun_prop))).ennreal_ofReal.mul
      (hf.comp measurable_snd)
  have he : (∫⁻ p, F p ∂volume.prod volume) = ∫⁻ p, G p ∂volume.prod volume := by
    rw [lintegral_prod _ hm.aemeasurable, lintegral_prod _ hm'.aemeasurable]
    refine lintegral_congr fun a => ?_
    rw [lintegral_affine ht a (show Measurable (fun b => F (a,b)) from
      hm.comp (measurable_const.prodMk measurable_id))]
    refine lintegral_congr fun r => ?_
    simp only [F, G, d, ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ ht,
      add_sub_cancel, mul_assoc]
  have he' : d * ((f ∘ planeProjection t) ∘ complexPoint) = F := by
    funext p
    simp [F, planeProjection, complexPoint]
  change (∫⁻ p, (d * ((f ∘ planeProjection t) ∘ complexPoint)) p ∂volume.prod volume) = _
  rw [he', he, lintegral_prod_symm _ hm'.aemeasurable]
  refine lintegral_congr fun r => ?_
  have hm'' : Measurable (fun a => ENNReal.ofReal (|t⁻¹| * planeDensity x H (a,(r-a)/t))) :=
    (measurable_const.mul ((planeDensity_measurable x H).comp
      (show Measurable (fun a : ℝ => (a,(r-a)/t)) by fun_prop))).ennreal_ofReal
  have hn : 0 ≤ᵐ[volume] (fun a => |t⁻¹| * planeDensity x H (a,(r-a)/t)) :=
    Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (planeDensity_nonneg ..)
  obtain ⟨hi,hl⟩ := projectedGap_eq hx h ht r
  simp only [G, Pi.mul_apply, lintegral_mul_const _ hm'',
    ← ofReal_integral_eq_lintegral_ofReal hi hn, hl]

theorem projectedGap_restrict (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ht : t ≠ 0)
    {L : ℝ} (hl : M + |t| * (M + entrySum H) ≤ L) :
    Measure.map (planeProjection t) (planeMeasure x H) =
      (volume.restrict (Icc (-L) L)).withDensity (fun r => ENNReal.ofReal (projectedGap x H t r)) := by
  have ha : ∀ᵐ r ∂Measure.map (planeProjection t) (planeMeasure x H), r ∈ Icc (-L) L := by
    rw [ae_map_iff (p := fun r => r ∈ Icc (-L) L)
      (measurable_planeProjection t).aemeasurable measurableSet_Icc]
    filter_upwards [planeMeasure_supported hx h] with z hz
    obtain ⟨h₁,h₂⟩ := stripCompact_mem.mp hz
    rw [mem_Icc, ← abs_le]
    refine (abs_add_le _ _).trans (le_trans ?_ hl)
    rw [abs_mul]
    exact add_le_add h₂ (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans h₁)
      (abs_nonneg _))
  conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem ha]
  rw [planeMeasure_projection hx h ht, restrict_withDensity measurableSet_Icc]

theorem planeMeasure_finite (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) :
    IsFiniteMeasure (planeMeasure x H) := by
  let L := M + |(1:ℝ)| * (M + entrySum H)
  have hi : IntegrableOn (projectedGap x H 1) (Icc (-L) L) :=
    (projectedGap_continuous x h 1).continuousOn.integrableOn_compact isCompact_Icc
  have hf : IsFiniteMeasure (Measure.map (planeProjection 1) (planeMeasure x H)) := by
    rw [projectedGap_restrict hx h one_ne_zero (L := L) le_rfl]
    exact isFiniteMeasure_withDensity (Integrable.lintegral_lt_top hi).ne
  exact Measure.isFiniteMeasure_of_map (measurable_planeProjection 1).aemeasurable

theorem integral_projection (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ht : t ≠ 0)
    {L : ℝ} (hl : M + |t| * (M + entrySum H) ≤ L) (hL : 0 ≤ L) {f : ℝ → ℂ} (hf : Continuous f) :
    (∫ z, f (planeProjection t z) ∂planeMeasure x H) =
      ∫ r in (-L)..L, (projectedGap x H t r : ℂ) * f r := by
  rw [← integral_map (measurable_planeProjection t).aemeasurable hf.aestronglyMeasurable,
    projectedGap_restrict hx h ht hl,
    integral_withDensity_eq_integral_toReal_smul
      (projectedGap_continuous x h t).measurable.ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f,
    intervalIntegral.integral_of_le (by linarith : -L ≤ L),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]
  simp only [ENNReal.toReal_ofReal (projectedGap_nonneg hx h ht _), Complex.real_smul]

end Vienna27B
