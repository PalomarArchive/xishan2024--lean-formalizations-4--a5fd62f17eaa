module

public import Vienna27B.AbelKernel
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Prod

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology ENNReal

namespace Vienna27B

/-- The endpoint kernel, split into its two secant components. -/
def boundarySecant (x : ℝ) : ℂ :=
  (Real.cos (Real.pi*x/2) : ℂ)⁻¹ + Complex.I * (Real.cos (Real.pi*(1-x)/2) : ℂ)⁻¹

/-- Length of the section `{s : a < s ≤ b, c < s+x ≤ d}`. -/
def rectangleSectionLength (a b c d x : ℝ) : ℝ :=
  max 0 (min b (d-x) - max a (c-x))

theorem continuous_rectangleSectionLength (a b c d : ℝ) :
    Continuous (rectangleSectionLength a b c d) := by
  unfold rectangleSectionLength
  fun_prop

theorem rectangleSectionLength_nonneg (a b c d x : ℝ) :
    0 ≤ rectangleSectionLength a b c d x := le_max_left _ _

theorem rectangleSectionLength_le {a b c d x : ℝ} (ha : 0 ≤ a) (hbc : b ≤ c)
    (hd : d ≤ 1) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    rectangleSectionLength a b c d x ≤ min x (1-x) := by
  unfold rectangleSectionLength
  apply max_le
  · exact le_min hx₀ (sub_nonneg.mpr hx₁)
  · apply le_min
    · linarith [min_le_left b (d-x), le_max_right a (c-x)]
    · linarith [min_le_right b (d-x), le_max_left a (c-x)]

theorem rectangleSectionLength_eq_zero_outside {a b c d x : ℝ}
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) (hx : x ∉ Ioo (0 : ℝ) 1) :
    rectangleSectionLength a b c d x = 0 := by
  unfold rectangleSectionLength
  apply max_eq_left
  by_cases hx₀ : 0 < x
  · have hx₁ : 1 ≤ x := le_of_not_gt (fun h => hx ⟨hx₀,h⟩)
    linarith [min_le_right b (d-x), le_max_left a (c-x)]
  · have hx' : x ≤ 0 := le_of_not_gt hx₀
    linarith [min_le_left b (d-x), le_max_right a (c-x)]

theorem rectangleSection_realVolume (a b c d x : ℝ) :
    (volume (Ioc a b ∩ Ioc (c-x) (d-x))).toReal =
      rectangleSectionLength a b c d x := by
  have h : Ioc a b ∩ Ioc (c-x) (d-x) = Ioc (max a (c-x)) (min b (d-x)) := by
    ext y
    simp only [mem_inter_iff, mem_Ioc, max_lt_iff, le_min_iff]
    tauto
  rw [h, Real.volume_Ioc]
  unfold rectangleSectionLength
  by_cases hz : 0 ≤ min b (d-x) - max a (c-x)
  · rw [ENNReal.toReal_ofReal hz, max_eq_right hz]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hz), ENNReal.toReal_zero,
      max_eq_left (le_of_not_ge hz)]

private theorem measurable_abelPartitionKernel (r : ℝ) :
    Measurable (abelPartitionKernel r) := by
  unfold abelPartitionKernel phase
  fun_prop

/-- Dominated Abel convergence for any measurable cross-interval section
bounded by its maximum available length. This is the integrated, rather
than just pointwise, boundary limit. -/
theorem tendsto_integral_abel_of_section (ℓ : ℝ → ℝ) (hm : Measurable ℓ)
    (h₀ : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ ℓ x)
    (h₁ : ∀ x ∈ Ioo (0 : ℝ) 1, ℓ x ≤ min x (1-x)) :
    Tendsto (fun r : ℝ => ∫ x in Ioo (0 : ℝ) 1, (ℓ x : ℂ) * abelPartitionKernel r x)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (ℓ x : ℂ) * boundarySecant x)) := by
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
  · exact Eventually.of_forall (fun r =>
      ((Complex.continuous_ofReal.measurable.comp hm).mul
        (measurable_abelPartitionKernel r)).aestronglyMeasurable)
  · have hr : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, (1/2 : ℝ) ≤ r := by
      exact (eventually_ge_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hr] with r hr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hh := abelPartitionKernel_section_bound hr hx.1 hx.2
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h₀ x hx)]
    exact (mul_le_mul_of_nonneg_right (h₁ x hx) (norm_nonneg _)).trans hh
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact tendsto_const_nhds.mul (tendsto_abelPartitionKernel hx.1 hx.2)

/-- The integrated boundary limit for the actual section of any two
disjoint ordered subintervals of `[0,1]`. -/
theorem tendsto_integral_abel_rectangle_section {a b c d : ℝ}
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) :
    Tendsto (fun r : ℝ => ∫ x in Ioo (0 : ℝ) 1,
      (rectangleSectionLength a b c d x : ℂ) * abelPartitionKernel r x)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1,
        (rectangleSectionLength a b c d x : ℂ) * boundarySecant x)) :=
  tendsto_integral_abel_of_section _ (continuous_rectangleSectionLength _ _ _ _).measurable
    (fun x _ => rectangleSectionLength_nonneg _ _ _ _ x)
    (fun _ hx => rectangleSectionLength_le ha hbc hd hx.1.le hx.2.le)


/-- Rectangle integrand in the original two time coordinates. -/
def rectangleDifferenceIntegrand (a b c d : ℝ) (f : ℝ → ℂ) : ℝ × ℝ → ℂ :=
  (Ioc a b ×ˢ Ioc c d).indicator (fun p => f (p.2-p.1))

/-- Shearing and Fubini identify the double-integral contribution with the
one-dimensional integral weighed by its exact section length. -/
theorem rectangleDifference_integral (a b c d : ℝ) (f : ℝ → ℂ)
    (hf : Integrable (rectangleDifferenceIntegrand a b c d f)
      ((volume : Measure ℝ).prod volume)) :
    (∫ p, rectangleDifferenceIntegrand a b c d f p ∂(volume : Measure ℝ).prod volume) =
      ∫ x : ℝ, (rectangleSectionLength a b c d x : ℂ) * f x := by
  let μ : Measure ℝ := volume
  let g := rectangleDifferenceIntegrand a b c d f
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  have hpres : MeasurePreserving e (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add μ μ
  have hfg : Integrable (fun p => g (e p)) (μ.prod μ) :=
    (hpres.integrable_comp_emb e.measurableEmbedding).mpr hf
  change (∫ p, g p ∂μ.prod μ) = _
  rw [← hpres.integral_comp' g, integral_prod_symm _ hfg]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    have heqs : (fun s : ℝ => g (e (s,x))) =
        (Ioc a b ∩ Ioc (c-x) (d-x)).indicator (fun _ => f x) := by
      funext s
      have he : e (s,x) = (s,s+x) := rfl
      have hdif : s+x-s = x := by ring
      rw [he]
      unfold g rectangleDifferenceIntegrand
      have hmem : (s,s+x) ∈ Ioc a b ×ˢ Ioc c d ↔ s ∈ Ioc a b ∩ Ioc (c-x) (d-x) := by
        simp only [mem_prod, mem_inter_iff, mem_Ioc]
        constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact
          ⟨⟨h₁,h₂⟩,⟨by linarith,by linarith⟩⟩
      by_cases hs : s ∈ Ioc a b ∩ Ioc (c-x) (d-x)
      · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, hdif]
      · rw [indicator_of_notMem (hmem.not.mpr hs), indicator_of_notMem hs]
    change (∫ s, g (e (s,x)) ∂μ) = (rectangleSectionLength a b c d x : ℂ) * f x
    rw [heqs, integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc),
      setIntegral_const]
    change ((volume (Ioc a b ∩ Ioc (c-x) (d-x))).toReal : ℝ) • f x = _
    rw [rectangleSection_realVolume]
    rfl)

/-- For an ordered pair of subintervals in the unit interval, the real-line
section integral is supported in the open unit interval. -/
theorem rectangleDifference_integral_unit {a b c d : ℝ} (f : ℝ → ℂ)
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1)
    (hf : Integrable (rectangleDifferenceIntegrand a b c d f)
      ((volume : Measure ℝ).prod volume)) :
    (∫ p, rectangleDifferenceIntegrand a b c d f p ∂(volume : Measure ℝ).prod volume) =
      ∫ x in Ioo (0 : ℝ) 1, (rectangleSectionLength a b c d x : ℂ) * f x := by
  rw [rectangleDifference_integral _ _ _ _ _ hf,
    ← integral_indicator measurableSet_Ioo]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => by
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      change (rectangleSectionLength a b c d x : ℂ) * f x = 0
      rw [rectangleSectionLength_eq_zero_outside ha hbc hd hx, Complex.ofReal_zero, zero_mul])


private theorem rectangleDifference_shear_apply (a b c d : ℝ) (f : ℝ → ℂ) (s x : ℝ) :
    rectangleDifferenceIntegrand a b c d f (MeasurableEquiv.shearAddRight ℝ (s,x)) =
      (Ioc a b ∩ Ioc (c-x) (d-x)).indicator (fun _ => f x) s := by
  change rectangleDifferenceIntegrand a b c d f (s,s+x) = _
  unfold rectangleDifferenceIntegrand
  have hmem : (s,s+x) ∈ Ioc a b ×ˢ Ioc c d ↔ s ∈ Ioc a b ∩ Ioc (c-x) (d-x) := by
    simp only [mem_prod, mem_inter_iff, mem_Ioc]
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;> exact
      ⟨⟨h₁,h₂⟩,⟨by linarith,by linarith⟩⟩
  by_cases hs : s ∈ Ioc a b ∩ Ioc (c-x) (d-x)
  · rw [indicator_of_mem (hmem.mpr hs), indicator_of_mem hs, show s+x-s = x by ring]
  · rw [indicator_of_notMem (hmem.not.mpr hs), indicator_of_notMem hs]

/-- The one-dimensional section bound also proves integrability of the
original two-dimensional kernel, including its unregularized limit. -/
theorem rectangleDifference_integrable_of_bound {a b c d : ℝ} (f : ℝ → ℂ)
    (hm : Measurable f) (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, min x (1-x) * ‖f x‖ ≤ 2) :
    Integrable (rectangleDifferenceIntegrand a b c d f)
      ((volume : Measure ℝ).prod volume) := by
  let μ : Measure ℝ := volume
  let g := rectangleDifferenceIntegrand a b c d f
  let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := MeasurableEquiv.shearAddRight ℝ
  have hpres : MeasurePreserving e (μ.prod μ) (μ.prod μ) := measurePreserving_prod_add μ μ
  have hg : Measurable g := ((by fun_prop : Measurable (fun p : ℝ × ℝ => f (p.2-p.1)))).indicator
    (measurableSet_Ioc.prod measurableSet_Ioc)
  have hmapped : Measurable (fun p => g (e p)) := hg.comp e.measurable
  apply (hpres.integrable_comp_emb e.measurableEmbedding).mp
  apply (integrable_prod_iff' hmapped.aestronglyMeasurable).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun x => by
      simp_rw [show g (e (_, x)) = _ from rectangleDifference_shear_apply _ _ _ _ _ _ _]
      refine IntegrableOn.integrable_indicator ?_ (measurableSet_Ioc.inter measurableSet_Ioc)
      have : IsFiniteMeasure (μ.restrict (Ioc a b ∩ Ioc (c-x) (d-x))) :=
        isFiniteMeasure_restrict.mpr (calc
          μ (Ioc a b ∩ Ioc (c-x) (d-x)) ≤ μ (Ioc a b) := measure_mono inter_subset_left
          _ < ∞ := by simp [μ, Real.volume_Ioc]).ne
      exact integrable_const _)
  · have hinner (x : ℝ) : (∫ s, ‖g (e (s,x))‖ ∂μ) =
        rectangleSectionLength a b c d x * ‖f x‖ := by
      have hz (s : ℝ) : ‖g (e (s,x))‖ =
          (Ioc a b ∩ Ioc (c-x) (d-x)).indicator (fun _ => ‖f x‖) s := by
        rw [show g (e (s,x)) = _ from rectangleDifference_shear_apply _ _ _ _ _ _ _]
        by_cases hs : s ∈ Ioc a b ∩ Ioc (c-x) (d-x) <;> simp [hs]
      simp_rw [hz]
      rw [integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc), setIntegral_const]
      change (volume (Ioc a b ∩ Ioc (c-x) (d-x))).toReal * ‖f x‖ = _
      rw [rectangleSection_realVolume]
    simp_rw [hinner]
    have hh : Integrable ((Ioo (0 : ℝ) 1).indicator (fun _ => (2 : ℝ))) μ := by
      refine IntegrableOn.integrable_indicator ?_ measurableSet_Ioo
      have : IsFiniteMeasure (μ.restrict (Ioo (0 : ℝ) 1)) :=
        isFiniteMeasure_restrict.mpr (by simp [μ])
      exact integrable_const _
    apply hh.mono' (((continuous_rectangleSectionLength _ _ _ _).measurable.mul hm.norm).aestronglyMeasurable)
    exact Filter.Eventually.of_forall (fun x => by
      change ‖rectangleSectionLength a b c d x * ‖f x‖‖ ≤ (Ioo (0 : ℝ) 1).indicator (fun _ => 2) x
      rw [Real.norm_of_nonneg (mul_nonneg (rectangleSectionLength_nonneg _ _ _ _ _) (norm_nonneg _))]
      by_cases hx : x ∈ Ioo (0 : ℝ) 1
      · rw [indicator_of_mem hx]
        exact (mul_le_mul_of_nonneg_right (rectangleSectionLength_le ha hbc hd hx.1.le hx.2.le)
          (norm_nonneg _)).trans (hbound x hx)
      · rw [indicator_of_notMem hx, rectangleSectionLength_eq_zero_outside ha hbc hd hx, zero_mul])

/-- Exact Abel boundary limit of the full double integral for ordered
subintervals, including the actual unregularized rectangle integral. -/
theorem tendsto_rectangleDifference_abel {a b c d : ℝ}
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) :
    Tendsto (fun r : ℝ => ∫ p, rectangleDifferenceIntegrand a b c d (abelPartitionKernel r) p
        ∂(volume : Measure ℝ).prod volume)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ p, rectangleDifferenceIntegrand a b c d boundarySecant p
        ∂(volume : Measure ℝ).prod volume)) := by
  have Hf : Measurable boundarySecant := by unfold boundarySecant; fun_prop
  have hbound (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      min x (1-x) * ‖boundarySecant x‖ ≤ 2 := by
    have hlim : Tendsto (fun r : ℝ => min x (1-x) * ‖abelPartitionKernel r x‖)
        (𝓝[Iio (1 : ℝ)] 1) (𝓝 (min x (1-x) * ‖boundarySecant x‖)) :=
      tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp
        (tendsto_abelPartitionKernel hx.1 hx.2))
    have hr : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, (1/2 : ℝ) ≤ r :=
      (eventually_ge_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have : NeBot (𝓝[Iio (1 : ℝ)] 1) := nhdsLT_neBot_of_exists_lt ⟨(0 : ℝ), zero_lt_one⟩
    exact le_of_tendsto hlim (hr.mono fun _ hr' => abelPartitionKernel_section_bound hr' hx.1 hx.2)
  have hb := rectangleDifference_integrable_of_bound _ Hf ha hbc hd hbound
  rw [rectangleDifference_integral_unit _ ha hbc hd hb]
  apply (tendsto_integral_abel_rectangle_section ha hbc hd).congr'
  have hr : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, (1/2 : ℝ) ≤ r :=
    (eventually_ge_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hr] with r hr
  exact (rectangleDifference_integral_unit _ ha hbc hd
    (rectangleDifference_integrable_of_bound _ (measurable_abelPartitionKernel r) ha hbc hd
      (fun _ hx => abelPartitionKernel_section_bound hr hx.1 hx.2))).symm

end Vienna27B
