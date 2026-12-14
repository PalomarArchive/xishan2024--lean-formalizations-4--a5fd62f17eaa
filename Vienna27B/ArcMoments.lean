module

public import Vienna27B.CircularDensity

@[expose] public section

noncomputable section

open Real Set MeasureTheory intervalIntegral

namespace Vienna27B.RationalCertificate

variable {a b x s : ℝ}

theorem boundaryV_zero : boundaryV 0 = 0 := by rw [boundaryV, weightedPotential_zero, mul_zero]
theorem boundaryV_one : boundaryV 1 = 0 := by rw [boundaryV, weightedPotential_one, mul_zero]

theorem boundaryV_continuous : ContinuousOn boundaryV (Icc (0 : ℝ) 1) := by
  intro y hy
  exact ((show ContinuousAt (fun z => cos (π*z/2)) y by fun_prop).mul
    (weightedPotential_analytic hy).continuousAt).continuousWithinAt

theorem boundarySlope_continuous : ContinuousOn boundarySlope (Icc (0 : ℝ) 1) :=
  fun _ hx => (boundarySlope_deriv hx).continuousAt.continuousWithinAt

theorem boundarySlope_zero : boundarySlope 0 = 0 := by
  rw [boundarySlope, zero_sub, centeredSlope_neg half_mem, centeredSlope_half, neg_zero]

theorem boundarySlope_complement (hx : x ∈ Icc (0 : ℝ) 1) :
    boundarySlope (1-x) = -boundarySlope x := by
  rw [boundarySlope, show 1-x-1/2= -(x-1/2) by ring, centeredSlope_neg (shift_mem hx)]
  rfl

theorem curvature_primitive (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, boundaryCurvature y) = boundarySlope x := by
  have h (y : ℝ) (hy : y ∈ uIcc 0 x) : HasDerivAt boundarySlope (boundaryCurvature y) y := by
    rw [uIcc_of_le hx.1] at hy
    exact boundarySlope_deriv ⟨hy.1, hy.2.trans hx.2⟩
  rw [integral_eq_sub_of_hasDerivAt h (curvature_integrable le_rfl hx.1 hx.2),
    boundarySlope_zero, sub_zero]

theorem slope_primitive (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ y in (0 : ℝ)..x, boundarySlope y) = boundaryV x := by
  have hc := boundaryV_continuous.mono (Icc_subset_Icc le_rfl hx.2)
  have hs := boundarySlope_continuous.mono (Icc_subset_Icc le_rfl hx.2)
  have h (y : ℝ) (hy : y ∈ Ioo 0 x) : HasDerivAt boundaryV (boundarySlope y) y :=
    boundaryV_deriv ⟨hy.1, hy.2.trans_le hx.2⟩
  rw [integral_eq_sub_of_hasDerivAt_of_le hx.1 hc h
    (ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hx.1])), boundaryV_zero, sub_zero]

theorem arcInteraction_continuous (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Icc a b) :
    ContinuousOn (fun t => boundaryCurvature |s-t|) (Icc a b) := by
  refine boundaryCurvature_continuous.comp (by fun_prop) ?_
  intro t ht
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩⟩

theorem arcInteraction_row (ha : 0 ≤ a) (hb : b ≤ 1) (hs : s ∈ Icc a b) :
    (∫ t in a..b, boundaryCurvature |s-t|) = boundarySlope (s-a) + boundarySlope (b-s) := by
  have hc := arcInteraction_continuous ha hb hs
  have h₁ : IntervalIntegrable (fun t => boundaryCurvature |s-t|) volume a s := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.1]
    exact hc.mono (Icc_subset_Icc le_rfl hs.2)
  have h₂ : IntervalIntegrable (fun t => boundaryCurvature |s-t|) volume s b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hs.2]
    exact hc.mono (Icc_subset_Icc hs.1 le_rfl)
  have he : (∫ t in a..s, boundaryCurvature |s-t|) =
      ∫ t in a..s, boundaryCurvature (s-t) := by
    apply integral_congr
    rw [uIcc_of_le hs.1]
    intro t ht
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have he' : (∫ t in s..b, boundaryCurvature |s-t|) =
      ∫ t in s..b, boundaryCurvature (t-s) := by
    apply integral_congr
    rw [uIcc_of_le hs.2]
    intro t ht
    dsimp only
    rw [abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
  rw [← integral_add_adjacent_intervals h₁ h₂, he, he', integral_comp_sub_left,
    integral_comp_sub_right, sub_self,
    curvature_primitive ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩,
    curvature_primitive ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩]

theorem arcInteraction_zero (hs : s ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, boundaryCurvature |s-t|) = 0 := by
  rw [arcInteraction_row le_rfl le_rfl hs, sub_zero, boundarySlope_complement hs, add_neg_cancel]

theorem arcInteraction_square (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ s in a..b, ∫ t in a..b, boundaryCurvature |s-t|) = 2 * boundaryV (b-a) := by
  have he : (∫ s in a..b, ∫ t in a..b, boundaryCurvature |s-t|) =
      ∫ s in a..b, boundarySlope (s-a) + boundarySlope (b-s) := by
    apply integral_congr
    rw [uIcc_of_le hab]
    exact fun s hs => arcInteraction_row ha hb hs
  have h₁ : IntervalIntegrable (fun s => boundarySlope (s-a)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    refine boundarySlope_continuous.comp (by fun_prop) ?_
    intro s hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h₂ : IntervalIntegrable (fun s => boundarySlope (b-s)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    refine boundarySlope_continuous.comp (by fun_prop) ?_
    intro s hs
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [he, integral_add h₁ h₂, integral_comp_sub_left, integral_comp_sub_right,
    sub_self, sub_self, slope_primitive ⟨sub_nonneg.mpr hab, by linarith⟩, two_mul]

/-- The interaction with the boundary fixed at the cut, integrated over arc starts. -/
theorem arcInteraction_cut (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ a in (0 : ℝ)..1-x, ∫ t in a..a+x, boundaryCurvature t) = -2 * boundaryV x := by
  have he : (∫ a in (0 : ℝ)..1-x, ∫ t in a..a+x, boundaryCurvature t) =
      ∫ a in (0 : ℝ)..1-x, boundarySlope (a+x) - boundarySlope a := by
    apply integral_congr
    rw [uIcc_of_le (sub_nonneg.mpr hx.2)]
    intro a ha
    dsimp only
    have hu : a+x ≤ 1 := by linarith [ha.2]
    have hl : a ≤ a+x := by linarith [hx.1]
    apply integral_eq_sub_of_hasDerivAt _ (curvature_integrable ha.1 hl hu)
    intro t ht
    rw [uIcc_of_le hl] at ht
    exact boundarySlope_deriv ⟨ha.1.trans ht.1, ht.2.trans hu⟩
  have h₁ : IntervalIntegrable (fun a => boundarySlope (a+x)) volume 0 (1-x) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le (sub_nonneg.mpr hx.2)]
    refine boundarySlope_continuous.comp (by fun_prop) ?_
    intro s hs
    exact ⟨by linarith [hs.1,hx.1], by linarith [hs.2]⟩
  have hu : 1-x ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) : IntervalIntegrable boundarySlope volume 0 y := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hy.1]
    exact boundarySlope_continuous.mono (Icc_subset_Icc le_rfl hy.2)
  have hi' : IntervalIntegrable boundarySlope volume x 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hx.2]
    exact boundarySlope_continuous.mono (Icc_subset_Icc hx.1 le_rfl)
  have ht := integral_add_adjacent_intervals (hi hx) hi'
  rw [slope_primitive hx, slope_primitive (by norm_num : (1 : ℝ) ∈ Icc 0 1), boundaryV_one] at ht
  have hv : boundaryV (1-x) = boundaryV x := by
    rcases hx.1.eq_or_lt with e|e
    · rw [← e, sub_zero, boundaryV_one, boundaryV_zero]
    rcases hx.2.eq_or_lt with e'|e'
    · rw [e', sub_self, boundaryV_one, boundaryV_zero]
    exact boundaryV_complement ⟨e,e'⟩
  rw [he, integral_sub h₁ (hi hu), integral_comp_add_right, zero_add, sub_add_cancel,
    slope_primitive hu, hv]
  linarith

end Vienna27B.RationalCertificate
