module

public import Vienna27B.AbelEnergy

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Vienna27B

/-- The Abel kernel after applying the quarter-turn twist to the field. -/
def twistedNegativeKernel (r x : ℝ) : ℂ :=
  phase (-(Real.pi*x/2)) * negativeAbelKernel r x

theorem twistedNegativeKernel_abel (r x : ℝ) :
    twistedNegativeKernel r x =
      (r : ℂ) / 4 * phase (Real.pi*x) * abelPartitionKernel r x := by
  unfold twistedNegativeKernel negativeAbelKernel abelPartitionKernel
  simp only [div_eq_mul_inv]
  have hphase : phase (-(Real.pi*x*2⁻¹)) * phase (2*Real.pi*x) =
      phase (Real.pi*x) * phase (Real.pi*x*2⁻¹) := by
    rw [← phase_add, ← phase_add]
    congr 1
    ring
  calc
    _ = ((r : ℂ) * (phase (-(Real.pi*x*2⁻¹)) * phase (2*Real.pi*x))) *
        (1 - (r : ℂ)*phase (2*Real.pi*x))⁻¹ := by ring
    _ = _ := by rw [hphase]; ring

private theorem boundarySecant_abel_one {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    boundarySecant x = abelPartitionKernel 1 x := by
  have h := phase_secant_kernel (Real.pi*x/2) (by positivity)
    (by nlinarith [mul_lt_mul_of_pos_left hx₁ Real.pi_pos])
  unfold boundarySecant abelPartitionKernel
  rw [Complex.ofReal_one, one_mul, show 2*Real.pi*x = 4*(Real.pi*x/2) by ring, h,
    show Real.pi*(1-x)/2 = Real.pi/2-Real.pi*x/2 by ring, Real.cos_pi_div_two_sub]

theorem phase_mul_boundarySecant {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    phase (Real.pi*x) * boundarySecant x = -star (boundarySecant x) := by
  let q := phase (2*Real.pi*x)
  have hq : q ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := (phase_eq_one_iff _).mp h
    have he : x = (m : ℝ) := mul_left_cancel₀ (by positivity : 2*Real.pi ≠ 0) hm
    have h₀ : (0 : ℤ) < m := by exact_mod_cast he ▸ hx₀
    have h₁ : (m : ℤ) < 1 := by exact_mod_cast he ▸ hx₁
    omega
  have hq' : star q ≠ 1 := fun h => hq (by simpa using congrArg star h)
  have hh : 1 - star q = (-star q)*(1-q) := by
    have h₁ : star q*q = 1 := phase_unit (2*Real.pi*x)
    calc
      _ = star q*q - star q := by rw [h₁]
      _ = _ := by ring
  rw [boundarySecant_abel_one hx₀ hx₁]
  unfold abelPartitionKernel
  simp only [Complex.ofReal_one, one_mul, star_div₀, star_mul', star_ofNat, star_sub, star_one,
    phase_star]
  rw [← phase_star (2*Real.pi*x)]
  change phase (Real.pi*x) * (4*phase (Real.pi*x/2)/(1-q)) =
    -(4*phase (-(Real.pi*x/2))/(1-star q))
  rw [← mul_div_assoc, ← neg_div]
  apply (div_eq_div_iff (sub_ne_zero.mpr hq.symm) (sub_ne_zero.mpr hq'.symm)).2
  rw [hh]
  have hphase : phase (Real.pi*x) * phase (Real.pi*x/2) * star q = phase (-(Real.pi*x/2)) := by
    unfold q
    rw [phase_star, ← phase_add, ← phase_add]
    congr 1
    ring
  calc
    _ = -(4*(phase (Real.pi*x) * phase (Real.pi*x/2) * star q))*(1-q) := by ring
    _ = _ := by rw [hphase]

theorem tendsto_twistedNegativeKernel {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun r => twistedNegativeKernel r x) (𝓝[Set.Iio 1] 1)
      (𝓝 (-star (boundarySecant x)/4)) := by
  simp only [twistedNegativeKernel_abel]
  have hconst : Tendsto (fun r : ℝ => (r : ℂ)/4*phase (Real.pi*x))
      (𝓝[Set.Iio (1 : ℝ)] 1) (𝓝 ((1 : ℂ)/4*phase (Real.pi*x))) := by
    have h : Continuous (fun r : ℝ => (r : ℂ)/4*phase (Real.pi*x)) := by fun_prop
    exact h.continuousAt.continuousWithinAt
  have h := hconst.mul (tendsto_abelPartitionKernel hx₀ hx₁)
  have he : (1 : ℂ)/4*phase (Real.pi*x)*boundarySecant x =
      -star (boundarySecant x)/4 := by
    rw [mul_assoc, phase_mul_boundarySecant hx₀ hx₁]
    ring
  change Tendsto _ _ (𝓝 ((1 : ℂ)/4*phase (Real.pi*x)*boundarySecant x)) at h
  rwa [he] at h

theorem twistedNegativeKernel_section_bound {r x : ℝ} (hr₀ : 1/2 ≤ r) (hr₁ : r ≤ 1)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    min x (1-x) * ‖twistedNegativeKernel r x‖ ≤ 1/2 := by
  rw [twistedNegativeKernel_abel, norm_mul, norm_mul, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by linarith), norm_phase, mul_one]
  have hconst : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [hconst]
  have h := abelPartitionKernel_section_bound hr₀ hx₀ hx₁
  have hmin : 0 ≤ min x (1-x) := le_min hx₀.le (by linarith)
  have h1 : (r / 4) * (min x (1-x) * ‖abelPartitionKernel r x‖) ≤
      (1 / 4 : ℝ) * (min x (1-x) * ‖abelPartitionKernel r x‖) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hr₁ (by norm_num))
      (mul_nonneg hmin (norm_nonneg _))
  nlinarith

/-- The sign of the real pair contribution after reference subtraction and
the boundary limit. Reversing the ordered rectangle contributes its
complex conjugate, hence the prefactor two. -/
theorem boundaryPair_real (x : ℝ) (z : ℂ) :
    2 * ((star z - 1) * (-star (boundarySecant x)/4)).re =
      ((Real.cos (Real.pi*x/2))⁻¹ * (1-z.re) +
        (Real.cos (Real.pi*(1-x)/2))⁻¹ * z.im)/2 := by
  unfold boundarySecant
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
    div_eq_mul_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_inv]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.mul_re,
    Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im]
  ring


private theorem measurable_twistedNegativeKernel (r : ℝ) :
    Measurable (twistedNegativeKernel r) := by
  unfold twistedNegativeKernel negativeAbelKernel phase
  fun_prop

def weightedTwisted (z : ℂ) (r x : ℝ) : ℂ :=
  (star z-1) * twistedNegativeKernel r x

def weightedBoundary (z : ℂ) (x : ℝ) : ℂ :=
  (star z-1) * (-star (boundarySecant x)/4)

private theorem weightedTwisted_bound (z : ℂ) {r x : ℝ} (hr₀ : 1/2 ≤ r) (hr₁ : r ≤ 1)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    min x (1-x) * ‖weightedTwisted z r x‖ ≤ ‖star z-1‖ / 2 := by
  unfold weightedTwisted
  rw [norm_mul, mul_left_comm]
  exact (mul_le_mul_of_nonneg_left (twistedNegativeKernel_section_bound hr₀ hr₁ hx₀ hx₁)
    (norm_nonneg _)).trans_eq (by ring)

private theorem tendsto_weightedTwisted (z : ℂ) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun r => weightedTwisted z r x) (𝓝[Set.Iio 1] 1) (𝓝 (weightedBoundary z x)) :=
  tendsto_const_nhds.mul (tendsto_twistedNegativeKernel hx₀ hx₁)

private theorem weightedBoundary_bound (z : ℂ) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    min x (1-x) * ‖weightedBoundary z x‖ ≤ ‖star z-1‖ / 2 := by
  have hl : Tendsto (fun r : ℝ => min x (1-x) * ‖weightedTwisted z r x‖)
      (𝓝[Iio (1 : ℝ)] 1) (𝓝 (min x (1-x) * ‖weightedBoundary z x‖)) :=
    tendsto_const_nhds.mul ((continuous_norm.tendsto _).comp (tendsto_weightedTwisted z hx₀ hx₁))
  have h₀ : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, (1/2 : ℝ) ≤ r :=
    (eventually_ge_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have h₁ : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, r ∈ Iio (1 : ℝ) := eventually_mem_nhdsWithin
  have : NeBot (𝓝[Iio (1 : ℝ)] 1) := nhdsLT_neBot_of_exists_lt ⟨(0 : ℝ),zero_lt_one⟩
  apply le_of_tendsto hl
  filter_upwards [h₀,h₁] with r hr₀ hr₁
  exact weightedTwisted_bound z hr₀ hr₁.le hx₀ hx₁

/-- Rescaling the section-bound integrability lemma permits the varying
constant from the complex covariance coefficient. -/
private theorem rectangleDifference_integrable_of_const_bound {a b c d : ℝ} (f : ℝ → ℂ)
    (hm : Measurable f) (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1)
    (C : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ x ∈ Ioo (0 : ℝ) 1, min x (1-x) * ‖f x‖ ≤ C) :
    Integrable (rectangleDifferenceIntegrand a b c d f) ((volume : Measure ℝ).prod volume) := by
  let g (x : ℝ) := f x / ((C+1 : ℝ) : ℂ)
  have hm' : Measurable g := hm.div_const _
  have hC' : 0 < C+1 := by linarith
  have hgi := rectangleDifference_integrable_of_bound g hm' ha hbc hd
    (fun x hx => by
      unfold g
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hC', ← mul_div_assoc]
      apply (div_le_iff₀ hC').2
      linarith [hbound x hx])
  have he : rectangleDifferenceIntegrand a b c d f =
      fun p => rectangleDifferenceIntegrand a b c d g p * ((C+1 : ℝ) : ℂ) := by
    funext p
    unfold rectangleDifferenceIntegrand g
    by_cases hp : p ∈ Ioc a b ×ˢ Ioc c d
    · rw [indicator_of_mem hp, indicator_of_mem hp]
      exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hC'.ne')).symm
    · simp [hp]
  rw [he]
  exact hgi.mul_const _

/-- The actual cross-rectangle covariance contribution converges after the
phase twist and reference subtraction. -/
theorem tendsto_rectanglePair_abel {a b c d : ℝ} (z : ℂ)
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) :
    Tendsto (fun r : ℝ => ∫ p, rectangleDifferenceIntegrand a b c d (weightedTwisted z r) p
        ∂(volume : Measure ℝ).prod volume)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ p, rectangleDifferenceIntegrand a b c d (weightedBoundary z) p
        ∂(volume : Measure ℝ).prod volume)) := by
  have hmB : Measurable (weightedBoundary z) := by unfold weightedBoundary boundarySecant; fun_prop
  have hbt := rectangleDifference_integrable_of_const_bound (weightedBoundary z) hmB ha hbc hd
    (‖star z-1‖/2) (by positivity) (fun x hx => weightedBoundary_bound z hx.1 hx.2)
  rw [rectangleDifference_integral_unit _ ha hbc hd hbt]
  have hr₀ : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, (1/2 : ℝ) ≤ r :=
    (eventually_ge_nhds (by norm_num : (1/2 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  have hr₁ : ∀ᶠ r : ℝ in 𝓝[Iio (1 : ℝ)] 1, r ∈ Iio (1 : ℝ) := eventually_mem_nhdsWithin
  have hlim :
      Tendsto (fun r : ℝ => ∫ x in Ioo (0 : ℝ) 1,
        (rectangleSectionLength a b c d x : ℂ) * weightedTwisted z r x)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, (rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x)) := by
    have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖star z-1‖/2)
    · exact Eventually.of_forall (fun r =>
        ((Complex.continuous_ofReal.measurable.comp (continuous_rectangleSectionLength _ _ _ _).measurable).mul
          ((measurable_twistedNegativeKernel r).const_mul _)).aestronglyMeasurable)
    · filter_upwards [hr₀,hr₁] with r hr₀' hr₁'
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rectangleSectionLength_nonneg _ _ _ _ _)]
      exact (mul_le_mul_of_nonneg_right (rectangleSectionLength_le ha hbc hd hx.1.le hx.2.le)
        (norm_nonneg _)).trans (weightedTwisted_bound z hr₀' hr₁'.le hx.1 hx.2)
    · exact integrable_const _
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact tendsto_const_nhds.mul (tendsto_weightedTwisted z hx.1 hx.2)
  apply hlim.congr'
  filter_upwards [hr₀,hr₁] with r hr₀' hr₁'
  exact (rectangleDifference_integral_unit _ ha hbc hd
    (rectangleDifference_integrable_of_const_bound _ ((measurable_twistedNegativeKernel r).const_mul _)
      ha hbc hd (‖star z-1‖/2) (by positivity)
      (fun _ hx => weightedTwisted_bound z hr₀' hr₁'.le hx.1 hx.2))).symm


theorem tendsto_rectanglePair_real {a b c d : ℝ} (z : ℂ)
    (ha : 0 ≤ a) (hbc : b ≤ c) (hd : d ≤ 1) :
    Tendsto (fun r : ℝ => 2 * (∫ p,
        rectangleDifferenceIntegrand a b c d (weightedTwisted z r) p
          ∂(volume : Measure ℝ).prod volume).re)
      (𝓝[Set.Iio 1] 1)
      (𝓝 (∫ x in Ioo (0 : ℝ) 1, rectangleSectionLength a b c d x *
        (((Real.cos (Real.pi*x/2))⁻¹ * (1-z.re) +
          (Real.cos (Real.pi*(1-x)/2))⁻¹ * z.im)/2))) := by
  have H := tendsto_rectanglePair_abel z ha hbc hd
  have hmB : Measurable (weightedBoundary z) := by unfold weightedBoundary boundarySecant; fun_prop
  have hb := rectangleDifference_integrable_of_const_bound (weightedBoundary z) hmB ha hbc hd
    (‖star z-1‖/2) (by positivity) (fun x hx => weightedBoundary_bound z hx.1 hx.2)
  rw [rectangleDifference_integral_unit _ ha hbc hd hb] at H
  have hcont : Continuous (fun u : ℂ => 2 * u.re) := continuous_const.mul Complex.continuous_re
  have H' := (hcont.tendsto _).comp H
  have hi : IntegrableOn (fun x : ℝ => (rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x)
      (Ioo (0 : ℝ) 1) := by
    have hfinite : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioo (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.mpr (by simp)
    apply (integrable_const (‖star z-1‖/2)).mono'
    · exact ((Complex.continuous_ofReal.measurable.comp (continuous_rectangleSectionLength _ _ _ _).measurable).mul
        hmB).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rectangleSectionLength_nonneg _ _ _ _ _)]
      exact (mul_le_mul_of_nonneg_right (rectangleSectionLength_le ha hbc hd hx.1.le hx.2.le)
        (norm_nonneg _)).trans (weightedBoundary_bound z hx.1 hx.2)
  have he :
      2 * (∫ x in Ioo (0 : ℝ) 1,
        (rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x).re =
        ∫ x in Ioo (0 : ℝ) 1, rectangleSectionLength a b c d x *
          (((Real.cos (Real.pi*x/2))⁻¹ * (1-z.re) +
            (Real.cos (Real.pi*(1-x)/2))⁻¹ * z.im)/2) := by
    have hr : (∫ x in Ioo (0 : ℝ) 1,
        ((rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x).re) =
        (∫ x in Ioo (0 : ℝ) 1, (rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x).re :=
      integral_re hi
    rw [← hr, ← integral_const_mul]
    congr 1
    funext x
    change 2 * (((rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x).re) = _
    unfold weightedBoundary
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      mul_left_comm, boundaryPair_real]
  change Tendsto _ _ (𝓝 (2 * (∫ x in Ioo (0 : ℝ) 1,
        (rectangleSectionLength a b c d x : ℂ) * weightedBoundary z x).re)) at H'
  rwa [he] at H'

end Vienna27B
