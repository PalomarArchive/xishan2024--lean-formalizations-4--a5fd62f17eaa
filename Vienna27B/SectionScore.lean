module

public import Vienna27B.ArcSections
public import Vienna27B.NegativeEnergy

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory

namespace Vienna27B.RationalCertificate

variable {d m r : ℕ} {x : ℝ}

theorem countKernel_complement (hm : m ≤ d) (hx : x ∈ Ioo (0 : ℝ) 1) :
    countKernel d (d-m) (1-x) = countKernel d m x := by
  have he : bernsteinKernel d (d-m) ∘ (fun y : ℝ => 1-y) = bernsteinKernel d m :=
    funext (bernsteinKernel_complement hm)
  have he' : deriv (bernsteinKernel d (d-m)) ∘ (fun y : ℝ => 1-y) =
      -deriv (bernsteinKernel d m) := by
    funext y
    have h := ((bernsteinKernel_analytic d (d-m) (1-y)).differentiableAt.hasDerivAt).comp y
      ((hasDerivAt_id' y).const_sub 1)
    rw [he] at h
    simp only [Function.comp_apply, Pi.neg_apply, h.deriv, mul_neg_one, neg_neg]
  have h := ((bernsteinKernel_analytic d (d-m) (1-x)).deriv.differentiableAt.hasDerivAt).comp x
    ((hasDerivAt_id' x).const_sub 1)
  rw [he'] at h
  have ht := h.unique ((bernsteinKernel_analytic d m x).deriv.differentiableAt.hasDerivAt.neg)
  rw [mul_neg_one, neg_inj] at ht
  rw [countKernel, bernsteinKernel_complement hm, boundaryV_complement hx, ht, countKernel]

theorem sigma_count_integrable (hm : m < d) :
    IntegrableOn (fun x => sigma x * countKernel d m x) (Ioo (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun x => weightedPotential x * deriv (deriv (bernsteinKernel d m)) x)
      (Icc (0 : ℝ) 1) := fun x hx =>
    ((weightedPotential_analytic hx).mul
      (bernsteinKernel_analytic d m x).deriv.deriv).continuousAt.continuousWithinAt
  have hi := ((hc.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).div_const (d : ℝ)
  apply ((sigma_integrable hm).add hi).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  simp only [Pi.add_apply, countKernel, ← boundaryV_weight hx]
  ring

theorem sigma_complement_count (hm : m ≤ d) (hx : x ∈ Ioo (0 : ℝ) 1) :
    sigma (1-x) * countKernel d m x = sigma (1-x) * countKernel d (d-m) (1-x) := by
  rw [countKernel_complement hm hx]

theorem sigma_complement_integrable (h : 1 ≤ m) (hm : m < d) :
    IntegrableOn (fun x => sigma (1-x) * countKernel d m x) (Ioo (0 : ℝ) 1) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr
    (sigma_count_integrable (show d-m < d by omega))
  have ht := (hi.comp_sub_left 1).symm
  rw [sub_self, sub_zero] at ht
  apply ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp ht).congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  exact (sigma_complement_count hm.le hx).symm

def sectionScore (z : ℂ) (x : ℝ) :=
  (sigma x * (1-z.re) + sigma (1-x) * z.im)/2

theorem sectionScore_measurable (z : ℂ) : Measurable (sectionScore z) := by
  unfold sectionScore sigma
  fun_prop

theorem sigma_endpoint_bound (hx : x ∈ Ioo (0 : ℝ) 1) :
    min x (1-x) * ‖sigma x‖ ≤ 1 := by
  have h : 1-x ≤ cos (π*x/2) := by
    rw [← sin_pi_div_two_sub]
    have hp := mul_le_sin (x := π/2-π*x/2) (by nlinarith [hx.2,pi_pos])
      (by nlinarith [hx.1,pi_pos])
    convert hp using 1
    field_simp
  have hc : 0 < cos (π*x/2) := lt_of_lt_of_le (sub_pos.mpr hx.2) h
  rw [sigma, norm_div, norm_one, Real.norm_eq_abs, abs_of_pos hc, ← mul_div_assoc, mul_one,
    div_le_iff₀ hc, one_mul]
  exact (min_le_right _ _).trans h

theorem sectionScore_bound (z : ℂ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    min x (1-x) * ‖sectionScore z x‖ ≤ (‖1-z.re‖ + ‖z.im‖)/2 := by
  have h := sigma_endpoint_bound (show 1-x ∈ Ioo (0 : ℝ) 1 from
    ⟨sub_pos.mpr hx.2, by linarith [hx.1]⟩)
  rw [sub_sub_cancel, min_comm] at h
  have hp := le_min hx.1.le (sub_nonneg.mpr hx.2.le)
  rw [sectionScore, norm_div, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
    ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp).trans
  rw [mul_add, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (sigma_endpoint_bound hx))
    (mul_le_of_le_one_left (norm_nonneg _) h)

theorem sectionScore_integral (z : ℂ) (h : 1 ≤ m) (hm : m < d) :
    (∫ x in Ioo (0 : ℝ) 1, sectionScore z x * countKernel d m x) =
      ((∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d m x) * (1-z.re) +
       (∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d (d-m) x) * z.im)/2 := by
  have he : (∫ x in Ioo (0 : ℝ) 1, sigma (1-x) * countKernel d m x) =
      ∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d (d-m) x := by
    rw [← integral_complement (fun x => sigma x * countKernel d (d-m) x)]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hx => sigma_complement_count hm.le hx
  rw [← he, ← integral_mul_const, ← integral_mul_const,
    ← integral_add ((sigma_count_integrable hm).mul_const _)
      ((sigma_complement_integrable h hm).mul_const _), ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  unfold sectionScore
  ring

end Vienna27B.RationalCertificate
