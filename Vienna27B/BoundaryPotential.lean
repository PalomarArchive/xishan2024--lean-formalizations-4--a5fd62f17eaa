module

public import Vienna27B.AveragedLoss
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {x : ℝ}

theorem sinc_analytic (x : ℝ) : AnalyticAt ℝ sinc x := by
  by_cases hx : x = 0
  · subst x
    rw [sinc_eq_dslope]
    obtain ⟨p,hp⟩ := (analyticAt_sin (x := 0))
    exact ⟨_, hp.has_fpower_series_dslope_fslope⟩
  apply (analyticAt_sin.div analyticAt_id hx).congr
  filter_upwards [eventually_ne_nhds hx] with y hy
  exact (sinc_of_ne_zero hy).symm

def centerAngle (x : ℝ) := π/2*(x-1/2)

def smoothProduct (x : ℝ) :=
  2*x/π * ((sinc (π*(1-x)/2))⁻¹ - 1)

def centerPotential (x : ℝ) :=
  (2/π * (cos (centerAngle x) / sinc (centerAngle x)) - 1/2) / π

/-- The regular extension of v(x)σ(x) on the closed interval. -/
def weightedPotential (x : ℝ) := centerPotential x - smoothProduct x / 2

/-- The boundary interaction potential v with its removable singularities filled. -/
def boundaryV (x : ℝ) := cos (π*x/2) * weightedPotential x

theorem centerAngle_bound (hx : x ∈ Icc (0 : ℝ) 1) : |centerAngle x| < π := by
  rw [centerAngle, abs_mul, abs_of_pos (by positivity : 0 < π/2)]
  have h : |x-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ π/2)).trans_lt (by linarith [pi_pos])

theorem smoothProduct_analytic (hx : x ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℝ smoothProduct x := by
  have ha : AnalyticAt ℝ (fun y : ℝ => π*(1-y)/2) x := by fun_prop
  have h₁ : 0 ≤ π*(1-x)/2 := by have := sub_nonneg.mpr hx.2; positivity
  have h₂ : |π*(1-x)/2| < π := by
    rw [abs_of_nonneg h₁]
    nlinarith [mul_nonneg pi_pos.le hx.1, pi_pos]
  have hs := ((sinc_analytic _).fun_comp ha).inv (sinc_pos h₂).ne'
  exact AnalyticAt.mul (show AnalyticAt ℝ (fun y : ℝ => 2*y/π) x by fun_prop)
    (hs.sub analyticAt_const)

theorem centerPotential_analytic (hx : x ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℝ centerPotential x := by
  have ha : AnalyticAt ℝ centerAngle x := by unfold centerAngle; fun_prop
  have hc := (analyticAt_cos.fun_comp ha).div ((sinc_analytic _).fun_comp ha)
    (sinc_pos (centerAngle_bound hx)).ne'
  exact ((analyticAt_const.mul hc).sub analyticAt_const).div analyticAt_const pi_ne_zero

theorem weightedPotential_analytic (hx : x ∈ Icc (0 : ℝ) 1) :
    AnalyticAt ℝ weightedPotential x :=
  (centerPotential_analytic hx).sub ((smoothProduct_analytic hx).div analyticAt_const two_ne_zero)

theorem smoothProduct_eq (hx : x ≠ 1) : smoothProduct x = regularProduct x := by
  have h : π*(1-x)/2 ≠ 0 := div_ne_zero (mul_ne_zero pi_ne_zero
    (sub_ne_zero.mpr hx.symm)) two_ne_zero
  rw [smoothProduct, sinc_of_ne_zero h, inv_div, show π*(1-x)/2 = π/2-π*x/2 by ring,
    sin_pi_div_two_sub, regularProduct, sigma]
  have hp := pi_ne_zero
  simp only [div_eq_mul_inv]
  ring_nf
  field_simp
  ring

theorem centerPotential_eq (hx : x ≠ 1/2) :
    centerPotential x = ((x-1/2) * cot (centerAngle x) - 1/2) / π := by
  have h : centerAngle x ≠ 0 := mul_ne_zero (by positivity : π/2 ≠ 0) (sub_ne_zero.mpr hx)
  rw [centerPotential, sinc_of_ne_zero h, div_div_eq_mul_div, cot_eq_cos_div_sin]
  unfold centerAngle
  have hp := pi_ne_zero
  field_simp

theorem weightedPotential_zero : weightedPotential 0 = 0 := by
  have h : cot (centerAngle 0) = -1 := by
    rw [centerAngle, show π/2*(0-1/2) = -(π/4) by ring, cot_eq_cos_div_sin,
      cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]
    field_simp
  rw [weightedPotential, centerPotential_eq (by norm_num), h, smoothProduct]
  ring

theorem weightedPotential_one : weightedPotential 1 = 0 := by
  have h : cot (centerAngle 1) = 1 := by
    rw [centerAngle, show π/2*(1-1/2) = π/4 by ring, cot_eq_cos_div_sin,
      cos_pi_div_four, sin_pi_div_four]
    exact div_self (by positivity)
  rw [weightedPotential, centerPotential_eq (by norm_num), h, smoothProduct]
  simp
  ring

theorem boundaryV_weight (hx : x ∈ Ioo (0 : ℝ) 1) :
    boundaryV x * sigma x = weightedPotential x := by
  have hc : 0 < cos (π*x/2) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
  rw [boundaryV, sigma]
  field_simp

theorem centerSin_ne (hx : x ∈ Icc (0 : ℝ) 1) (hm : x ≠ 1/2) :
    sin (centerAngle x) ≠ 0 := by
  have h : centerAngle x ≠ 0 := mul_ne_zero (by positivity : π/2 ≠ 0) (sub_ne_zero.mpr hm)
  have hs := sinc_pos (centerAngle_bound hx)
  rw [sinc_of_ne_zero h] at hs
  exact fun he => by rw [he, zero_div] at hs; exact (lt_irrefl _ hs)

theorem centerCot_eq (hx : x ∈ Icc (0 : ℝ) 1) (hm : x ≠ 1/2) :
    cot (centerAngle x) = (sin (π*x/2) + cos (π*x/2)) / (sin (π*x/2) - cos (π*x/2)) ∧
    sin (π*x/2) - cos (π*x/2) ≠ 0 := by
  have h := centerSin_ne hx hm
  have hs : sin (centerAngle x) = (sin (π*x/2)-cos (π*x/2))*(√2/2) := by
    rw [show centerAngle x = π*x/2-π/4 by unfold centerAngle; ring, sin_sub,
      cos_pi_div_four, sin_pi_div_four]
    ring
  have hc : cos (centerAngle x) = (sin (π*x/2)+cos (π*x/2))*(√2/2) := by
    rw [show centerAngle x = π*x/2-π/4 by unfold centerAngle; ring, cos_sub,
      cos_pi_div_four, sin_pi_div_four]
    ring
  rw [hs] at h
  exact ⟨by rw [cot_eq_cos_div_sin, hs, hc, mul_div_mul_right _ _ (by positivity)],
    left_ne_zero_of_mul h⟩

theorem boundaryV_eq (hx : x ∈ Ioo (0 : ℝ) 1) (hm : x ≠ 1/2) :
    boundaryV x = -(x*(1-x))/2 + (2*x-1)/(π*(sigma x - sigma (1-x))) := by
  obtain ⟨h,hne⟩ := centerCot_eq (Ioo_subset_Icc_self hx) hm
  have hc : 0 < cos (π*x/2) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
  have hs : 0 < sin (π*x/2) := sin_pos_of_pos_of_lt_pi (by have := hx.1; positivity)
    (by nlinarith [pi_pos, hx.2])
  rw [boundaryV, weightedPotential, centerPotential_eq hm, smoothProduct_eq hx.2.ne,
    regularProduct, sigma, sigma, show π*(1-x)/2 = π/2-π*x/2 by ring, cos_pi_div_two_sub, h,
    div_sub_div _ _ hc.ne' hs.ne', one_mul, mul_one, ← mul_div_assoc π, div_div_eq_mul_div]
  field_simp
  ring

end Vienna27B.RationalCertificate
