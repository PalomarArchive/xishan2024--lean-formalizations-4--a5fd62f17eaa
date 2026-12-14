module

public import Vienna27B.EvenCosecant

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {u x : ℝ}

def sinTerm (u : ℝ) := -2*u * sin (π/2*u)

def centeredBoundary (u : ℝ) :=
  (u^2-1/4)/2 + √2/(2*π) * (evenCsc u + sinTerm u)

theorem centeredBoundary_neg (u : ℝ) : centeredBoundary (-u) = centeredBoundary u := by
  rw [centeredBoundary, centeredBoundary, evenCsc_neg, sinTerm, sinTerm, mul_neg (π/2), sin_neg]
  ring

theorem centeredBoundary_analytic (hu : u ∈ Ioo (-1 : ℝ) 1) :
    AnalyticAt ℝ centeredBoundary u := by
  have hp : |π*u/2| < π := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ)<2)]
    nlinarith [pi_pos, abs_lt.mpr hu]
  have ha : AnalyticAt ℝ (fun t : ℝ => π*t/2) u := by fun_prop
  have he : AnalyticAt ℝ evenCsc u :=
    analyticAt_const.div ((sinc_analytic _).fun_comp ha) (sinc_pos hp).ne'
  have hs : AnalyticAt ℝ sinTerm u := by unfold sinTerm; fun_prop
  exact AnalyticAt.add (show AnalyticAt ℝ (fun t : ℝ => (t^2-1/4)/2) u by fun_prop)
    (analyticAt_const.mul (he.add hs))

private theorem center_trig (hx : x ∈ Icc (0 : ℝ) 1) :
    cos (π*x/2) * (x-1/2 + 2/π*(cos (centerAngle x)/sinc (centerAngle x))) =
      √2/2 * (evenCsc (x-1/2) + sinTerm (x-1/2)) := by
  have h := (sinc_pos (centerAngle_bound hx)).ne'
  have hc : cos (π*x/2) = √2/2 * (cos (centerAngle x) - sin (centerAngle x)) := by
    rw [show π*x/2 = centerAngle x + π/4 by unfold centerAngle; ring,
      cos_add, cos_pi_div_four, sin_pi_div_four]
    ring
  have hs : (x-1/2)*sinc (centerAngle x) = 2/π * sin (centerAngle x) := by
    by_cases ht : centerAngle x = 0
    · have hu : x-1/2 = 0 := (mul_eq_zero.mp ht).resolve_left (by positivity : π/2 ≠ 0)
      rw [ht, sin_zero, hu, zero_mul, mul_zero]
    rw [sinc_of_ne_zero ht, ← mul_div_assoc, div_eq_iff ht]
    unfold centerAngle
    field_simp
  rw [hc, evenCsc, sinTerm, show π*(x-1/2)/2 = centerAngle x by unfold centerAngle; ring]
  change _ = √2/2 * (2/π / sinc (centerAngle x) + -2*(x-1/2)*sin (centerAngle x))
  apply mul_right_cancel₀ h
  simp only [add_mul, mul_assoc, div_mul_cancel₀ _ h]
  have hp := sin_sq_add_cos_sq (centerAngle x)
  generalize cos (centerAngle x) = c, sin (centerAngle x) = s, sinc (centerAngle x) = t at *
  linear_combination √2/2*(c+s)*hs + (√2/2*(2/π))*hp

theorem boundaryV_centered (hx : x ∈ Ioo (0 : ℝ) 1) :
    boundaryV x = centeredBoundary (x-1/2) := by
  have hc : 0 < cos (π*x/2) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos, hx.2]⟩
  have he := center_trig (Ioo_subset_Icc_self hx)
  rw [boundaryV, weightedPotential, centerPotential, smoothProduct_eq hx.2.ne,
    regularProduct, sigma, centeredBoundary]
  have h₁ : cos (π*x/2) * (1/cos (π*x/2)) = 1 := by field_simp
  linear_combination he/π - x*(1-x)/2*h₁

theorem boundaryV_complement (hx : x ∈ Ioo (0 : ℝ) 1) :
    boundaryV (1-x) = boundaryV x := by
  have h : 1-x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  rw [boundaryV_centered h, boundaryV_centered hx, show 1-x-1/2 = -(x-1/2) by ring,
    centeredBoundary_neg]

def sinSlope (u : ℝ) := -2 * sin (π/2*u) - π*u * cos (π/2*u)

def sinCurvature (u : ℝ) := -2*π*cos (π/2*u) + π^2/2*u*sin (π/2*u)

def sinThird (u : ℝ) := 3*π^2/2*sin (π/2*u) + π^3/4*u*cos (π/2*u)

def sinFourth (u : ℝ) := π^3*(cos (π/2*u) - π/8*u*sin (π/2*u))

theorem sinTerm_deriv (u : ℝ) : HasDerivAt sinTerm (sinSlope u) u := by
  have h := ((hasDerivAt_id' u).const_mul (π/2)).sin
  convert (((hasDerivAt_id' u).const_mul (-2)).mul h) using 1
  · rfl
  · unfold sinSlope
    ring

theorem sinSlope_deriv (u : ℝ) : HasDerivAt sinSlope (sinCurvature u) u := by
  have h := (hasDerivAt_id' u).const_mul (π/2)
  convert ((h.sin.const_mul (-2)).sub (((hasDerivAt_id' u).const_mul π).mul h.cos)) using 1
  · rfl
  · unfold sinCurvature
    ring

theorem sinCurvature_deriv (u : ℝ) : HasDerivAt sinCurvature (sinThird u) u := by
  have h := (hasDerivAt_id' u).const_mul (π/2)
  convert ((h.cos.const_mul (-2*π)).add (((hasDerivAt_id' u).const_mul (π^2/2)).mul h.sin))
    using 1
  · rfl
  · unfold sinThird
    ring

theorem sinThird_deriv (u : ℝ) : HasDerivAt sinThird (sinFourth u) u := by
  have h := (hasDerivAt_id' u).const_mul (π/2)
  convert ((h.sin.const_mul (3*π^2/2)).add (((hasDerivAt_id' u).const_mul (π^3/4)).mul h.cos))
    using 1
  · rfl
  · unfold sinFourth
    ring

theorem sinCurvature_convex : ConvexOn ℝ (Icc (-(1/2) : ℝ) (1/2)) sinCurvature := by
  have he : deriv sinCurvature = sinThird := funext fun y => (sinCurvature_deriv y).deriv
  apply convexOn_of_deriv2_nonneg' (convex_Icc _ _)
  · exact fun y _ => (sinCurvature_deriv y).differentiableAt.differentiableWithinAt
  · rw [he]
    exact fun y _ => (sinThird_deriv y).differentiableAt.differentiableWithinAt
  intro u hu
  change 0 ≤ deriv (deriv sinCurvature) u
  rw [he, (sinThird_deriv u).deriv, sinFourth]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr ?_)
  have hu' : |u| ≤ 1/2 := abs_le.mpr hu
  have hle : |π/2*u| ≤ π/3 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
    exact (mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ π/2)).trans (by linarith [pi_pos])
  have hc := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hle
  rw [cos_abs, cos_pi_div_three] at hc
  apply le_trans _ hc
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < π/8)]
  have hz := abs_sin_le_one (π/2*u)
  exact (mul_le_of_le_one_right (by positivity) hz).trans
    ((mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ π/8)).trans (by linarith [pi_lt_four]))

end Vienna27B.RationalCertificate
