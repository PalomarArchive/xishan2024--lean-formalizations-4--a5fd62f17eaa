module

public import Vienna27B.CenteredBoundary

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {u x : ℝ}

def centeredSlope (u : ℝ) := u + √2/(2*π) * (deriv evenCsc u + sinSlope u)

def centeredCurvature (u : ℝ) := 1 + √2/(2*π) * (deriv (deriv evenCsc) u + sinCurvature u)

theorem evenCsc_analytic (hu : u ∈ Ioo (-1 : ℝ) 1) : AnalyticAt ℝ evenCsc u := by
  have hp : |π*u/2| < π := by
    rw [abs_div, abs_mul, abs_of_pos pi_pos, abs_of_pos (by norm_num : (0 : ℝ)<2)]
    nlinarith [pi_pos, abs_lt.mpr hu]
  have ha : AnalyticAt ℝ (fun t : ℝ => π*t/2) u := by fun_prop
  exact analyticAt_const.div ((sinc_analytic _).fun_comp ha) (sinc_pos hp).ne'

theorem centeredBoundary_deriv (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt centeredBoundary (centeredSlope u) u := by
  have h := (evenCsc_analytic hu).differentiableAt.hasDerivAt
  convert (((((hasDerivAt_id' u).pow 2).sub_const (1/4 : ℝ)).div_const 2).add
    ((h.add (sinTerm_deriv u)).const_mul (√2/(2*π)))) using 1
  · rfl
  · norm_num [centeredSlope]

theorem centeredSlope_deriv (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt centeredSlope (centeredCurvature u) u := by
  have h := (evenCsc_analytic hu).deriv.differentiableAt.hasDerivAt
  exact (hasDerivAt_id' u).add ((h.add (sinSlope_deriv u)).const_mul (√2/(2*π)))

theorem centeredSlope_neg (hu : u ∈ Ioo (-1 : ℝ) 1) : centeredSlope (-u) = -centeredSlope u := by
  have hn : -u ∈ Ioo (-1 : ℝ) 1 := by rw [mem_Ioo, ← abs_lt, abs_neg]; exact abs_lt.mpr hu
  have hd := (centeredBoundary_deriv hn).comp u (hasDerivAt_id' u).neg
  have he : centeredBoundary ∘ Neg.neg = centeredBoundary :=
    funext centeredBoundary_neg
  rw [he] at hd
  linarith [hd.unique (centeredBoundary_deriv hu)]

theorem centeredCurvature_neg (hu : u ∈ Ioo (-1 : ℝ) 1) :
    centeredCurvature (-u) = centeredCurvature u := by
  have hn : -u ∈ Ioo (-1 : ℝ) 1 := by rw [mem_Ioo, ← abs_lt, abs_neg]; exact abs_lt.mpr hu
  have hd := (centeredSlope_deriv hn).comp u (hasDerivAt_id' u).neg
  have he : -centeredSlope =ᶠ[𝓝 u] centeredSlope ∘ Neg.neg := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
    exact (centeredSlope_neg hv).symm
  linarith [(hd.congr_of_eventuallyEq he).unique (centeredSlope_deriv hu).neg]

theorem half_mem : (1/2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by norm_num

theorem centeredSlope_half : centeredSlope (1/2) = 0 := by
  have hs : sin (π*(1/2)/2) ≠ 0 := by
    rw [show π*(1/2)/2 = π/4 by ring, sin_pi_div_four]
    positivity
  have hd := (hasDerivAt_id' (1/2 : ℝ)).div
    ((((hasDerivAt_id' (1/2 : ℝ)).const_mul π).div_const 2).sin) hs
  have he : evenCsc =ᶠ[𝓝 (1/2 : ℝ)] fun v => v / sin (π*v/2) := by
    filter_upwards [eventually_ne_nhds (by norm_num : (1/2 : ℝ) ≠ 0)] with v hv
    exact evenCsc_eq hv
  have h := (hd.congr_of_eventuallyEq he).deriv
  rw [centeredSlope, sinSlope, h, show π*(1/2)/2 = π/4 by ring,
    show π/2*(1/2) = π/4 by ring, sin_pi_div_four, cos_pi_div_four]
  field_simp
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

theorem centeredCurvature_convex :
    ConvexOn ℝ (Icc (-(1/2) : ℝ) (1/2)) centeredCurvature := by
  have hg := evenCsc_curvature_convex.subset
    (show Icc (-(1/2) : ℝ) (1/2) ⊆ Ioo (-1 : ℝ) 1 from
      Icc_subset_Ioo (by norm_num) (by norm_num)) (convex_Icc _ _)
  exact (convexOn_const (1 : ℝ) (convex_Icc _ _)).add
    ((hg.add sinCurvature_convex).smul (by positivity : 0 ≤ √2/(2*π)))

theorem centeredCurvature_half_le : centeredCurvature (1/2) ≤ 2 := by
  have hc : sinCurvature (1/2) ≤ 0 := by
    rw [sinCurvature, show π/2*(1/2) = π/4 by ring, sin_pi_div_four, cos_pi_div_four]
    have h := mul_nonneg (sub_nonneg.mpr pi_lt_four.le)
      (by positivity : 0 ≤ π*√2)
    nlinarith [show 0 ≤ π*√2 by positivity]
  have h₂ : √2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hm := mul_le_mul_of_nonneg_left (add_le_add (evenCsc_curvature_bound half_mem) hc)
    (show 0 ≤ √2/(2*π) by positivity)
  have he : √2/(2*π)*(5/2+0) ≤ 1 := by field_simp; linarith [pi_gt_three]
  unfold centeredCurvature
  linarith

def boundaryCurvature (x : ℝ) := centeredCurvature (x-1/2)
def boundarySlope (x : ℝ) := centeredSlope (x-1/2)

theorem shift_mem (hx : x ∈ Icc (0 : ℝ) 1) : x-1/2 ∈ Ioo (-1 : ℝ) 1 :=
  ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem boundarySlope_deriv (hx : x ∈ Icc (0 : ℝ) 1) :
    HasDerivAt boundarySlope (boundaryCurvature x) x := by
  have h := (centeredSlope_deriv (shift_mem hx)).comp x ((hasDerivAt_id' x).sub_const (1/2 : ℝ))
  rw [mul_one] at h
  exact h

theorem boundaryV_deriv (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt boundaryV (boundarySlope x) x := by
  have h := (centeredBoundary_deriv (shift_mem (Ioo_subset_Icc_self hx))).comp x
    ((hasDerivAt_id' x).sub_const (1/2 : ℝ))
  rw [mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact boundaryV_centered hy

theorem boundaryV_second (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv boundaryV) x = boundaryCurvature x := by
  have he : deriv boundaryV =ᶠ[𝓝 x] boundarySlope := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (boundaryV_deriv hy).deriv
  exact he.deriv_eq.trans (boundarySlope_deriv (Ioo_subset_Icc_self hx)).deriv

theorem boundaryCurvature_complement (hx : x ∈ Icc (0 : ℝ) 1) :
    boundaryCurvature (1-x) = boundaryCurvature x := by
  rw [boundaryCurvature, show 1-x-1/2 = -(x-1/2) by ring, centeredCurvature_neg (shift_mem hx)]
  rfl

theorem boundaryCurvature_convex : ConvexOn ℝ (Icc (0 : ℝ) 1) boundaryCurvature := by
  refine ⟨convex_Icc _ _, ?_⟩
  intro x hx y hy a b ha hb hab
  have h (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t-1/2 ∈ Icc (-(1/2) : ℝ) (1/2) :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  unfold boundaryCurvature
  simp only [smul_eq_mul]
  rw [show a*x + b*y - 1/2 = a*(x-1/2) + b*(y-1/2) by linarith]
  exact centeredCurvature_convex.2 (h _ hx) (h _ hy) ha hb hab

theorem boundaryCurvature_continuous : ContinuousOn boundaryCurvature (Icc (0 : ℝ) 1) := by
  intro x hx
  have he : AnalyticAt ℝ (fun u => deriv (deriv evenCsc) u) (x-1/2) :=
    (evenCsc_analytic (shift_mem hx)).deriv.deriv
  have hs : ContinuousAt (fun y : ℝ => deriv (deriv evenCsc) (y-1/2)) x :=
    he.continuousAt.comp (f := fun y => y-1/2) (by fun_prop)
  have ht : ContinuousAt (fun y : ℝ => sinCurvature (y-1/2)) x := by unfold sinCurvature; fun_prop
  exact (continuousAt_const.add (continuousAt_const.mul (hs.add ht))).continuousWithinAt

theorem boundaryCurvature_integral :
    (∫ x in (0 : ℝ)..1, boundaryCurvature x) = 0 := by
  have hi : IntervalIntegrable boundaryCurvature volume 0 1 :=
    ContinuousOn.intervalIntegrable (by simpa using boundaryCurvature_continuous)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := boundarySlope) (fun x hx =>
    boundarySlope_deriv (by simpa using hx)) hi, boundarySlope, boundarySlope, zero_sub,
    show (1:ℝ)-1/2 = 1/2 by norm_num, centeredSlope_neg half_mem, centeredSlope_half]
  ring

end Vienna27B.RationalCertificate
