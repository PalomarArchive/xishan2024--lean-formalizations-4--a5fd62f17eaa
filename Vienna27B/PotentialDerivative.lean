module

public import Vienna27B.BoundaryPotential

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {x : ℝ}

theorem cot_deriv {z : ℝ} (hs : sin z ≠ 0) :
    HasDerivAt cot (-1 / sin z^2) z := by
  have h := (hasDerivAt_cos z).div (hasDerivAt_sin z) hs
  rw [show cot = fun y => cos y / sin y from funext cot_eq_cos_div_sin]
  convert h using 1
  rw [show -sin z * sin z - cos z * cos z = -1 by
      nlinarith [sin_sq_add_cos_sq z]]

theorem centerAngle_deriv (x : ℝ) : HasDerivAt centerAngle (π/2) x := by
  unfold centerAngle
  simpa only [mul_one] using (((hasDerivAt_id' x).sub_const (1/2 : ℝ)).const_mul (π/2))

def centerSlope (x : ℝ) :=
  (cot (centerAngle x) - centerAngle x / sin (centerAngle x)^2) / π

theorem centerPotential_deriv (hx : x ∈ Ioo (0 : ℝ) 1) (hm : x ≠ 1/2) :
    HasDerivAt centerPotential (centerSlope x) x := by
  have hs := centerSin_ne (Ioo_subset_Icc_self hx) hm
  have hc := (cot_deriv hs).comp x (centerAngle_deriv x)
  have he : centerPotential =ᶠ[𝓝 x] fun y => ((y-1/2) * cot (centerAngle y) - 1/2) / π := by
    filter_upwards [eventually_ne_nhds hm] with y hy
    exact centerPotential_eq hy
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert (((((hasDerivAt_id' x).sub_const (1/2 : ℝ)).mul hc).sub_const (1/2 : ℝ)).div_const π)
    using 1
  · rfl
  · simp only [centerSlope, Function.comp_apply, centerAngle]
    ring

theorem centerPotential_second (hx : x ∈ Ioo (0 : ℝ) 1) (hm : x ≠ 1/2) :
    deriv (deriv centerPotential) x = -symmetricS x := by
  have he : deriv centerPotential =ᶠ[𝓝 x] centerSlope := by
    filter_upwards [isOpen_Ioo.mem_nhds hx, eventually_ne_nhds hm] with y hy hy'
    exact (centerPotential_deriv hy hy').deriv
  have hs := centerSin_ne (Ioo_subset_Icc_self hx) hm
  have ha := centerAngle_deriv x
  have hc := (cot_deriv hs).comp x ha
  have hn := (hasDerivAt_sin _).comp x ha
  have hd := (hc.sub (ha.div (hn.pow 2) (pow_ne_zero 2 hs))).div_const π
  have hz : centerAngle x ≠ 0 := mul_ne_zero (by positivity : π/2 ≠ 0) (sub_ne_zero.mpr hm)
  rw [he.deriv_eq]
  change deriv (fun y => ((cot ∘ centerAngle) y -
    centerAngle y / (sin ∘ centerAngle) y ^ 2) / π) x = -centeredS (centerAngle x)
  refine hd.deriv.trans ?_
  rw [centeredS_eq hz hs, cot_eq_cos_div_sin]
  simp only [Pi.pow_apply, Function.comp_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem weightedPotential_second (hx : x ∈ Ioo (0 : ℝ) 1) (hm : x ≠ 1/2) :
    deriv (deriv weightedPotential) x = bCorrection x - symmetricS x := by
  have he : deriv weightedPotential =ᶠ[𝓝 x] fun y =>
      deriv centerPotential y - deriv smoothProduct y/2 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    have hc := (centerPotential_analytic (Ioo_subset_Icc_self hy)).differentiableAt
    have hp := (smoothProduct_analytic (Ioo_subset_Icc_self hy)).differentiableAt
    exact (hc.hasDerivAt.sub (hp.hasDerivAt.div_const 2)).deriv
  have hs : smoothProduct =ᶠ[𝓝 x] regularProduct := by
    filter_upwards [eventually_ne_nhds hx.2.ne] with y hy
    exact smoothProduct_eq hy
  have hc := (centerPotential_analytic (Ioo_subset_Icc_self hx)).deriv.differentiableAt
  have hp := (smoothProduct_analytic (Ioo_subset_Icc_self hx)).deriv.differentiableAt
  rw [he.deriv_eq]
  refine (hc.hasDerivAt.sub (hp.hasDerivAt.div_const 2)).deriv.trans ?_
  rw [hs.deriv.deriv_eq, centerPotential_second hx hm, bCorrection]
  ring

end Vienna27B.RationalCertificate
