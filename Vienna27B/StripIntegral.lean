module

public import Vienna27B.StripHolomorphic
public import Vienna27B.AnalyticKernel

@[expose] public section

noncomputable section

open Complex Set Filter MeasureTheory
open scoped Real Topology

namespace Vienna27B

theorem upperStripH_zero : upperStripH 0 = stripConstant := by
  unfold upperStripH stripConstant catalanConstant
  rw [mul_zero, zero_add, ofReal_div, ofReal_mul, ofReal_pow, ofReal_tsum,
    div_mul_eq_mul_div]
  push_cast
  congr 2
  apply tsum_congr
  intro m
  simp [stripSeriesTerm, stripPhase, oddSquare, div_eq_mul_inv]

theorem upperStripH_continuous : ContinuousOn upperStripH {z : ℂ | 0 ≤ z.im} := by
  unfold upperStripH
  refine (continuous_const.mul continuous_id).continuousOn.add (continuousOn_const.mul
    (continuousOn_tsum (fun m => ?_) oddSquare_hasSum.summable
      (fun m z hz => stripSeries_bound m hz)))
  exact (fun z _ => (stripSeries_deriv m z).continuousAt.continuousWithinAt)

theorem arctan_one_continuous : ContinuousAt Complex.arctan 1 := by
  have he : (1+I)/(1-I) = I := by
    rw [div_eq_iff (by intro h; have := congrArg Complex.im h; simp at this : 1-I ≠ 0)]
    rw [mul_sub, I_mul_I]; ring
  unfold Complex.arctan
  refine continuousAt_const.mul (ContinuousAt.clog ?_ ?_)
  · refine (continuousAt_const.add (continuousAt_id.mul continuousAt_const)).div
      (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) ?_
    simp only [one_mul]
    intro h
    have := congrArg Complex.im h
    simp at this
  · rw [one_mul, he]
    simp [mem_slitPlane_iff]

theorem upperStripD_zero {z : ℂ} (hz : 0 < z.im) :
    Tendsto (fun t : ℝ => upperStripD (t*z)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => stripPhase (t*z)) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ => stripPhase (t*z)) := by unfold stripPhase; fun_prop
    simpa [stripPhase] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h := (arctan_one_continuous.tendsto.comp ht).const_mul ((π : ℂ)/2*I)
  have he : -I + 8/(π : ℂ)^2 * ((π : ℂ)/2*I * arctan 1) = 0 := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show arctan 1 = (π : ℂ)/4 by
      simpa using (Complex.ofReal_arctan 1).symm.trans (congrArg Complex.ofReal Real.arctan_one)]
    field_simp
    ring
  have hh := (h.const_mul (8/(π : ℂ)^2)).const_add (-I)
  rw [he] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have him : 0 < ((t : ℂ)*z).im := by
    simpa [Complex.mul_im] using mul_pos (show 0 < t from ht) hz
  rw [upperStripD, (stripSeriesFirst_sum him).tsum_eq]
  rfl

def stripRemainder (z : ℂ) (t : ℝ) :=
  upperStripH (t*z) + (1-(t : ℂ))*z * upperStripD (t*z)

def stripIntegrand (z : ℂ) (t : ℝ) :=
  (1-(t : ℂ))*z^2 * (-stripSec (t*z))

theorem stripRemainder_zero {z : ℂ} (hz : 0 < z.im) :
    Tendsto (stripRemainder z) (𝓝[>] 0) (𝓝 (stripConstant : ℂ)) := by
  have ht : Tendsto (fun t : ℝ => (t : ℂ)*z) (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa using ((show Continuous (fun t : ℝ => (t : ℂ)*z) by fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      exact mul_nonneg (show 0 < t from ht).le hz.le
  have hh := (upperStripH_continuous 0 (by simp)).tendsto.comp ht
  have hc : Continuous (fun t : ℝ => (1-(t : ℂ))*z) := by fun_prop
  unfold stripRemainder
  simpa [Function.comp_def, upperStripH_zero] using
    hh.add (((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).mul (upperStripD_zero hz))

theorem stripRemainder_deriv {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (stripRemainder z) (stripIntegrand z t) t := by
  have hi : 0 < ((t : ℂ)*z).im := by simpa [mul_im] using mul_pos ht hz
  have h := (hasDerivAt_id' (t : ℂ)).mul_const z
  have h₁ := ((upperStripH_deriv hi).comp (t : ℂ) h).comp_ofReal
  have h₂ := ((upperStripD_deriv hi).comp (t : ℂ) h).comp_ofReal
  have h₃ := (((hasDerivAt_id' (t : ℂ)).const_sub 1).mul_const z).comp_ofReal
  convert h₁.fun_add (h₃.fun_mul h₂) using 1
  · rfl
  · simp only [stripIntegrand, Function.comp_apply]
    ring

theorem stripSec_continuous {z : ℂ} (hz : |z.re| < 1) : ContinuousAt stripSec z := by
  have hp : 0 < (stripSec z).re := strip_secant_real_pos z hz
  unfold stripSec at *
  apply ContinuousAt.inv₀ (by fun_prop)
  intro h
  simp [h] at hp

theorem scaled_re {z : ℂ} (hz : |z.re| < 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |((t : ℂ)*z).re| < 1 := by
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ht.2) hz

theorem stripIntegrand_continuous {z : ℂ} (hz : |z.re| < 1) :
    ContinuousOn (stripIntegrand z) (Icc 0 1) := by
  refine continuousOn_of_forall_continuousAt fun t ht => ?_
  unfold stripIntegrand
  exact (by fun_prop : ContinuousAt (fun u : ℝ => (1-(u : ℂ))*z^2) t).mul
    (((stripSec_continuous (scaled_re hz ht)).comp (f := fun u : ℝ => (u : ℂ)*z)
      (by fun_prop)).neg)

theorem stripIntegral_upper {z : ℂ} (hz : |z.re| < 1) (hi : 0 < z.im) :
    (∫ t in (0 : ℝ)..1, stripIntegrand z t) = upperStripH z - stripConstant := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun _ ht => stripRemainder_deriv hi ht.1)
    ((stripIntegrand_continuous hz).intervalIntegrable_of_Icc zero_le_one)
    (stripRemainder_zero hi) ?_
  have h := (stripRemainder_deriv hi zero_lt_one).continuousAt
  simpa [stripRemainder] using h.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))

theorem stripIntegral_vertical {z : ℂ} (hz : |z.re| < 1) :
    Continuous (fun y : ℝ => ∫ t in (0 : ℝ)..1, stripIntegrand (z+y*I) t) := by
  let clamp := fun t : ℝ => max 0 (min 1 t)
  have hc : Continuous clamp := by unfold clamp; fun_prop
  have hb (t : ℝ) : clamp t ∈ Icc (0 : ℝ) 1 :=
    ⟨le_max_left .., max_le zero_le_one (min_le_left ..)⟩
  let f := fun y t : ℝ => stripIntegrand (z+y*I) (clamp t)
  have he : (fun y : ℝ => ∫ t in (0 : ℝ)..1, stripIntegrand (z+y*I) t) =
      fun y => ∫ t in (0 : ℝ)..1, f y t := by
    funext y
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le zero_le_one]
    intro t ht
    simp only [f, clamp, min_eq_right ht.2, max_eq_right ht.1]
  rw [he]
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
  let g := fun p : ℝ × ℝ => (clamp p.2 : ℂ)*(z+p.1*I)
  have hg : Continuous g := by unfold g; fun_prop
  have hs : Continuous (fun p => stripSec (g p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hr : |(g p).re| < 1 :=
      scaled_re (z := z+p.1*I) (by simpa [mul_re] using hz) (hb p.2)
    exact (stripSec_continuous hr).comp hg.continuousAt
  change Continuous (fun p : ℝ × ℝ => (1-(clamp p.2 : ℂ))*(z+p.1*I)^2 * (-stripSec (g p)))
  exact Continuous.mul (by fun_prop) hs.neg

theorem stripIntegral_nonneg_im {z : ℂ} (hz : |z.re| < 1) (hi : 0 ≤ z.im) :
    stripU z.re z.im = stripConstant + (∫ t in (0 : ℝ)..1, stripIntegrand z t).re := by
  have h : Tendsto (fun y : ℝ => stripU (z+y*I).re (z+y*I).im) (𝓝[>] 0)
      (𝓝 (stripU z.re z.im)) := by
    have hc : Continuous (fun y : ℝ => stripU (z+y*I).re (z+y*I).im) :=
      stripU_continuous.comp (by fun_prop : Continuous (fun y : ℝ => ((z+y*I).re,(z+y*I).im)))
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h' : Tendsto (fun y : ℝ => stripConstant +
      (∫ t in (0 : ℝ)..1, stripIntegrand (z+y*I) t).re) (𝓝[>] 0)
      (𝓝 (stripConstant + (∫ t in (0 : ℝ)..1, stripIntegrand z t).re)) := by
    have hc := (continuous_const (y := stripConstant)).fun_add (continuous_re.comp (stripIntegral_vertical hz))
    simpa [Function.comp_def] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  apply tendsto_nhds_unique h
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hiy : 0 < (z+y*I).im := by simpa [mul_im] using add_pos_of_nonneg_of_pos hi (show 0 < y from hy)
  rw [stripIntegral_upper (by simpa [mul_re] using hz) hiy, sub_re, ofReal_re,
    upperStripH_re hiy.le]
  ring

theorem stripIntegral_eq {z : ℂ} (hz : |z.re| < 1) :
    stripU z.re z.im = stripConstant + (∫ t in (0 : ℝ)..1, stripIntegrand z t).re := by
  rcases le_total 0 z.im with h|h
  · exact stripIntegral_nonneg_im hz h
  have he := stripIntegral_nonneg_im (z := -z) (by simpa using hz) (by simpa using h)
  have hg : stripIntegrand (-z) = stripIntegrand z := by
    funext t
    simp only [stripIntegrand, stripSec, neg_sq, mul_neg, neg_div, cos_neg]
  rw [hg, neg_re, neg_im, stripU_even, show stripU z.re (-z.im) = stripU z.re z.im by
    simp [stripU]] at he
  exact he

end Vienna27B
