module

public import Vienna27B.BoundaryCurvature

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset

namespace Vienna27B.RationalCertificate

variable {a b : ℝ}

theorem curvature_integrable (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable boundaryCurvature volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact boundaryCurvature_continuous.mono (Icc_subset_Icc ha hb)

/-- Bound the integral on a grid cell by the area of its chord trapezoid. -/
theorem curvature_chord (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    2 * (∫ x in a..b, boundaryCurvature x) ≤
      (b-a)*(boundaryCurvature a + boundaryCurvature b) := by
  have hf := curvature_integrable ha hab.le hb
  have hg : IntervalIntegrable (fun x => boundaryCurvature (a+b-x)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab.le]
    apply boundaryCurvature_continuous.comp (by fun_prop)
    intro x hx
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have he (x : ℝ) (hx : x ∈ Icc a b) :
      boundaryCurvature x + boundaryCurvature (a+b-x) ≤ boundaryCurvature a + boundaryCurvature b := by
    let s := (b-x)/(b-a)
    let t := (x-a)/(b-a)
    have hp := sub_pos.mpr hab
    have hs := div_nonneg (sub_nonneg.mpr hx.2) hp.le
    have ht := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have hh : s + t = 1 := by dsimp [s,t]; field_simp; ring
    have hu : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.le.trans hb⟩
    have hv : b ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hab.le, hb⟩
    have h₁ := boundaryCurvature_convex.2 hu hv hs ht hh
    have h₂ := boundaryCurvature_convex.2 hv hu hs ht hh
    change boundaryCurvature (s*a+t*b) ≤ s*boundaryCurvature a+t*boundaryCurvature b at h₁
    change boundaryCurvature (s*b+t*a) ≤ s*boundaryCurvature b+t*boundaryCurvature a at h₂
    rw [show s*a+t*b=x by dsimp [s,t]; field_simp; ring] at h₁
    rw [show s*b+t*a=a+b-x by dsimp [s,t]; field_simp; ring] at h₂
    linarith [congrArg (fun c => c*(boundaryCurvature a + boundaryCurvature b)) hh]
  have h := intervalIntegral.integral_mono_on hab.le (hf.add hg)
    (intervalIntegrable_const (c := boundaryCurvature a + boundaryCurvature b)) he
  rw [intervalIntegral.integral_add hf hg, intervalIntegral.integral_comp_sub_left,
    add_sub_cancel_right, add_sub_cancel_left, intervalIntegral.integral_const, smul_eq_mul] at h
  linarith

theorem curvature_grid (d : ℕ) [NeZero d] :
    0 ≤ ∑ i : Fin d, boundaryCurvature ((i.val : ℝ)/d) := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  let p (i : ℕ) : ℝ := (i : ℝ) / d
  let f (i : ℕ) := boundaryCurvature (p i)
  have hp : p 0 = 0 := by simp [p]
  have hq : p d = 1 := div_self hd.ne'
  have hzero : f d = f 0 := by
    have he := boundaryCurvature_complement (x := 0) (by norm_num)
    simpa [f, hq, hp] using he
  have hi (k : ℕ) (hk : k < d) : 0 ≤ p k ∧ p k < p (k+1) ∧ p (k+1) ≤ 1 := by
    unfold p
    exact ⟨by positivity, (div_lt_div_iff_of_pos_right hd).mpr (by push_cast; linarith),
      (div_le_one hd).mpr (by exact_mod_cast hk)⟩
  have hh : (∑ k ∈ range d, 2 * ∫ x in p k..p (k+1), boundaryCurvature x) ≤
      ∑ k ∈ range d, (1/(d : ℝ))*(f k+f (k+1)) := by
    apply sum_le_sum
    intro k hk
    obtain ⟨ha,hab,hb⟩ := hi k (mem_range.mp hk)
    rw [show 1/(d : ℝ) = p (k+1)-p k by unfold p; push_cast; ring]
    exact curvature_chord ha hab hb
  have hsum : ∑ k ∈ range d, f (k+1) = ∑ k ∈ range d, f k := by
    have ht := sum_range_sub f d
    rwa [sum_sub_distrib, hzero, sub_self, sub_eq_zero] at ht
  rw [← mul_sum, intervalIntegral.sum_integral_adjacent_intervals (fun k hk =>
    curvature_integrable (hi k hk).1 (hi k hk).2.1.le (hi k hk).2.2),
    hp, hq, boundaryCurvature_integral, mul_zero, ← mul_sum, sum_add_distrib, hsum] at hh
  rw [Fin.sum_univ_eq_sum_range (fun i => boundaryCurvature ((i : ℝ)/d))]
  change 0 ≤ ∑ i ∈ range d, f i
  linarith [nonneg_of_mul_nonneg_right hh (by positivity : 0 < 1/(d : ℝ))]

end Vienna27B.RationalCertificate
