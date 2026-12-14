module

public import Vienna27B.IntegralError

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Vienna27B.RationalCertificate

variable {d k : ℕ} {z x : ℝ}

def centeredS (z : ℝ) : ℝ :=
  if z = 0 then 1/3 else (sin z - z*cos z)/(sin z)^3

def symmetricS (x : ℝ) : ℝ := centeredS (π/2*(x-1/2))

theorem centeredS_eq (hz : z ≠ 0) (hs : sin z ≠ 0) :
    centeredS z = (1-z*cot z) / sin z^2 := by
  rw [centeredS, ite_eq_right hz, cot_eq_cos_div_sin]
  field_simp

theorem centeredS_neg (z : ℝ) : centeredS (-z) = centeredS z := by
  simp only [centeredS, neg_eq_zero, sin_neg, cos_neg]
  split
  · rfl
  · rw [neg_pow, show (-1 : ℝ) ^ 3 = -1 by norm_num]
    ring

private def trigDiff (a z : ℝ) := sin z - z*cos z - a*sin z^3

private theorem trigDiff_deriv (a z : ℝ) :
    HasDerivAt (trigDiff a) (sin z * (z - 3*a*sin z*cos z)) z := by
  have hd := ((hasDerivAt_sin z).sub ((hasDerivAt_id' z).mul (hasDerivAt_cos z))).sub
    (((hasDerivAt_sin z).pow 3).const_mul a)
  convert hd using 1
  · rfl
  · norm_num
    ring

private theorem trigDiff_compare (a c : ℝ) (hz : 0 ≤ z) (hu : z ≤ π/4)
    (h : ∀ y ∈ Ioo 0 (π/4), 0 ≤ c*(y - 3*a*sin y*cos y)) :
    0 ≤ c * trigDiff a z := by
  have hm : MonotoneOn (fun y => c * trigDiff a y) (Icc 0 (π/4)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => c*(sin y *
      (y - 3*a*sin y*cos y))) (convex_Icc _ _) (by unfold trigDiff; fun_prop) ?_ ?_
    · exact fun y _ => ((trigDiff_deriv a y).const_mul c).hasDerivWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [mul_left_comm]
      exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hy.1.le (by linarith [hy.2, pi_pos])) (h y hy)
  simpa [trigDiff] using hm (show 0 ∈ Icc 0 (π/4) from ⟨le_rfl, by positivity⟩) ⟨hz, hu⟩ hz

theorem centeredS_bounds_nonneg (hz : 0 ≤ z) (hu : z ≤ π/4) :
    1/3 ≤ centeredS z ∧ centeredS z ≤ 2 := by
  rcases hz.eq_or_lt with e|hp
  · norm_num [← e, centeredS]
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  rw [centeredS, ite_eq_right hp.ne', le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor
  · have h := trigDiff_compare (1/3) 1 hz hu (by
      intro y hy
      have h₁ := sin_pos_of_pos_of_lt_pi hy.1 (by linarith [hy.2, pi_pos])
      nlinarith [sin_le hy.1.le, mul_le_of_le_one_right h₁.le (cos_le_one y)])
    unfold trigDiff at h
    linarith
  · have h := trigDiff_compare 2 (-1) hz hu (by
      intro y hy
      have hc := cos_le_cos_of_nonneg_of_le_pi hy.1.le
        (show π/3 ≤ π by linarith [pi_pos]) (by linarith [pi_pos, hy.2])
      rw [cos_pi_div_three] at hc
      have hl : 1/2*y ≤ sin y := by
        apply le_trans _ (mul_le_sin hy.1.le (by linarith [pi_pos, hy.2]))
        exact mul_le_mul_of_nonneg_right
          ((le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])) hy.1.le
      nlinarith [mul_le_mul hl hc (by linarith [hy.1]) (by linarith [hy.1]), hy.1])
    unfold trigDiff at h
    linarith

theorem symmetricS_bounds (hx : x ∈ Ioo (0 : ℝ) 1) :
    1/3 ≤ symmetricS x ∧ symmetricS x ≤ 2 := by
  have h : |π/2*(x-1/2)| ≤ π/4 := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π/2)]
    exact (mul_le_mul_of_nonneg_left (show |x-1/2| ≤ 1/2 from
      abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) (by positivity : 0 ≤ π/2)).trans
      (by linarith)
  have hs := centeredS_bounds_nonneg (abs_nonneg _) h
  rcases le_total 0 (π/2*(x-1/2)) with h|h
  · rwa [abs_of_nonneg h] at hs
  · rwa [abs_of_nonpos h, centeredS_neg] at hs

theorem symmetricS_complement (x : ℝ) : symmetricS (1-x) = symmetricS x := by
  unfold symmetricS
  rw [show π/2*(1-x-1/2) = -(π/2*(x-1/2)) by ring, centeredS_neg]

def symmetricMean (d k : ℕ) : ℝ := bernsteinMean d k symmetricS / d

theorem symmetricS_integrable (d k : ℕ) :
    IntegrableOn (fun x => bernsteinKernel d k x * symmetricS x) (Ioo (0 : ℝ) 1) := by
  have hb : IntegrableOn (fun _ : ℝ => (d.choose k : ℝ) * 2) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hb.mono' ?_ ?_
  · apply Measurable.aestronglyMeasurable
    refine (bernsteinKernel_continuous d k).measurable.mul ?_
    unfold symmetricS centeredS
    exact Measurable.ite (measurableSet_eq_fun (by fun_prop) (by fun_prop))
      measurable_const (by fun_prop)
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    rw [norm_mul]
    refine mul_le_mul (bernsteinKernel_bound d k hx) ?_ (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_trans (by norm_num) (symmetricS_bounds hx).1)]
    exact (symmetricS_bounds hx).2

theorem symmetricMean_lower (hk : k < d) :
    1/(3*((d : ℝ)+1)) ≤ symmetricMean d k := by
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
  have h : bernsteinMean d k (fun _ => 1/3) ≤ bernsteinMean d k symmetricS := by
    refine mul_le_mul_of_nonneg_left (setIntegral_mono_on
      (bernstein_integrable d k continuous_const) (symmetricS_integrable d k)
      measurableSet_Ioo ?_) hp.le
    intro x hx
    exact mul_le_mul_of_nonneg_left (symmetricS_bounds hx).1 (bernsteinKernel_nonneg d k hx)
  rw [symmetricMean, le_div_iff₀ hp]
  apply le_trans _ h
  rw [show (fun _ : ℝ => (1 : ℝ)/3) = fun x => (1/3 : ℝ) * (1-x)^0 by simp,
    bernsteinMean_const_mul, bernstein_moment hk.le, moment, rise, rise]
  push_cast
  field_simp
  exact le_rfl

theorem integral_complement (f : ℝ → ℝ) :
    (∫ x in Ioo (0 : ℝ) 1, f (1-x)) = ∫ x in Ioo (0 : ℝ) 1, f x := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]

theorem bernsteinKernel_complement (hk : k ≤ d) (x : ℝ) :
    bernsteinKernel d (d-k) (1-x) = bernsteinKernel d k x := by
  rw [bernsteinKernel, bernsteinKernel, Nat.sub_sub_self hk, Nat.choose_symm hk, sub_sub_cancel]
  ring

theorem symmetricMean_eq (hk : k ≤ d) : symmetricMean d (d-k) = symmetricMean d k := by
  unfold symmetricMean bernsteinMean
  rw [← integral_complement (fun x => bernsteinKernel d (d-k) x * symmetricS x)]
  simp_rw [bernsteinKernel_complement hk, symmetricS_complement]

theorem symmetricMean_sub [NeZero d] (j k : Fin d) :
    symmetricMean d (j-k).val = symmetricMean d (k-j).val := by
  by_cases h : k-j = 0
  · rw [← sub_eq_zero.mp h]
  rw [← neg_sub k j, opposite_val h, symmetricMean_eq (k-j).isLt.le]

end Vienna27B.RationalCertificate
