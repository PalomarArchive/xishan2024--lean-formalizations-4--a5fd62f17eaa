module

public import Vienna27B.Catalan
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

noncomputable section

open Real Set Filter

namespace Vienna27B

def stripTerm (m : ℕ) (x y : ℝ) :=
  (-1 : ℝ)^m * exp ((2*m+1)*(-π/2*y)) * cos ((2*m+1)*(π/2*x)) * oddSquare m

/-- The real part of the strip function, expanded from the upper half-strip
and extended by reflection. -/
def stripU (x y : ℝ) :=
  |y| + 8/π^2 * ∑' m : ℕ, stripTerm m x |y|

theorem stripTerm_bound (m : ℕ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ‖stripTerm m x y‖ ≤ oddSquare m := by
  have he : exp ((2*(m : ℝ)+1)*(-π/2*y)) ≤ 1 := by
    rw [exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) hy)
  have ho : 0 ≤ oddSquare m := by unfold oddSquare; positivity
  rw [stripTerm, norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg ho, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs]
  exact mul_le_of_le_one_left ho ((mul_le_of_le_one_left (abs_nonneg _) he).trans (abs_cos_le_one _))

theorem stripTerm_sum (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    Summable (fun m => stripTerm m x y) :=
  Summable.of_norm_bounded oddSquare_hasSum.summable fun m => stripTerm_bound m x hy

theorem stripU_continuous : Continuous (fun p : ℝ × ℝ => stripU p.1 p.2) := by
  unfold stripU
  refine continuous_snd.abs.add (continuous_const.mul (continuous_tsum (fun m => ?_)
    oddSquare_hasSum.summable (fun m p => stripTerm_bound m p.1 (abs_nonneg p.2))))
  unfold stripTerm
  fun_prop

theorem stripU_growth (x y : ℝ) : |stripU x y - (|y|)| ≤ 1 := by
  have hs := stripTerm_sum x (abs_nonneg y)
  have h : ‖∑' m, stripTerm m x |y|‖ ≤ π^2/8 :=
    (norm_tsum_le_tsum_norm hs.norm).trans
      ((hs.norm.tsum_le_tsum (fun m => stripTerm_bound m x (abs_nonneg y))
        oddSquare_hasSum.summable).trans_eq oddSquare_hasSum.tsum_eq)
  rw [stripU, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 8/π^2),
    ← Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp)

theorem stripU_zero : stripU 0 0 = stripConstant := by
  simp [stripU, stripTerm, stripConstant, catalanConstant, div_mul_eq_mul_div]

theorem stripU_even (x y : ℝ) : stripU (-x) y = stripU x y := by
  simp [stripU, stripTerm]

theorem stripU_right (y : ℝ) : stripU 1 y = |y| := by
  have he (m : ℕ) : stripTerm m 1 |y| = 0 := by
    rw [stripTerm, show (2*(m : ℝ)+1)*(π/2*1) = π/2+m*π by ring, cos_add_nat_mul_pi,
      cos_pi_div_two]
    ring
  simp [stripU, he]

theorem stripU_left (y : ℝ) : stripU (-1) y = |y| := by rw [stripU_even, stripU_right]

def stripSlope (m : ℕ) (y : ℝ) :=
  (-π/2) * ((-1 : ℝ)^m * exp (-π/2*y)^(2*m+1) / (2*m+1))

theorem stripTerm_deriv (m : ℕ) (y : ℝ) :
    HasDerivAt (stripTerm m 0) (stripSlope m y) y := by
  have h := (((((hasDerivAt_id' y).const_mul (-π/2)).const_mul
    (2*(m : ℝ)+1)).exp).const_mul ((-1 : ℝ)^m)).mul_const (oddSquare m)
  unfold stripTerm
  simp only [mul_zero, cos_zero, mul_one]
  convert h using 1
  rw [stripSlope, ← exp_nat_mul]
  push_cast
  unfold oddSquare
  field_simp

theorem stripSlope_bound {a y : ℝ} (ha : 0 < a) (hy : a < y) (m : ℕ) :
    ‖stripSlope m y‖ ≤ π/2 * exp (-π/2*a)^m := by
  have he : exp (-π/2*y) ≤ exp (-π/2*a) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hy.le (by linarith [pi_pos]))
  have hl : exp (-π/2*a) ≤ 1 := exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos]) ha.le)
  simp only [stripSlope, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (by positivity : 0 ≤ 2*(m : ℝ)+1),
    Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (div_le_self (by positivity) (by simp)).trans
    ((pow_le_pow_left₀ (exp_pos _).le he _).trans
      (pow_le_pow_of_le_one (exp_pos _).le hl (by omega)))

theorem stripU_deriv_center {y : ℝ} (hy : 0 < y) :
    HasDerivAt (stripU 0) (1 - 4/π * arctan (exp (-π/2*y))) y := by
  have h1 {a : ℝ} (ha : 0 < a) : exp (-π/2*a) < 1 :=
    exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (by linarith [pi_pos]) ha)
  have h2 : 0 < y/2 := by linarith
  have hm : y ∈ Ioi (y/2) := by exact half_lt_self hy
  have hs := hasDerivAt_tsum_of_isPreconnected
    (g := fun m => stripTerm m 0) (g' := stripSlope)
    ((summable_geometric_of_lt_one (exp_pos _).le (h1 h2)).mul_left (π/2))
    isOpen_Ioi isPreconnected_Ioi (fun i x _ => stripTerm_deriv i x)
    (fun i x hx => stripSlope_bound h2 hx i) hm (stripTerm_sum 0 hy.le) hm
  have ht : (∑' m, stripSlope m y) = -π/2 * arctan (exp (-π/2*y)) := by
    apply HasSum.tsum_eq
    apply ((hasSum_arctan (show ‖exp (-π/2*y)‖ < 1 by
      rw [Real.norm_of_nonneg (exp_pos _).le]; exact h1 hy)).mul_left (-π/2)).congr_fun
    intro m
    simp [stripSlope]
  rw [ht] at hs
  have h := (hasDerivAt_id' y).add (hs.const_mul (8/π^2))
  rw [show 1 - 4/π * arctan (exp (-π/2*y)) =
    1 + 8/π^2 * (-π/2 * arctan (exp (-π/2*y))) by field_simp; ring]
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hy] with t ht
  simp only [stripU, abs_of_pos (show 0 < t from ht), Pi.add_apply]

theorem stripU_center (y : ℝ) : stripConstant ≤ stripU 0 y := by
  have h : MonotoneOn (stripU 0) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x =>
      1 - 4/π * arctan (exp (-π/2*x))) (convex_Ici 0)
      ((stripU_continuous.comp (continuous_const.prodMk continuous_id)).continuousOn) ?_ ?_
    · rw [interior_Ici]
      exact fun _ hx => (stripU_deriv_center hx).hasDerivWithinAt
    · rw [interior_Ici]
      intro x hx
      have he := arctan_mono (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith [pi_pos] : -π/2 ≤ 0)
        (show 0 < x from hx).le))
      rw [arctan_one] at he
      exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by field_simp))
  rw [← stripU_zero, show stripU 0 y = stripU 0 |y| by simp [stripU]]
  exact h (mem_Ici.mpr le_rfl) (abs_nonneg y) (abs_nonneg y)

end Vienna27B
