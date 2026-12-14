module

public import Vienna27B.StripSeries

@[expose] public section

noncomputable section

open Complex Set Filter
open scoped Real Topology

namespace Vienna27B

def stripPhase (z : ℂ) := exp ((π : ℂ)*z/2*I)

def stripSec (z : ℂ) := (cos ((π : ℂ)*z/2))⁻¹

def stripSeriesTerm (m : ℕ) (z : ℂ) :=
  (-1 : ℂ)^m * stripPhase z ^ (2*m+1) / ((2*m+1 : ℕ) : ℂ)^2

def stripSeriesFirst (m : ℕ) (z : ℂ) :=
  ((π : ℂ)/2*I) * ((-1 : ℂ)^m * stripPhase z ^ (2*m+1) / ((2*m+1 : ℕ) : ℂ))

def stripSeriesSecond (m : ℕ) (z : ℂ) :=
  ((π : ℂ)/2*I)^2 * ((-1 : ℂ)^m * stripPhase z ^ (2*m+1))

def upperStripH (z : ℂ) := -I*z + 8/(π : ℂ)^2 * ∑' m, stripSeriesTerm m z

def upperStripD (z : ℂ) := -I + 8/(π : ℂ)^2 * ∑' m, stripSeriesFirst m z

theorem stripPhase_deriv (z : ℂ) :
    HasDerivAt stripPhase (stripPhase z * ((π : ℂ)/2*I)) z := by
  unfold stripPhase
  simpa only [mul_one] using
    ((((hasDerivAt_id' z).const_mul (π : ℂ)).div_const 2).mul_const I).cexp

theorem stripPhase_norm (z : ℂ) : ‖stripPhase z‖ = Real.exp (-π/2*z.im) := by
  rw [stripPhase, Complex.norm_exp]
  congr 1
  rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← ofReal_inv]
  simp [Complex.mul_re, Complex.mul_im]
  ring

theorem stripPhase_lt {z : ℂ} (hz : 0 < z.im) : ‖stripPhase z‖ < 1 := by
  rw [stripPhase_norm, Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hz

theorem stripPhase_pow_deriv (z : ℂ) (m : ℕ) :
    HasDerivAt (fun w => stripPhase w ^ (2*m+1))
      (((2*m+1 : ℕ) : ℂ) * stripPhase z ^ (2*m+1) * ((π : ℂ)/2*I)) z := by
  convert (stripPhase_deriv z).pow (2*m+1) using 1
  rw [Nat.add_sub_cancel, pow_succ]
  ring

theorem stripSeries_deriv (m : ℕ) (z : ℂ) :
    HasDerivAt (stripSeriesTerm m) (stripSeriesFirst m z) z := by
  have hn : ((2*m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*m)
  convert ((stripPhase_pow_deriv z m).const_mul ((-1 : ℂ)^m)).div_const
    (((2*m+1 : ℕ) : ℂ)^2) using 1
  · rfl
  · unfold stripSeriesFirst
    field_simp

theorem stripSeries_second (m : ℕ) (z : ℂ) :
    HasDerivAt (stripSeriesFirst m) (stripSeriesSecond m z) z := by
  have hn : ((2*m+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*m)
  convert (((stripPhase_pow_deriv z m).const_mul ((-1 : ℂ)^m)).div_const
    ((2*m+1 : ℕ) : ℂ)).const_mul ((π : ℂ)/2*I) using 1
  · rfl
  · unfold stripSeriesSecond
    field_simp

theorem stripSeries_bound (m : ℕ) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖stripSeriesTerm m z‖ ≤ oddSquare m := by
  have hp : ‖stripPhase z‖ ≤ 1 := by
    rw [stripPhase_norm, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.pi_pos]) hz
  simp only [stripSeriesTerm, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast, oddSquare]
  push_cast
  exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hp) (by positivity)

theorem stripSeries_summable {z : ℂ} (hz : 0 ≤ z.im) :
    Summable (fun m => stripSeriesTerm m z) :=
  Summable.of_norm_bounded oddSquare_hasSum.summable fun m => stripSeries_bound m hz

theorem stripSeries_re (m : ℕ) (z : ℂ) :
    (stripSeriesTerm m z).re = stripTerm m z.re z.im := by
  have he : stripPhase z ^ (2*m+1) =
      exp ((((2*m+1 : ℕ) : ℂ) * ((π : ℂ)*z/2*I))) := (Complex.exp_nat_mul ..).symm
  have h1 : (((2*m+1 : ℕ) : ℂ) * ((π : ℂ)*z/2*I)).re =
      (2*(m : ℝ)+1)*(-π/2*z.im) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im]; ring
  have h2 : (((2*m+1 : ℕ) : ℂ) * ((π : ℂ)*z/2*I)).im =
      (2*(m : ℝ)+1)*(π/2*z.re) := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← ofReal_inv]
    simp [Complex.mul_re, Complex.mul_im]; ring_nf; simp
  rw [stripSeriesTerm, he, show (-1 : ℂ)^m = (((-1 : ℝ)^m : ℝ) : ℂ) by push_cast; rfl,
    show ((2*m+1 : ℕ) : ℂ)^2 = ((((2*m+1 : ℕ) : ℝ)^2 : ℝ) : ℂ) by push_cast; rfl,
    div_eq_mul_inv, ← ofReal_inv, mul_re, ofReal_im, mul_zero, sub_zero, ofReal_re,
    mul_re, ofReal_im, zero_mul, sub_zero, ofReal_re, Complex.exp_re, h1, h2, stripTerm, oddSquare]
  push_cast
  ring

theorem upperStripH_re {z : ℂ} (hz : 0 ≤ z.im) :
    (upperStripH z).re = stripU z.re z.im := by
  rw [upperStripH, show (8 : ℂ)/(π : ℂ)^2 = ((8/π^2 : ℝ) : ℂ) by push_cast; rfl,
    add_re, mul_re (↑(8/π^2 : ℝ)), ofReal_re, ofReal_im, zero_mul, sub_zero, Complex.re_tsum (stripSeries_summable hz)]
  simp only [stripSeries_re, stripU, abs_of_nonneg hz, neg_mul, neg_re, I_mul_re, neg_neg]

theorem stripPhase_local {z : ℂ} (hz : 0 < z.im) :
    ∃ r ε : ℝ, 0 ≤ r ∧ r < 1 ∧ 0 < ε ∧ ∀ w ∈ Metric.ball z ε, ‖stripPhase w‖ ≤ r := by
  obtain ⟨r,hr,hr'⟩ := exists_between (stripPhase_lt hz)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp
    ((stripPhase_deriv z).continuousAt.norm (gt_mem_nhds hr))
  exact ⟨r,ε,(norm_nonneg _).trans hr.le,hr',hε,fun _ hw => le_of_lt (he hw)⟩

theorem stripSeriesFirst_bound {w : ℂ} {r : ℝ} (hr : r < 1) (h : ‖stripPhase w‖ ≤ r) (m : ℕ) :
    ‖stripSeriesFirst m w‖ ≤ ‖(π : ℂ)/2*I‖ * r^m := by
  rw [stripSeriesFirst, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast]
  apply (div_le_self (by positivity) (by push_cast; simp)).trans
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans
    (pow_le_pow_of_le_one ((norm_nonneg _).trans h) hr.le (by omega))

theorem stripSeriesSecond_bound {w : ℂ} {r : ℝ} (hr : r < 1) (h : ‖stripPhase w‖ ≤ r) (m : ℕ) :
    ‖stripSeriesSecond m w‖ ≤ ‖((π : ℂ)/2*I)^2‖ * r^m := by
  rw [stripSeriesSecond, norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact (pow_le_pow_left₀ (norm_nonneg _) h _).trans
    (pow_le_pow_of_le_one ((norm_nonneg _).trans h) hr.le (by omega))

theorem stripSeriesFirst_sum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m => stripSeriesFirst m z) ((π : ℂ)/2*I * arctan (stripPhase z)) :=
  (Complex.hasSum_arctan (stripPhase_lt hz)).mul_left _

theorem stripSeriesSecond_sum {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m => stripSeriesSecond m z)
      (((π : ℂ)/2*I)^2 * (stripPhase z * (1 - (-(stripPhase z)^2))⁻¹)) := by
  have hr : ‖-(stripPhase z)^2‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (stripPhase_lt hz) (by norm_num)
  apply (((hasSum_geometric_of_norm_lt_one hr).mul_left (stripPhase z)).mul_left
    (((π : ℂ)/2*I)^2)).congr_fun
  intro m
  rw [stripSeriesSecond, neg_eq_neg_one_mul ((stripPhase z)^2), mul_pow (-1 : ℂ), ← pow_mul, pow_succ]
  ring

theorem upperStripH_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt upperStripH (upperStripD z) z := by
  obtain ⟨r,ε,hr,hr',hε,he⟩ := stripPhase_local hz
  have h := hasDerivAt_tsum_of_isPreconnected (g := stripSeriesTerm) (g' := stripSeriesFirst)
    ((summable_geometric_of_lt_one hr hr').mul_left ‖(π : ℂ)/2*I‖)
    Metric.isOpen_ball (convex_ball z ε).isPreconnected (fun m w _ => stripSeries_deriv m w)
    (fun m w hw => stripSeriesFirst_bound hr' (he w hw) m)
    (Metric.mem_ball_self hε) (stripSeries_summable hz.le) (Metric.mem_ball_self hε)
  unfold upperStripH upperStripD
  have he := (((hasDerivAt_id' z).const_mul (-I)).add (h.const_mul (8/(π : ℂ)^2)))
  rw [mul_one] at he
  exact he

theorem stripSec_eq (z : ℂ) :
    stripSec z = 2 * (stripPhase z * (1 - (-(stripPhase z)^2))⁻¹) := by
  rw [stripSec, cos, neg_mul, exp_neg, ← stripPhase]
  have he : stripPhase z ≠ 0 := exp_ne_zero _
  rw [show stripPhase z + (stripPhase z)⁻¹ = (1 - (-(stripPhase z)^2))/stripPhase z by
    field_simp; ring, inv_div, div_div_eq_mul_div, div_eq_mul_inv, mul_assoc]

theorem upperStripD_deriv {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt upperStripD (-stripSec z) z := by
  obtain ⟨r,ε,hr,hr',hε,he⟩ := stripPhase_local hz
  have h := hasDerivAt_tsum_of_isPreconnected (g := stripSeriesFirst) (g' := stripSeriesSecond)
    ((summable_geometric_of_lt_one hr hr').mul_left ‖((π : ℂ)/2*I)^2‖)
    Metric.isOpen_ball (convex_ball z ε).isPreconnected (fun m w _ => stripSeries_second m w)
    (fun m w hw => stripSeriesSecond_bound hr' (he w hw) m)
    (Metric.mem_ball_self hε) (stripSeriesFirst_sum hz).summable (Metric.mem_ball_self hε)
  rw [(stripSeriesSecond_sum hz).tsum_eq] at h
  convert ((h.const_mul (8/(π : ℂ)^2)).const_add (-I)) using 1
  · rfl
  · rw [stripSec_eq, mul_pow, I_sq]
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring

end Vienna27B
