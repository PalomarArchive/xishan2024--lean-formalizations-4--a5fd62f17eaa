module

public import Vienna27B.CoefficientSeries

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Vienna27B.RationalCertificate

variable {d k j : ℕ}

/-- All beta moments up to degree 33 have the same denominator after padding. -/
theorem pad_moment (d k : ℕ) (hj : j ≤ 33) :
    moment d k j * (rise (d+1) 34 : ℝ) = momentNum d k j := by
  have hp := rise_pos (d+1) j
  have he : rise (d+1) 34 = (d+1) * rise (d+2) j * rise (d+j+2) (33-j) := by
    rw [show 34 = 1+j+(33-j) by omega, rise_add, rise_add _ 1 j, rise, rise]
    rw [show d+1+(1+j) = d+j+2 by omega]
    simp
  rw [he, moment, momentNum]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp

set_option maxHeartbeats 800000 in
theorem bracket_common_denominator (hd : 2 ≤ d) (hk : k < d) (hj : j ≤ 33) :
    bracket d k j * denom d = (posNum d k j : ℝ) - negNum d k j := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hy : (((d : ℝ)-k)/d)^j * (d : ℝ)^33 = ((d : ℝ)-k)^j * (d : ℝ)^(33-j) := by
    rw [div_pow]
    conv_lhs => rhs; rw [show (33 : ℕ) = j+(33-j) by omega, pow_add]
    field_simp
  unfold bracket denom posNum negNum
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sub hk.le]
  rw [← pad_moment d k hj, ← pad_moment d k (by omega : j-1 ≤ 33)]
  generalize (rise (d+1) 34 : ℝ) = D, moment d k j = A, moment d k (j-1) = B
  have hden : (2 : ℝ) * (d : ℝ)^33 = 2*d^32*d := by ring
  rw [add_mul, sub_mul]
  rw [show (((d : ℝ) - k) / d) ^ j * (2 * d^33 * D) =
    2 * (((d : ℝ)-k)/d)^j * (d : ℝ)^33 * D by ring,
    mul_assoc (2 : ℝ) _ ((d : ℝ)^33), hy, hden]
  field_simp
  ring

def exactPart (f : ℕ → ℕ → ℕ → ℕ) (d k : ℕ) : ℝ :=
  (∑ i ∈ range 17, (coefficients[i]! : ℝ) * (f d k (2*i+1) : ℝ)) / (denom d : ℝ)

def headSum (d k : ℕ) : ℝ :=
  ∑ i ∈ range 17, (coefficients[i]! : ℝ) * bracket d k (2*i+1)

theorem denom_pos (hd : 2 ≤ d) : 0 < denom d := by
  have hr : 0 < rise (d+1) 34 := by exact_mod_cast rise_pos d 34
  have hd0 : 0 < d := by omega
  unfold denom
  positivity

theorem head_split (hd : 2 ≤ d) (hk : k < d) :
    headSum d k = exactPart posNum d k - exactPart negNum d k := by
  have hp : (denom d : ℝ) ≠ 0 := by exact_mod_cast (denom_pos hd).ne'
  unfold headSum exactPart
  rw [← sub_div, eq_div_iff hp, sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [mul_assoc, bracket_common_denominator hd hk (by omega), mul_sub]

private theorem floor_bounds (a b : ℕ) (hb : 0 < b) :
    ((a/b : ℕ) : ℝ) ≤ (a : ℝ) / b ∧ (a : ℝ) / b ≤ ((a/b : ℕ) : ℝ)+1 := by
  have hp : (0 : ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  · rw [mul_comm]
    exact_mod_cast (Nat.lt_mul_div_succ a hb).le

theorem part_bounds (f : ℕ → ℕ → ℕ → ℕ) (hd : 2 ≤ d) (k : ℕ) :
    (part f d k : ℝ) ≤ exactPart f d k ∧ exactPart f d k ≤ (part f d k : ℝ) + 1 := by
  have h := floor_bounds (total (fun i => coefficients[i]! * f d k (2*i+1)) 17)
    (denom d) (denom_pos hd)
  rw [cast_total] at h
  simpa only [part, exactPart, Nat.cast_mul] using h

theorem head_error (hd : 2 ≤ d) (hk : k < d) :
    |(unitScale : ℝ) * (∑ i ∈ range 17, term d k i) - headSum d k| ≤ 6800 := by
  rw [headSum, mul_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h : (∑ _ ∈ range 17, (400 : ℝ)) = 6800 := by norm_num
  rw [← h]
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  have hi0 : (i : ℝ) ≤ 16 := by exact_mod_cast (show i ≤ 16 by omega)
  have hd0 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hb : |bracket d k (2*i+1)| ≤ 400 := by
    apply (bracket_bound hd hk i).trans
    rw [← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
    nlinarith
  rw [term, ← mul_assoc, ← sub_mul, abs_mul]
  exact (mul_le_mul (rCoeff_interval hi') hb (abs_nonneg _) zero_le_one).trans (by norm_num)

theorem radius_bound (d : ℕ) :
    (unitScale : ℝ) * (6 / 4^18 * (2 + 1296/((d : ℝ)+1))) + 6801 ≤ radius d := by
  have h := (floor_bounds (6*(2*(d+1)+1296)*unitScale) (4^18*(d+1)) (by positivity)).2
  rw [radius, Nat.cast_add, Nat.cast_ofNat]
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] at h
  have he : (unitScale : ℝ) * (6 / 4^18 * (2 + 1296/((d : ℝ)+1))) =
      6*(2*((d : ℝ)+1)+1296)*unitScale / (4^18*((d : ℝ)+1)) := by
    field_simp
  rw [he]
  linarith

/-- The integer intervals contain the full infinite series, including its tail. -/
theorem series_enclosed (hd : 2 ≤ d) : Encloses d (seriesError d) := by
  intro k _ hk
  have ht := mul_le_mul_of_nonneg_left (tail_estimate hd hk) scale_pos.le
  rw [← abs_of_pos scale_pos, ← abs_mul, abs_of_pos scale_pos, mul_sub] at ht
  have hc := head_error hd hk
  rw [head_split hd hk] at hc
  have hp := part_bounds posNum hd k
  have hn := part_bounds negNum hd k
  have hr := radius_bound d
  apply abs_le.mpr
  constructor <;> linarith [abs_le.mp ht, abs_le.mp hc]

/-- The strict finite-dimensional estimate following (11). -/
theorem smallDimension_margin (hd : 2 ≤ d) (hu : d < 96) (hm : 1 ≤ k) (hk : k < d) :
    2176119 / 10000000 < ((d : ℝ)+1) * coefficientMargin d (seriesError d) k :=
  checked_margin hd hu hm hk (series_enclosed hd)

end Vienna27B.RationalCertificate
