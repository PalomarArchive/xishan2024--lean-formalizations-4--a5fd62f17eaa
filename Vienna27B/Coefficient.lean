module

public import Vienna27B.Triangle
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Vienna27B

/-- Skew part of the coefficient error on opposite arc lengths. -/
def coefficientSkew (d : ℕ) (e : ℕ → ℝ) (m : ℕ) : ℝ := e (d-m) - e m

/-- Absolute triangle weights incident to one edge of separation `m`. -/
def incidentTriangleWeight (d : ℕ) (e : ℕ → ℝ) (m : ℕ) : ℝ :=
  let t := coefficientSkew d e
  (∑ j ∈ Finset.Ico 1 m, |t j + t (m-j) - t m|) +
    ∑ j ∈ Finset.Ico (m+1) d, |t m + t (j-m) - t j|

theorem incidentTriangleWeight_upper {d m : ℕ} (hm : 1 ≤ m) (hmd : m < d)
    (e : ℕ → ℝ) (b : ℝ) (hb : ∀ k : ℕ, 1 ≤ k → k < d → |e k| ≤ b) :
    incidentTriangleWeight d e m ≤ 6 * (d - 2 : ℝ) * b := by
  have ht {k : ℕ} (hk : 1 ≤ k) (hkd : k < d) : |coefficientSkew d e k| ≤ 2*b := by
    unfold coefficientSkew
    linarith [abs_sub (e (d-k)) (e k), hb k hk hkd, hb (d-k) (by omega) (by omega)]
  have ht3 {i j k : ℕ} (hi : 1 ≤ i) (hid : i < d) (hj : 1 ≤ j) (hjd : j < d)
      (hk : 1 ≤ k) (hkd : k < d) :
      |coefficientSkew d e i + coefficientSkew d e j - coefficientSkew d e k| ≤ 6*b := by
    linarith [abs_sub (coefficientSkew d e i + coefficientSkew d e j) (coefficientSkew d e k),
      abs_add_le (coefficientSkew d e i) (coefficientSkew d e j), ht hi hid, ht hj hjd, ht hk hkd]
  have h1 : (∑ j ∈ Finset.Ico 1 m,
      |coefficientSkew d e j + coefficientSkew d e (m-j) - coefficientSkew d e m|) ≤
      ∑ _j ∈ Finset.Ico 1 m, 6*b := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
    exact ht3 hjl (by omega) (by omega) (by omega) hm hmd
  have h2 : (∑ j ∈ Finset.Ico (m+1) d,
      |coefficientSkew d e m + coefficientSkew d e (j-m) - coefficientSkew d e j|) ≤
      ∑ _j ∈ Finset.Ico (m+1) d, 6*b := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hjl,hju⟩ := Finset.mem_Ico.mp hj
    exact ht3 hm hmd (by omega) (by omega) (by omega) hju
  have hcard : (((Finset.Ico 1 m).card + (Finset.Ico (m+1) d).card : ℕ) : ℝ) =
      (d : ℝ) - 2 := by
    rw [Nat.card_Ico, Nat.card_Ico, show m-1+(d-(m+1)) = d-2 by omega,
      Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]
  calc
    _ ≤ (∑ _j ∈ Finset.Ico 1 m, 6*b) + (∑ _j ∈ Finset.Ico (m+1) d, 6*b) := add_le_add h1 h2
    _ = ((Finset.Ico 1 m).card + (Finset.Ico (m+1) d).card : ℕ) * (6*b) := by
      simp [Finset.sum_const, nsmul_eq_mul, add_mul]
    _ = _ := by rw [hcard]; ring

/-- The elementary completion-of-squares part of the large dimension
coefficient estimate. No range restriction on `q` is needed. -/
theorem largeDimension_moment_bracket {d : ℝ} (hd : 96 ≤ d) (q : ℝ) :
    3*(d+2)/(4*(d+3)) + q - 3*(d-6)/(4*(d+3))*q^2 < 9/8 := by
  let A := 3*(d-6)/(4*(d+3))
  have hd₆ : 0 < d-6 := by linarith
  have hd₃ : 0 < d+3 := by linarith
  have hA : 0 < A := by dsimp [A]; positivity
  have h : q - A*q^2 ≤ 1/(4*A) := by
    apply (le_div_iff₀ (by positivity : 0 < 4*A)).2
    nlinarith [sq_nonneg (2*A*q-1)]
  have he : 1/(4*A) = (d+3)/(3*(d-6)) := by
    dsimp [A]
    field_simp
  have hu : (d+3)/(3*(d-6)) ≤ 3/8 := by
    apply (div_le_iff₀ (by positivity : 0 < 3*(d-6))).2
    linarith
  have hv : 3*(d+2)/(4*(d+3)) < 3/4 := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*(d+3))).2
    linarith
  rw [he] at h
  change _ + q - A*q^2 < _
  linarith

theorem largeDimension_coefficient_error {d : ℝ} (hd : 96 ≤ d) (e q : ℝ)
    (hmoment : (d+1)*(d+2)*|e| ≤ Real.pi^2/8 *
      (3*(d+2)/(4*(d+3)) + q - 3*(d-6)/(4*(d+3))*q^2)) :
    |e| ≤ 45/(32*(d+1)*(d+2)) := by
  have hp : Real.pi ^ 2 < 10 := by
    nlinarith [Real.pi_pos, Real.pi_lt_d2,
      mul_pos Real.pi_pos (sub_pos.mpr Real.pi_lt_d2)]
  have hpos : 0 < d+1 := by linarith
  have hpos₂ : 0 < d+2 := by linarith
  have h1 := (mul_le_mul_of_nonneg_left (largeDimension_moment_bracket hd q).le
    (by positivity : 0 ≤ Real.pi^2/8))
  have h2 : (d+1)*(d+2)*|e| ≤ 45/32 := by linarith
  apply (le_div_iff₀ (by positivity : 0 < 32*(d+1)*(d+2))).2
  linear_combination 32*h2

/-- The margin used in the final large-dimension weighted comparison. -/
def coefficientMargin (d : ℕ) (e : ℕ → ℝ) (m : ℕ) : ℝ :=
  1 / (3*((d : ℝ)+1)) + e m - 2 * incidentTriangleWeight d e m / (d : ℝ)

theorem largeDimension_margin {d m : ℕ} (hd : 96 ≤ d) (hm : 1 ≤ m) (hmd : m < d)
    (e : ℕ → ℝ) (he : ∀ k : ℕ, 1 ≤ k → k < d →
      |e k| ≤ 45/(32*((d : ℝ)+1)*((d : ℝ)+2))) :
    ((d : ℝ)+1) * coefficientMargin d e m > 1/8 := by
  let b : ℝ := 45/(32*((d : ℝ)+1)*((d : ℝ)+2))
  have hd' : (96 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have hp₁ : 0 < (d : ℝ)+1 := by linarith
  have hp₂ : 0 < (d : ℝ)+2 := by linarith
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have h₁ := incidentTriangleWeight_upper hm hmd e b he
  have h₂ : -(b : ℝ) ≤ e m := by linarith [neg_abs_le (e m), he m hm hmd]
  have h₃ : 2 * incidentTriangleWeight d e m / (d : ℝ) ≤ 12*b := by
    apply (div_le_iff₀ hp).2
    nlinarith
  have h₄ : ((d : ℝ)+1) * b = 45/(32*((d : ℝ)+2)) := by
    dsimp [b]
    field_simp
  have h₅ : 45/(32*((d : ℝ)+2)) ≤ 45/(32*98) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    linarith
  have h₆ : 1/3 - 13 * (45/(32*((d : ℝ)+2))) ≤
      ((d : ℝ)+1) * coefficientMargin d e m := by
    have hq :
        1/(3*((d : ℝ)+1)) - 13*b ≤ coefficientMargin d e m := by
      unfold coefficientMargin
      linarith
    have hq' := mul_le_mul_of_nonneg_left hq hp₁.le
    rw [mul_sub, show ((d : ℝ)+1) * (1/(3*((d : ℝ)+1))) = 1/3 by field_simp,
      show ((d : ℝ)+1) * (13*b) = 13 * (((d : ℝ)+1)*b) by ring, h₄] at hq'
    exact hq'
  linarith

end Vienna27B
