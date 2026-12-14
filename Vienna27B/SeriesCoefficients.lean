module

public import Vienna27B.RationalCertificate
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

open Finset Real

namespace Vienna27B.RationalCertificate

def bernoulliDen : ℕ := 200560490130

def bernoulliNum (n : ℕ) : ℤ :=
  ([200560490130, -100280245065, 33426748355, 0, -6685349671, 0, 4775249765, 0, -6685349671,
    0, 15193976525, 0, -50764578271, 0, 233987238485, 0, -1422406456471, 0, 11025046391645,
    0, -106121417400271, 0, 1241895261612005, 0, -17364578000033671, 0, 285902421635395565,
    0, -5474946602643188671, 0, 120653354922346558325, 0, -3031735699207849905271,
    0, 86163723379372590236285] : List ℤ).getD n 0

private def binomialSum (n : ℕ) : ℕ → ℤ
  | 0 => 0
  | k+1 => binomialSum n k +
    ↑(n.factorial / (k.factorial * (n-k).factorial)) * bernoulliNum k

private def checkBernoulli (n : ℕ) : Bool :=
  decide (binomialSum (n+1) (n+1) = if n = 0 then (bernoulliDen : ℤ) else 0)

set_option maxHeartbeats 0 in
private theorem bernoulli_rows : (List.range 35).all checkBernoulli = true := by decide +kernel

private theorem binomialSum_cast (n k : ℕ) (hk : k ≤ n) :
    (binomialSum n k : ℚ) =
      ∑ i ∈ range k, (n.choose i : ℚ) * (bernoulliNum i : ℚ) := by
  induction k with
  | zero => simp [binomialSum]
  | succ k ih =>
    rw [binomialSum, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih (by omega),
      sum_range_succ, Nat.choose_eq_factorial_div_factorial (show k ≤ n by omega)]

theorem bernoulli_table {n : ℕ} (hn : n < 35) :
    (bernoulliNum n : ℚ) = (bernoulliDen : ℚ) * bernoulli n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := of_decide_eq_true (List.all_eq_true.mp bernoulli_rows n (List.mem_range.mpr hn))
    have hs : (∑ i ∈ range (n+1), ((n+1).choose i : ℚ) * (bernoulliNum i : ℚ)) =
        (bernoulliDen : ℚ) * ∑ i ∈ range (n+1), ((n+1).choose i : ℚ) * bernoulli i := by
      rw [← binomialSum_cast _ _ le_rfl, hc, sum_bernoulli]
      by_cases h : n = 0 <;> simp [h]
    rw [mul_sum, sum_range_succ, sum_range_succ] at hs
    have he : (∑ i ∈ range n, ((n+1).choose i : ℚ) * (bernoulliNum i : ℚ)) =
        ∑ i ∈ range n, (bernoulliDen : ℚ) * (((n+1).choose i : ℚ) * bernoulli i) := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_range.mp hi
      rw [ih i hi' (by omega), mul_left_comm]
    rw [he, add_right_inj, Nat.choose_succ_self_right, mul_left_comm (bernoulliDen : ℚ)] at hs
    exact mul_left_cancel₀ (by positivity : ((n+1 : ℕ) : ℚ) ≠ 0) hs

def piFloor : ℕ := 314159265358979323846
def twicePiScale : ℕ := 200000000000000000000

def factor (i : ℕ) : ℕ :=
  unitScale * 2 * (2^(2*i+1)-1) * (bernoulliNum (2*i+2)).natAbs

def divisor (i : ℕ) : ℕ := bernoulliDen * (2*i+2).factorial * twicePiScale^(2*i+1)

private def checkCoeff (i : ℕ) : Bool :=
  decide (coefficients[i]! * divisor i ≤ factor i * piFloor^(2*i+1) ∧
    factor i * (piFloor+1)^(2*i+1) ≤ (coefficients[i]!+1)*divisor i)

set_option maxHeartbeats 0 in
private theorem coefficient_rows : (List.range 17).all checkCoeff = true := by decide +kernel

noncomputable section

/-- The coefficient of degree 2i + 1 in the regular part of the cosecant. -/
def rCoeff (i : ℕ) : ℝ :=
  2 * (2^(2*i+1)-1) * |(bernoulli (2*i+2) : ℝ)| / ((2*i+2).factorial : ℝ) *
    (π / 2)^(2*i+1)

private theorem pi_interval :
    (piFloor : ℝ) ≤ twicePiScale * (π / 2) ∧
    (twicePiScale : ℝ) * (π / 2) ≤ piFloor + 1 := by
  norm_num [piFloor, twicePiScale]
  constructor <;> linarith [Real.pi_gt_d20, Real.pi_lt_d20]

theorem rCoeff_interval {i : ℕ} (hi : i < 17) :
    |(unitScale : ℝ) * rCoeff i - (coefficients[i]! : ℝ)| ≤ 1 := by
  have ht : (bernoulliNum (2*i+2) : ℝ) =
      (bernoulliDen : ℝ) * (bernoulli (2*i+2) : ℝ) := by
    exact_mod_cast bernoulli_table (n := 2*i+2) (by omega)
  have hB : (0 : ℝ) < bernoulliDen := by norm_num [bernoulliDen]
  have hD : (0 : ℝ) < twicePiScale := by norm_num [twicePiScale]
  have hfact : (0 : ℝ) < (2*i+2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hd : (0 : ℝ) < divisor i := by unfold divisor; push_cast; positivity
  have hmul : (unitScale : ℝ)*rCoeff i * divisor i =
      (factor i : ℝ) * (twicePiScale * (π / 2) : ℝ)^(2*i+1) := by
    unfold rCoeff divisor factor
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub (show 1 ≤ 2^(2*i+1) by
      exact Nat.one_le_pow _ _ (by decide)), Nat.cast_one, Nat.cast_natAbs, Int.cast_abs, ht, abs_mul,
      abs_of_pos hB, mul_pow]
    field_simp
  have hh := of_decide_eq_true (List.all_eq_true.mp coefficient_rows i (List.mem_range.mpr hi))
  have h₁ : (coefficients[i]! : ℝ) * divisor i ≤ factor i * (piFloor : ℝ)^(2*i+1) := by
    exact_mod_cast hh.1
  have h₂ : (factor i : ℝ) * ((piFloor : ℝ)+1)^(2*i+1) ≤
      ((coefficients[i]! : ℝ)+1)*divisor i := by exact_mod_cast hh.2
  have lo := h₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) pi_interval.1 (2*i+1)) (by positivity))
  have up := (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) pi_interval.2 (2*i+1)) (by positivity : (0 : ℝ) ≤ factor i)).trans h₂
  rw [← hmul] at lo up
  exact abs_le.mpr ⟨by linarith [le_of_mul_le_mul_right lo hd],
    by linarith [le_of_mul_le_mul_right up hd]⟩

theorem rCoeff_nonneg (i : ℕ) : 0 ≤ rCoeff i := by
  have h : 0 ≤ (2 : ℝ)^(2*i+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  unfold rCoeff
  positivity

theorem rCoeff_bound (i : ℕ) : rCoeff i < 3 / 4^(i+1) := by
  have hZ := hasSum_zeta_nat (Nat.succ_ne_zero i)
  rw [show 2 * (i+1) = 2*i+2 by omega, show 2*i+2-1 = 2*i+1 by omega] at hZ
  have hle := hasSum_le (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ (2*i+2))
    (g := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) (fun k => by
      by_cases h : k = 0
      · simp [h]
      have hk : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ hk (by omega))) hZ hasSum_zeta_two
  have ha := abs_of_nonneg (hZ.nonneg (by intro k; positivity))
  rw [← ha] at hle
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*i+2).factorial)] at hle
  have hpow : (4 : ℝ)^(i+1) = 2^(2*i+1)*2 := by
    rw [show (4 : ℝ) = 2^2 by norm_num, ← pow_mul, show 2*(i+1) = (2*i+1)+1 by omega, pow_succ]
  have hf : (0 : ℝ) < (2*i+2).factorial := by exact_mod_cast Nat.factorial_pos _
  have hpi := pi_pos
  apply (lt_div_iff₀ (by positivity)).mpr
  apply lt_of_mul_lt_mul_right _ pi_pos.le
  calc
    rCoeff i * 4^(i+1) * π =
        4 * ((2^(2*i+1)-1) * π^(2*i+2) * |(bernoulli (2*i+2) : ℝ)| /
          ((2*i+2).factorial : ℝ)) := by
      unfold rCoeff
      rw [hpow, div_pow, pow_succ π (2*i+1)]
      field_simp
      ring
    _ ≤ 4 * (2^(2*i+1) * π^(2*i+2) * |(bernoulli (2*i+2) : ℝ)| /
          ((2*i+2).factorial : ℝ)) := by
      gcongr
      linarith
    _ ≤ 4 * (π^2 / 6) := by linarith
    _ < 3 * π := by nlinarith [Real.pi_lt_four]

end

end Vienna27B.RationalCertificate
