module

public import Vienna15.MomentPolynomial
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

noncomputable section
open Filter
open scoped Topology
namespace Vienna15

def symmetricDimension (a k : ℕ) := (a + k - 1).choose k
def momentB (m n k : ℕ) := symmetricDimension ((m*n)^2) k
def momentC (m n k : ℕ) := symmetricDimension m k * symmetricDimension n k
def momentFactor (m n k : ℕ) := 4 * gridSize (m*n) k * momentB m n k * momentC m n k

theorem symmetricDimension_pos {a : ℕ} (ha : 0 < a) (k : ℕ) :
    0 < symmetricDimension a k := Nat.choose_pos (by omega)

theorem momentFactor_pos {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    0 < momentFactor m n k :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (gridSize_pos (Nat.mul_pos hm hn) hk))
    (symmetricDimension_pos (pow_pos (Nat.mul_pos hm hn) _) _))
    (Nat.mul_pos (symmetricDimension_pos hm _) (symmetricDimension_pos hn _))

theorem symmetricDimension_bound {a k : ℕ} (ha : 0 < a) (hk : 1 ≤ k) :
    symmetricDimension a k ≤ a^(a-1) * k^(a-1) := by
  rw [symmetricDimension, show a + k - 1 = k + (a - 1) by omega,
    Nat.choose_symm_add, ← mul_pow]
  refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
  nlinarith [Nat.mul_le_mul_left (a-1) hk, Nat.sub_add_cancel ha]

theorem gridSize_bound {d k : ℕ} (hk : 1 ≤ k) :
    gridSize d k ≤ (8*d^2 + 1)^(2*d*(d+1)) * k^(2*d*(d+1)) := by
  rw [gridSize, ← mul_pow, add_mul, one_mul]
  exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (Nat.add_le_add_left hk _) _)

def growthConstant (m n : ℕ) :=
  let d := m*n
  4 * (8*d^2 + 1)^(2*d*(d+1)) * (d^2)^(d^2-1) * (m^(m-1) * n^(n-1))

def growthExponent (m n : ℕ) :=
  let d := m*n
  2*d*(d+1) + (d^2-1) + ((m-1) + (n-1))

theorem momentFactor_bound {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    momentFactor m n k ≤ growthConstant m n * k ^ growthExponent m n := by
  refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (gridSize_bound (d := m*n) hk))
    (symmetricDimension_bound (pow_pos (Nat.mul_pos hm hn) 2) hk))
    (Nat.mul_le_mul (symmetricDimension_bound hm hk) (symmetricDimension_bound hn hk))).trans_eq ?_
  dsimp only [growthConstant, growthExponent]
  rw [pow_add, pow_add, pow_add]
  ring

theorem eventual_momentFactor_lt_pow {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ k : ℕ in atTop, (momentFactor m n k : ℝ) < r ^ k := by
  have hr0 := zero_lt_one.trans hr
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one (growthExponent m n)
    (inv_nonneg.mpr hr0.le) (inv_lt_one_of_one_lt₀ hr)).const_mul (growthConstant m n : ℝ)
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop 1] with k h hk
  have hl : (momentFactor m n k : ℝ) ≤ (growthConstant m n : ℝ) * k ^ growthExponent m n := by
    exact_mod_cast momentFactor_bound hm hn hk
  refine hl.trans_lt ?_
  change (growthConstant m n : ℝ) * (k ^ growthExponent m n * r⁻¹ ^ k) < 1 at h
  rwa [← mul_assoc, inv_pow, ← div_eq_mul_inv, div_lt_one (pow_pos hr0 _)] at h

theorem exists_stopping_degree {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {g : ℝ} (hg : 0 < g) :
    ∃ k : ℕ, 1 ≤ k ∧ (momentFactor m n k : ℝ) < (1+g)^k :=
  ((eventually_ge_atTop 1).and (eventual_momentFactor_lt_pow hm hn
    (lt_add_of_pos_right 1 hg))).exists

end Vienna15
