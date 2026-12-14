module

public import Vienna15.Signs
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

@[expose] public section

/-! Scalar signature calculation for the tensor weight in the outer form.
The inertial identities for matrices and Hermite quotients are separate steps. -/

open scoped BigOperators

namespace Vienna15

noncomputable section

/-- Signature of diag(W,W²) multiplied by the integer signatures j-S
of the remaining factors in the tensor weight. -/
def outerSignatureWeight (W : ℝ) (S T : ℕ) : ℤ :=
  (coeffSign W + coeffSign (W ^ 2)) *
    ∏ i ∈ Finset.range T, ((i : ℤ) + 1 - (S : ℤ))

theorem diagonalSignatureWeight (W : ℝ) :
    coeffSign W + coeffSign (W ^ 2) = if 0 < W then 2 else 0 := by
  rcases lt_trichotomy W 0 with h | rfl | h
  · have hsq : 0 < W ^ 2 := sq_pos_of_ne_zero (ne_of_lt h)
    simp [coeffSign, hsq, h, not_lt_of_ge h.le]
  · simp
  · simp [coeffSign, h, pow_pos h]

/-- With 0 ≤ S ≤ T, the weight counts exactly the witnesses in the open ball
whose inner signature vanishes. The sphere, exterior and every nonzero S
contribute zero. -/
theorem outerSignatureWeight_eq (W : ℝ) {S T : ℕ} (hST : S ≤ T) :
    outerSignatureWeight W S T = if 0 < W ∧ S = 0 then 2 * (T.factorial : ℤ) else 0 := by
  rw [outerSignatureWeight, diagonalSignatureWeight]
  by_cases hW : 0 < W
  · by_cases hS : S = 0
    · subst S
      clear hST
      have hp : (∏ i ∈ Finset.range T, ((i : ℤ) + 1)) = (T.factorial : ℤ) := by
        induction T with
        | zero => simp
        | succ k ih =>
          rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
          exact mul_comm _ _
      simp [hW, hp]
    · have hm : S - 1 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
      have hz : ((S - 1 : ℕ) : ℤ) + 1 - (S : ℤ) = 0 := by omega
      have hp : (∏ i ∈ Finset.range T, ((i : ℤ) + 1 - (S : ℤ))) = 0 :=
        Finset.prod_eq_zero hm hz
      simp [hW, hS, hp]
  · simp [hW]

end

end Vienna15
