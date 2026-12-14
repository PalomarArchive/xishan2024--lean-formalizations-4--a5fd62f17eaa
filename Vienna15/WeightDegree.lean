module

public import Vienna15.OuterQuotient

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Kronecker
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ) (ε : ℝ)

theorem eval_atEpsilon (z : WitnessCoordinate m n → ℝ) :
    (MvPolynomial.eval z).comp (atEpsilon s ε) = evalInner s z ε := by
  apply Polynomial.ringHom_ext
  · intro a
    rw [evalInner_C, RingHom.comp_apply]
    have h : atEpsilon s ε (Polynomial.C a) = MvPolynomial.map (evalLambda s) a :=
      Polynomial.eval₂_C _ _
    rw [h, MvPolynomial.eval_map]
    rfl
  · rw [evalInner_X, RingHom.comp_apply]
    have h : atEpsilon s ε Polynomial.X = C ε := Polynomial.eval₂_X _ _
    rw [h, eval_C]

theorem witnessMatrix_degree (i j : InnerIndex m n) :
    (witnessMatrix s ε i j).totalDegree ≤ 2 * (innerL m n + 1) := by
  let p := formalH m n i j
  change (Polynomial.eval₂ (MvPolynomial.map (evalLambda s)) (C ε) p).totalDegree ≤ _
  rw [Polynomial.eval₂_eq_sum_range]
  apply mvDegree_sum
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_pow, totalDegree_C, add_zero]
  exact (degree_map_le _ _).trans ((formalH_degree i j).2 k)

section Tensor
variable {σ ι R : Type} [CommRing R] (W : MvPolynomial σ R)
    (H : Matrix ι ι (MvPolynomial σ R)) (d : ℕ)

theorem shiftBlock_degree (hH : ∀ i j, (H i j).totalDegree ≤ d)
    (k : ℕ) (i j : Fin k ⊕ ι) : (shiftBlock H k i j).totalDegree ≤ d := by
  cases i <;> cases j <;> simp [shiftBlock, Matrix.one_apply, hH]
  split <;> simp

theorem tensorWeight_degree (hW : W.totalDegree ≤ 2)
    (hH : ∀ i j, (H i j).totalDegree ≤ d)
    (k : ℕ) (i j : weightIndex ι k) :
    (tensorWeight W H k i j).totalDegree ≤ 4 + k*d := by
  induction k with
  | zero =>
    change Fin 2 at i j
    change (diagonal ![W,W^2] i j).totalDegree ≤ _
    fin_cases i <;> fin_cases j <;> simp
    · omega
    · exact (totalDegree_pow _ _).trans (by omega)
  | succ k ih =>
    change weightIndex ι k × (Fin (k + 1) ⊕ ι) at i j
    change (tensorWeight W H k i.1 j.1 * shiftBlock H (k+1) i.2 j.2).totalDegree ≤ _
    rw [Nat.succ_mul, ← add_assoc]
    exact (totalDegree_mul _ _).trans
      (Nat.add_le_add (ih i.1 j.1) (shiftBlock_degree H d hH _ i.2 j.2))
end Tensor

theorem outerWeight_degree (i j : OuterWeightIndex m n) :
    (outerWeight s ε i j).totalDegree ≤ 4 + 2 * innerD m n := by
  have h := tensorWeight_degree _ _ _ (ballWeight_degree m n) (witnessMatrix_degree s ε)
    (innerT m n) i j
  rw [← mul_assoc, mul_comm (innerT m n) 2, mul_assoc] at h
  exact h

end Vienna15
