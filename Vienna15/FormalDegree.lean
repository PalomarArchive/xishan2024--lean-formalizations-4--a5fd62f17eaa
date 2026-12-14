module

public import Vienna15.FormalInner
public import Vienna15.ReductionDegree

@[expose] public section

noncomputable section
open MvPolynomial
namespace Vienna15

variable {m n : ℕ}

private theorem natDegree_zero {τ R : Type*} [CommRing R] (n : ℕ) :
    ((n : MvPolynomial τ R) + 1).totalDegree = 0 := by
  rw [← map_natCast (C : R →+* MvPolynomial τ R), ← map_one (C : R →+* MvPolynomial τ R),
    ← map_add, totalDegree_C]

theorem formalTail_coeffDegree (i : ProductCoordinate m n) :
    CoefficientDegree (formalTail m n i) 1 := by
  intro u
  rw [formalTail, coeff_map]
  apply ParameterDegree.const
  rw [coeff_neg, totalDegree_neg, coeff_pderiv]
  refine (totalDegree_mul _ _).trans ?_
  rw [natDegree_zero, add_zero]
  exact (rationalObjective_degree m n).2 _

theorem formalSextic_coeffDegree (m n : ℕ) :
    CoefficientDegree (formalSextic m n) 1 := by
  unfold formalSextic
  apply CoefficientDegree.add
  · intro u
    rw [coeff_map]
    exact .const ((rationalObjective_degree m n).2 u)
  · have h : ParameterDegree
        (Polynomial.X * Polynomial.C (C (C (1/6 : ℚ))) : EpsilonRing m n) (1+0) :=
      .mul .var (.const (by simp))
    exact .mul (.const h) (.sum fun i => .pow_X i 6)

theorem formalWeights_coeffDegree (m n : ℕ) (i j : Fin 2) :
    CoefficientDegree (formalWeights m n i j) 1 := by
  fin_cases i <;> fin_cases j <;> simp only [formalWeights, twoWeights,
    Matrix.diagonal_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue, ↓reduceIte, Fin.zero_ne_one, one_ne_zero]
  · exact .one
  · exact .zero
  · exact .zero
  · exact .sub (.const .var) (formalSextic_coeffDegree m n)

theorem formalH_degree (i j : InnerIndex m n) :
    ParameterDegree (formalH m n i j) (innerL m n + 1) :=
  clearedHermite_degree 5 (formalTail m n) formalTail_coeffDegree _ _
    (formalWeights_coeffDegree m n) i j

theorem inner_characteristic_degree (m n i : ℕ) :
    ParameterDegree ((formalH m n).charpoly.coeff i) (innerD m n) :=
  ParameterDegree.charpoly (formalH m n) formalH_degree i

theorem coefficientG_degree (m n i j : ℕ) :
    (coefficientG m n i j).totalDegree ≤ 2 * innerD m n :=
  (inner_characteristic_degree m n i).2 j

theorem coefficientG_above (m n i j : ℕ) (hj : innerD m n < j) :
    coefficientG m n i j = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt ((inner_characteristic_degree m n i).1.trans_lt hj)

end Vienna15
