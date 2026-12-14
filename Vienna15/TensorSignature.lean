module

public import Vienna15.TensorDiagonal
public import Vienna15.CharacteristicSignature

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker
namespace Vienna15

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixSignature_kronecker (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (ha : A.IsSymm) (hb : B.IsSymm) :
    matrixSignature (A ⊗ₖ B) = matrixSignature A * matrixSignature B := by
  obtain ⟨U,d,hU,rfl⟩ := symmetric_diagonalization A ha
  obtain ⟨V,e,hV,rfl⟩ := symmetric_diagonalization B hb
  rw [matrixSignature_congruent_orthogonal _ _ hU,
    matrixSignature_congruent_orthogonal _ _ hV,
    mul_kronecker_mul, mul_kronecker_mul]
  have ht : Uᵀ ⊗ₖ Vᵀ = (U ⊗ₖ V)ᵀ := rfl
  rw [ht, matrixSignature_congruent_orthogonal _ _ (orthogonal_kronecker U V hU hV),
    diagonal_kronecker_diagonal, matrixSignature_diagonal, matrixSignature_diagonal,
    matrixSignature_diagonal, Fintype.sum_prod_type]
  simp only [coeffSign_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem matrixSignature_fromBlocks (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ)
    (ha : A.IsSymm) (hb : B.IsSymm) :
    matrixSignature (fromBlocks A 0 0 B) = matrixSignature A + matrixSignature B := by
  obtain ⟨U,d,hU,rfl⟩ := symmetric_diagonalization A ha
  obtain ⟨V,e,hV,rfl⟩ := symmetric_diagonalization B hb
  rw [matrixSignature_congruent_orthogonal _ _ hU,
    matrixSignature_congruent_orthogonal _ _ hV, diagonalization_blocks,
    matrixSignature_congruent_orthogonal _ _ (orthogonal_blocks U V hU hV),
    matrixSignature_diagonal, matrixSignature_diagonal, matrixSignature_diagonal,
    Fintype.sum_sum_type]
  rfl

theorem matrixSignature_neg (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    matrixSignature (-M) = -matrixSignature M := by
  obtain ⟨U,d,hU,rfl⟩ := symmetric_diagonalization M hM
  rw [matrixSignature_congruent_orthogonal _ _ hU, ← Matrix.neg_mul, ← Matrix.mul_neg,
      diagonal_neg, matrixSignature_congruent_orthogonal _ _ hU,
      matrixSignature_diagonal, matrixSignature_diagonal]
  simp only [coeffSign_neg, Finset.sum_neg_distrib]

theorem shiftBlock_signature (M : Matrix ι ι ℝ) (hM : M.IsSymm) (j : ℕ) :
    matrixSignature (shiftBlock M j) = (j : ℤ) - matrixSignature M := by
  rw [shiftBlock, matrixSignature_fromBlocks _ _ (by exact transpose_one) hM.neg,
    matrixSignature_neg M hM, ← diagonal_one, matrixSignature_diagonal]
  simp [coeffSign, sub_eq_add_neg]

theorem tensorWeight_signature (W : ℝ) (H : Matrix ι ι ℝ) (hH : H.IsSymm) (k : ℕ) :
    matrixSignature (tensorWeight W H k) = (coeffSign W + coeffSign (W ^ 2)) *
      ∏ j ∈ Finset.range k, ((j : ℤ) + 1 - matrixSignature H) := by
  induction k with
  | zero =>
    change matrixSignature (diagonal ![W,W^2]) = _
    rw [matrixSignature_diagonal, Fin.sum_univ_two]
    simp
  | succ k ih =>
    change matrixSignature (tensorWeight W H k ⊗ₖ shiftBlock H (k+1)) = _
    rw [matrixSignature_kronecker _ _ (tensorWeight_symm W H hH k) (shiftBlock_symm H hH _),
      ih, shiftBlock_signature H hH, Finset.prod_range_succ, Nat.cast_succ, mul_assoc]

theorem tensorWeight_indicator (W : ℝ) (H : Matrix ι ι ℝ) (hH : H.IsSymm) (T : ℕ)
    (h0 : 0 ≤ matrixSignature H) (hT : matrixSignature H ≤ (T : ℤ)) :
    matrixSignature (tensorWeight W H T) =
      if 0 < W ∧ matrixSignature H = 0 then 2 * (T.factorial : ℤ) else 0 := by
  have hs : (matrixSignature H).toNat ≤ T := by omega
  have hz : (matrixSignature H).toNat = 0 ↔ matrixSignature H = 0 := by omega
  rw [tensorWeight_signature W H hH]
  simpa only [outerSignatureWeight, Int.toNat_of_nonneg h0, hz]
    using outerSignatureWeight_eq W hs

end Vienna15
