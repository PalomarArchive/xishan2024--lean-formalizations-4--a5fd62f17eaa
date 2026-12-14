module

public import Vienna15.TensorSignature

@[expose] public section

noncomputable section
open Matrix
namespace Vienna15

variable {ι κ R : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem matrixSignature_blockDiagonal (M : κ → Matrix ι ι ℝ) (h : ∀ k, (M k).IsSymm) :
    matrixSignature (blockDiagonal M) = ∑ k, matrixSignature (M k) := by
  choose U d hU hd using fun k => symmetric_diagonalization (M k) (h k)
  have hB : (blockDiagonal U)ᵀ * blockDiagonal U = 1 := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul]
    simp_rw [hU]
    exact blockDiagonal_one
  have he : blockDiagonal M = blockDiagonal U *
      diagonal (fun x : ι × κ => d x.2 x.1) * (blockDiagonal U)ᵀ := by
    rw [← blockDiagonal_diagonal, blockDiagonal_transpose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    exact congrArg blockDiagonal (funext hd)
  rw [he, matrixSignature_congruent_orthogonal _ _ hB,
    matrixSignature_diagonal, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [hd k, matrixSignature_congruent_orthogonal _ _ (hU k), matrixSignature_diagonal]

variable [CommRing R]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem symm_blockDiagonal (M : κ → Matrix ι ι R) (h : ∀ k, (M k).IsSymm) :
    (blockDiagonal M).IsSymm := by
  rw [IsSymm, blockDiagonal_transpose]
  exact congrArg blockDiagonal (funext h)

theorem charpoly_blockDiagonal (M : κ → Matrix ι ι R) :
    (blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have he : (blockDiagonal M).charmatrix = blockDiagonal fun k => (M k).charmatrix := by
    apply Matrix.ext
    rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases h : k = l
    · subst l
      simp [charmatrix_apply, diagonal_apply, blockDiagonal_apply]
    · simp [blockDiagonal_apply, h]
  rw [charpoly, he, det_blockDiagonal]
  rfl

end Vienna15
