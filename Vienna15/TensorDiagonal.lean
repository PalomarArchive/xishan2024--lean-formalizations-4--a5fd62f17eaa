module

public import Vienna15.TensorWeight
public import Mathlib.Analysis.Matrix.Spectrum

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker
namespace Vienna15

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem symmetric_diagonalization (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    ∃ (U : Matrix ι ι ℝ) (d : ι → ℝ), Uᵀ * U = 1 ∧ M = U * diagonal d * Uᵀ := by
  have hh : M.IsHermitian := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
      using congrFun (congrFun hM i) j
  let U : Matrix ι ι ℝ := hh.eigenvectorUnitary
  have hstar : star U = Uᵀ := by ext i j; simp
  refine ⟨U,hh.eigenvalues,?_,?_⟩
  · rw [← hstar]
    exact Unitary.coe_star_mul_self hh.eigenvectorUnitary
  · have he := hh.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at he
    change M = U * diagonal hh.eigenvalues * star U at he
    rwa [hstar] at he

theorem orthogonal_kronecker (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    (U ⊗ₖ V)ᵀ * (U ⊗ₖ V) = 1 := by
  change (Uᵀ ⊗ₖ Vᵀ) * (U ⊗ₖ V) = 1
  rw [← mul_kronecker_mul, hu, hv, one_kronecker_one]

theorem orthogonal_blocks (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ)
    (hu : Uᵀ * U = 1) (hv : Vᵀ * V = 1) :
    (fromBlocks U 0 0 V)ᵀ * fromBlocks U 0 0 V = 1 := by
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add, hu, hv, fromBlocks_one]

theorem diagonalization_blocks (U : Matrix ι ι ℝ) (V : Matrix κ κ ℝ)
    (d : ι → ℝ) (e : κ → ℝ) :
    fromBlocks (U * diagonal d * Uᵀ) 0 0 (V * diagonal e * Vᵀ) =
      fromBlocks U 0 0 V * diagonal (Sum.elim d e) * (fromBlocks U 0 0 V)ᵀ := by
  rw [← fromBlocks_diagonal]
  simp only [fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.zero_mul,
    Matrix.mul_zero, add_zero, zero_add]

theorem coeffSign_neg (x : ℝ) : coeffSign (-x) = -coeffSign x := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · simp [coeffSign, h, not_lt_of_ge h.le]
  · simp
  · simp [coeffSign, h, not_lt_of_ge h.le]

theorem coeffSign_mul (x y : ℝ) : coeffSign (x*y) = coeffSign x * coeffSign y := by
  rcases lt_trichotomy x 0 with h|rfl|h
  · have hh := coeffSign_mul_of_pos (b := y) (neg_pos.mpr h)
    rw [neg_mul, coeffSign_neg] at hh
    rw [show coeffSign x = -1 by simp [coeffSign,h,not_lt_of_ge h.le], neg_one_mul]
    omega
  · simp
  · rw [coeffSign_mul_of_pos h, show coeffSign x = 1 by simp [coeffSign,h], one_mul]

end Vienna15
