module

public import Vienna15.WordOperator

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α β : Type}

def youngMatrix (α : Type) : Matrix (μ.Box → α) (μ.Box → α) ℂ :=
  Matrix.of fun v w => (μ.youngEntry v w : ℂ)

theorem youngMatrix_sum (α : Type) :
    μ.youngMatrix α = ∑ r : μ.RowPerm, ∑ c : μ.ColumnPerm,
      (Equiv.Perm.sign c.val : ℤ) • placePermutation α (r.val * c.val) := by
  ext v w
  simp only [youngMatrix, youngEntry, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
    placePermutation, Int.cast_sum, apply_ite Int.cast, Int.cast_zero, zsmul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rfl

variable [Fintype α] [Fintype β]

theorem youngMatrix_word (A : Matrix α β ℂ) :
    μ.youngMatrix α * wordOperator μ.Box A = wordOperator μ.Box A * μ.youngMatrix β := by
  rw [μ.youngMatrix_sum, μ.youngMatrix_sum]
  simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    placePermutation_wordOperator]

theorem adjoint_youngMatrix_word (A : Matrix α β ℂ) :
    (μ.youngMatrix α)ᴴ * wordOperator μ.Box A = wordOperator μ.Box A * (μ.youngMatrix β)ᴴ := by
  have h := congrArg Matrix.conjTranspose (μ.youngMatrix_word Aᴴ)
  simp only [conjTranspose_mul, wordOperator_adjoint, conjTranspose_conjTranspose] at h
  exact h.symm

def youngTrace (A : Matrix α α ℂ) : ℂ :=
  ((μ.youngMatrix α)ᴴ * μ.youngMatrix α * wordOperator μ.Box A).trace / μ.normalization

theorem youngTrace_conj [DecidableEq α] (U : Matrix.unitaryGroup α ℂ) (A : Matrix α α ℂ) :
    μ.youngTrace (U.val * A * U.valᴴ) = μ.youngTrace A := by
  rw [youngTrace, youngTrace, wordOperator_mul, wordOperator_mul, wordOperator_adjoint,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (μ.youngMatrix α),
    μ.youngMatrix_word, ← Matrix.mul_assoc, μ.adjoint_youngMatrix_word]
  let T := wordOperator μ.Box U.val
  let M := (μ.youngMatrix α)ᴴ * μ.youngMatrix α * wordOperator μ.Box A
  have he : (T * M * Tᴴ).trace = M.trace := by
    rw [trace_mul_cycle, show Tᴴ * T = 1 from wordOperator_unitary _ U, Matrix.one_mul]
  apply congrArg (fun z : ℂ => z / μ.normalization)
  simpa only [M, T, Matrix.mul_assoc] using he

theorem youngTrace_gram (A : Matrix α β ℂ) :
    μ.youngTrace (A * Aᴴ) =
      let T := μ.youngMatrix α * wordOperator μ.Box A
      (T * Tᴴ).trace / μ.normalization := by
  dsimp only [youngTrace]
  rw [wordOperator_mul, wordOperator_adjoint, conjTranspose_mul]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_comm _ (μ.youngMatrix α)ᴴ]
  simp only [Matrix.mul_assoc]

end Vienna15.Shape
