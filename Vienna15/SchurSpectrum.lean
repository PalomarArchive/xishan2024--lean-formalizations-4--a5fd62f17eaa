module

public import Vienna15.YoungTrace
public import Vienna15.RationalObjective

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α β : Type} [Fintype α] [Fintype β]

theorem youngTrace_diagonal [DecidableEq α] (x : α → ℝ) :
    μ.youngTrace (diagonal (fun i => (x i : ℂ))) =
      (MvPolynomial.eval₂Hom (Rat.castHom ℝ) x (μ.schur α) : ℝ) := by
  rw [youngTrace, Matrix.mul_assoc, μ.youngMatrix_word, trace_mul_comm,
    Matrix.mul_assoc, wordOperator_diagonal, Matrix.trace, Finset.sum_div, schur, map_sum,
    Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.diag_apply, diagonal_mul, Matrix.mul_apply]
  simp only [youngMatrix, of_apply, conjTranspose_apply, star_intCast, map_mul, map_prod,
    MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X', Rat.coe_castHom, youngWeight]
  push_cast
  simp only [sq]
  ring

theorem youngTrace_eigenvalues [DecidableEq α] (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    μ.youngTrace A =
      (MvPolynomial.eval₂Hom (Rat.castHom ℝ) hA.eigenvalues (μ.schur α) : ℝ) := by
  let U := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have he : A = U.val * D * U.valᴴ := hA.spectral_theorem
  exact (congrArg μ.youngTrace he).trans
    ((μ.youngTrace_conj U D).trans (μ.youngTrace_diagonal hA.eigenvalues))

def complexGridMatrix (Z : α → β → GaussianInt) : Matrix α β ℂ :=
  Matrix.of fun i j => GaussianInt.toComplex (Z i j)

omit [Fintype β] in
theorem youngAmplitude_matrix (Z : α → β → GaussianInt) (v : μ.Box → α) (u : μ.Box → β) :
    (μ.youngMatrix α * wordOperator μ.Box (complexGridMatrix Z)) v u =
      GaussianInt.toComplex (μ.youngAmplitude Z v u) := by
  simp only [youngMatrix, wordOperator, complexGridMatrix, mul_apply, of_apply, youngAmplitude,
    map_sum, map_mul, map_prod, map_intCast]

theorem youngTrace_gaussian (Z : α → β → GaussianInt) :
    μ.youngTrace (complexGridMatrix Z * (complexGridMatrix Z)ᴴ) = (μ.schurGram Z : ℂ) := by
  rw [youngTrace_gram]
  dsimp only
  have hc (z : GaussianInt) :
      GaussianInt.toComplex z * star (GaussianInt.toComplex z) = (z.norm : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, ← GaussianInt.intCast_real_norm, Complex.ofReal_intCast]
  simp only [Matrix.trace, Matrix.diag_apply, schurGram, Rat.cast_div, Rat.cast_sum,
    Rat.cast_intCast]
  apply congrArg (fun z : ℂ => z / μ.normalization)
  apply Finset.sum_congr rfl
  intro v _
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, μ.youngAmplitude_matrix, hc]

end Vienna15.Shape

namespace Vienna15

variable {m n k : ℕ}

/-- The Gaussian integer formula for a Schur value agrees with evaluation
on the eigenvalues of the positive Gram matrix, including the singular case. -/
theorem schurGram_eq_eigenvalues (A : MomentGrid m n k) (μ : MomentShape m n k) :
    (μ.schurGram (gridMatrix A) : ℝ) =
      evalLambda (gridGram_psd A).isHermitian.eigenvalues (μ.schur (LocalPair m n)) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_ratCast, ← μ.youngTrace_gaussian]
  exact μ.youngTrace_eigenvalues (gridGram A) (gridGram_psd A).isHermitian

theorem schurMoment_eval (A : MomentGrid m n k) (s : LocalPair m n → ℝ) :
    evalLambda s (schurMoment A) =
      ∑ μ : MomentShape m n k,
        ((μ.hookDimension : ℝ) *
          evalLambda (gridGram_psd A).isHermitian.eigenvalues (μ.schur (LocalPair m n)) /
          (MvPolynomial.eval (fun _ => (1 : ℚ)) (μ.schur (LocalPair m n)) : ℝ)) *
        evalLambda s (μ.schur (LocalPair m n)) := by
  rw [schurMoment, map_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [map_mul, ← schurGram_eq_eigenvalues]
  simp only [evalLambda, MvPolynomial.eval₂Hom_C, Rat.coe_castHom, gridSchurTerm, Rat.cast_div,
    Rat.cast_mul]

theorem momentPolynomial_eval (s : LocalPair m n → ℝ) (k : ℕ) :
    evalLambda s (momentPolynomial m n k) =
      (∑ A : MomentGrid m n k,
        evalLambda s (schurMoment A) / (productMoment k (gridMatrix A) : ℝ)) /
        gridSize (m*n) k := by
  rw [momentPolynomial_average, map_mul, map_sum, div_eq_inv_mul]
  simp only [evalLambda, map_mul, MvPolynomial.eval₂Hom_C, Rat.coe_castHom,
    Rat.cast_inv, Rat.cast_natCast, div_eq_inv_mul]

end Vienna15
