module

public import Vienna15.MomentPolynomial
public import Vienna15.GridRatio

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15

variable {I α β γ : Type} [Fintype I]

/-- The tensor power with factors indexed by I, in the word bases. -/
def wordOperator (I : Type) [Fintype I] (A : Matrix α β ℂ) : Matrix (I → α) (I → β) ℂ :=
  Matrix.of fun v w => ∏ i, A (v i) (w i)

theorem wordOperator_mul (I : Type) [Fintype I] [DecidableEq I] [Fintype β]
    (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    wordOperator I (A * B) = wordOperator I A * wordOperator I B := by
  ext v w
  simp only [wordOperator, Matrix.mul_apply, of_apply, Fintype.prod_sum, Finset.prod_mul_distrib]

theorem wordOperator_adjoint (I : Type) [Fintype I] (A : Matrix α β ℂ) :
    wordOperator I Aᴴ = (wordOperator I A)ᴴ := by
  ext v w
  simp only [wordOperator, conjTranspose_apply, of_apply, star_prod]

theorem wordOperator_diagonal (I : Type) [Fintype I] [DecidableEq I] [DecidableEq α] (x : α → ℂ) :
    wordOperator I (diagonal x) = diagonal (fun v : I → α => ∏ i, x (v i)) := by
  ext v w
  by_cases he : v = w
  · subst w
    simp [wordOperator]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    rw [diagonal_apply_ne _ he]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)

theorem wordOperator_one (I : Type) [Fintype I] [DecidableEq I] [DecidableEq α] :
    wordOperator I (1 : Matrix α α ℂ) = 1 := by
  rw [← diagonal_one, wordOperator_diagonal]
  simp

theorem wordOperator_unitary (I : Type) [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) :
    (wordOperator I U.val)ᴴ * wordOperator I U.val = 1 := by
  rw [← wordOperator_adjoint, ← wordOperator_mul, show U.valᴴ * U.val = 1 from U.property.1,
    wordOperator_one]

def placePermutation (α : Type) (π : Equiv.Perm I) : Matrix (I → α) (I → α) ℂ :=
  Matrix.of fun v w => if w = v ∘ π then 1 else 0

theorem placePermutation_wordOperator [DecidableEq I] [Fintype α] [Fintype β] (π : Equiv.Perm I)
    (A : Matrix α β ℂ) :
    placePermutation α π * wordOperator I A = wordOperator I A * placePermutation β π := by
  ext v w
  have he (u : I → β) : w = u ∘ π ↔ u = w ∘ π.symm := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  simp only [mul_apply, placePermutation, of_apply, he, ite_mul, mul_ite, one_mul, zero_mul,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold wordOperator
  rw [of_apply,of_apply]
  simpa using Equiv.prod_comp π (fun i => A (v i) (w (π.symm i)))

end Vienna15
