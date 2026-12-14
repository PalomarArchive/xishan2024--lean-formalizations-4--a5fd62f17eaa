module

public import Vienna15.TensorAverage
public import Vienna15.PhaseAverage

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace Vienna15

variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]

def content (v : I → α) (i : α) := Fintype.card {l // v l = i}

theorem word_product_content (x : α → ℂ) (v : I → α) :
    (∏ i, x i ^ content v i) = ∏ l, x (v l) := by
  rw [← Fintype.prod_fiberwise v (fun l => x (v l))]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ _l : {l // v l = i}, x i := by simp [content]
    _ = _ := Finset.prod_congr rfl fun l _ => congrArg x l.property.symm

theorem phase_separates_content {v w : I → α} (h : content v ≠ content w) :
    ∃ x : α → ℂ, (∀ i, x i * star (x i) = 1) ∧
      (∏ l, x (v l)) ≠ ∏ l, x (w l) := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  obtain ⟨z,hz,hh⟩ := phase_for_powers hi
  let x (j : α) := if j = i then z else (1 : ℂ)
  refine ⟨x,fun j => ?_,?_⟩
  · by_cases hj : j = i
    · simpa [x,hj] using hz
    · simp [x,hj]
  · rw [← word_product_content, ← word_product_content]
    have he (y : I → α) : (∏ j, x j ^ content y j) = z ^ content y i := by
      rw [Finset.prod_eq_single i]
      · simp [x]
      · intro j _ hj
        simp [x,hj]
      · simp
    rw [he,he]
    intro heq
    rw [heq, ← mul_pow, hz, one_pow] at hh
    norm_num at hh

variable {m n : ℕ} (I : Type) [Fintype I] [DecidableEq I] (s : LocalPair m n → ℝ)

/-- Diagonal torus invariance forces distinct weight spaces to be orthogonal. -/
theorem tensorAverage_content (v w : I → LocalPair m n) (h : content v ≠ content w) :
    tensorAverage I s v w = 0 := by
  obtain ⟨x,hx,hd⟩ := phase_separates_content h
  have hu : diagonal x ∈ GlobalUnitary m n := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hx)
  have he := tensorAverage_unitary I s ⟨_,hu⟩
  change wordOperator I (diagonal x) * _ = _ * wordOperator I (diagonal x) at he
  rw [wordOperator_diagonal] at he
  have hm := congrArg (fun T => T v w) he
  simp only [diagonal_mul, mul_diagonal] at hm
  by_contra hn
  exact hd (mul_right_cancel₀ hn (hm.trans (mul_comm _ _)))

theorem tensorAverage_diagonal (x : LocalPair m n → ℂ) :
    wordOperator I (diagonal x) * tensorAverage I s =
      tensorAverage I s * wordOperator I (diagonal x) := by
  rw [wordOperator_diagonal]
  ext v w
  rw [diagonal_mul, mul_diagonal]
  by_cases h : content v = content w
  · rw [← word_product_content, ← word_product_content, h, mul_comm]
  · rw [tensorAverage_content I s _ _ h, zero_mul, mul_zero]

theorem tensorAverage_hermitian (A : PairOperator m n) (hA : A.IsHermitian) :
    wordOperator I A * tensorAverage I s = tensorAverage I s * wordOperator I A := by
  let U := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have he : A = U.val * D * U.valᴴ := hA.spectral_theorem
  have hu : U.valᴴ = U⁻¹.val := rfl
  rw [he, hu, wordOperator_mul, wordOperator_mul]
  exact ((Commute.mul_left (tensorAverage_unitary I s U) (tensorAverage_diagonal I s _)
    ).mul_left (tensorAverage_unitary I s U⁻¹)).eq

theorem tensorAverage_commute (A : PairOperator m n) :
    wordOperator I A * tensorAverage I s = tensorAverage I s * wordOperator I A := by
  obtain ⟨U,Y,hY,rfl⟩ := right_polar A
  rw [wordOperator_mul]
  exact (Commute.mul_left (tensorAverage_unitary I s U) (tensorAverage_hermitian I s Y hY)).eq

end Vienna15
