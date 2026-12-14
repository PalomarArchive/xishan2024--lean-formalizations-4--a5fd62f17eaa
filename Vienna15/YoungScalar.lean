module

public import Vienna15.RowPolarization
public import Vienna15.SchurSpectrum

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α : Type} [Fintype α] [DecidableEq α]

theorem young_scalar (f : Fin d ≃ α) (M : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hm : ∀ v w, content v ≠ content w → M v w = 0)
    (hp : ∀ π, placePermutation α π * M = M * placePermutation α π)
    (hx : ∀ A : Matrix α α ℂ, wordOperator μ.Box A * M = M * wordOperator μ.Box A) :
    ∃ t : ℂ, μ.youngMatrix α * M = t • μ.youngMatrix α := by
  obtain ⟨t,ht⟩ := μ.canonical_row_scalar f M hm hp
  let Y := μ.youngMatrix α
  let B := Y * M - t • Y
  let v := μ.rowWord f
  have hz (w : μ.Box → α) : B v w = 0 := by
    rw [show B = Y * M - t • Y from rfl, Matrix.sub_apply, Matrix.smul_apply]
    exact sub_eq_zero.mpr (ht w)
  have hB (A : Matrix α α ℂ) : wordOperator μ.Box A * B = B * wordOperator μ.Box A := by
    dsimp only [B,Y]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_assoc, ← μ.youngMatrix_word A, Matrix.mul_assoc, Matrix.mul_assoc, hx A]
  refine ⟨t,sub_eq_zero.mp ?_⟩
  change B = 0
  ext u w
  apply row_polarization v (fun z => B z w) _ _ u
  · intro π hπ y
    let r : μ.RowPerm := ⟨π,fun b => f.injective (congrFun hπ.symm b)⟩
    dsimp only [B,Y]
    simp only [Matrix.sub_apply, mul_apply, Matrix.smul_apply, show π = r.val from rfl, μ.youngMatrix_row]
  · intro A
    change (wordOperator μ.Box A * B) v w = 0
    rw [hB, Matrix.mul_apply]
    simp only [hz, zero_mul, Finset.sum_const_zero]

variable {m n : ℕ}

theorem young_tensorAverage_scalar (s : LocalPair m n → ℝ) (hd : Fintype.card (LocalPair m n) = d) :
    ∃ t : ℂ, μ.youngMatrix (LocalPair m n) * tensorAverage μ.Box s =
      t • μ.youngMatrix (LocalPair m n) :=
  μ.young_scalar (Fintype.equivFinOfCardEq hd).symm (tensorAverage μ.Box s)
    (tensorAverage_content _ s) (tensorAverage_placePermutation _ s)
    (tensorAverage_commute _ s)

end Vienna15.Shape
