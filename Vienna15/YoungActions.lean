module

public import Vienna15.ColumnContent

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15

variable {I α : Type} [Fintype I] [DecidableEq I] [DecidableEq α]

omit [DecidableEq I] in
theorem content_permute (v : I → α) (π : Equiv.Perm I) : content (v ∘ π) = content v := by
  funext i
  exact Fintype.card_congr (π.subtypeEquiv (fun _ => Iff.rfl))

omit [Fintype I] [DecidableEq I] [DecidableEq α] in
theorem permute_word_inj (π : Equiv.Perm I) (v w : I → α) :
    v ∘ π = w ∘ π ↔ v = w := by
  constructor
  · intro h
    funext i
    simpa using congrFun h (π.symm i)
  · exact fun h => h ▸ rfl

theorem matrix_invariant_of_place [Fintype α] (M : Matrix (I → α) (I → α) ℂ)
    (π : Equiv.Perm I) (h : placePermutation α π * M = M * placePermutation α π)
    (v w : I → α) : M (v ∘ π) (w ∘ π) = M v w := by
  have he (u : I → α) : w ∘ π = u ∘ π ↔ u = w := by
    rw [permute_word_inj, eq_comm]
  have ha := congrArg (fun T => T v (w ∘ π)) h
  simpa only [mul_apply, placePermutation, of_apply, he, ite_mul, mul_ite, one_mul,
    zero_mul, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using ha

namespace Shape

variable {d k : ℕ} (μ : Shape d k)

def leftRow (s : μ.RowPerm) : Equiv.Perm μ.RowPerm where
  toFun r := ⟨s.val * r.val,fun b => (s.property _).trans (r.property b)⟩
  invFun r := ⟨s.val⁻¹ * r.val,fun b => by
    have h := s.property (s.val.symm (r.val b))
    rw [s.val.apply_symm_apply,r.property] at h
    exact h.symm⟩
  left_inv r := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv r := Subtype.ext (mul_inv_cancel_left _ _)

def rightColumn (s : μ.ColumnPerm) : Equiv.Perm μ.ColumnPerm where
  toFun c := ⟨c.val * s.val,fun b => (c.property _).trans (s.property b)⟩
  invFun c := ⟨c.val * s.val⁻¹,fun b => by
    have h := s.property (s.val.symm b)
    rw [s.val.apply_symm_apply] at h
    exact (c.property _).trans h.symm⟩
  left_inv c := Subtype.ext (mul_inv_cancel_right _ _)
  right_inv c := Subtype.ext (inv_mul_cancel_right _ _)

omit [DecidableEq α] in
theorem youngMatrix_row (v w : μ.Box → α) (r : μ.RowPerm) :
    μ.youngMatrix α (v ∘ r.val) w = μ.youngMatrix α v w := by
  unfold youngMatrix youngEntry
  rw [of_apply, of_apply, ← Equiv.sum_comp (μ.leftRow r)
    (fun t : μ.RowPerm => ∑ c : μ.ColumnPerm,
      if w = v ∘ t.val ∘ c.val then (Equiv.Perm.sign c.val : ℤ) else 0)]
  rfl

omit [DecidableEq α] in
theorem youngMatrix_column (v w : μ.Box → α) (s : μ.ColumnPerm) :
    μ.youngMatrix α v (w ∘ s.val) =
      ((Equiv.Perm.sign s.val : ℤ) : ℂ) * μ.youngMatrix α v w := by
  suffices h : μ.youngEntry v (w ∘ s.val) = (Equiv.Perm.sign s.val : ℤ) * μ.youngEntry v w by
    simp only [youngMatrix, of_apply, h, Int.cast_mul]
  simp only [youngEntry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  symm
  apply Fintype.sum_equiv (μ.rightColumn s)
  intro c
  change _ = if w ∘ s.val = v ∘ r.val ∘ (c.val * s.val)
    then (Equiv.Perm.sign (c.val * s.val) : ℤ) else 0
  have he : w ∘ s.val = v ∘ r.val ∘ (c.val * s.val) ↔ w = v ∘ r.val ∘ c.val :=
    permute_word_inj s.val w (v ∘ r.val ∘ c.val)
  simp only [he, map_mul, Units.val_mul, mul_ite, zero_mul, mul_comm]

theorem youngMatrix_content (v w : μ.Box → α) (h : content v ≠ content w) :
    μ.youngMatrix α v w = 0 := by
  have hn (r : μ.RowPerm) (c : μ.ColumnPerm) : w ≠ v ∘ r.val ∘ c.val := by
    intro he
    exact h (he ▸ (content_permute v (r.val * c.val)).symm)
  simp [youngMatrix,youngEntry,hn]

end Shape
end Vienna15
