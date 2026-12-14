module

public import Vienna15.SchurHaar

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α : Type} [Fintype α]

theorem youngMatrix_sum_row (v : μ.Box → α) (F : (μ.Box → α) → ℂ) :
    (∑ w, star (μ.youngMatrix α v w) * F w) =
      ∑ r : μ.RowPerm, ∑ c : μ.ColumnPerm,
        ((Equiv.Perm.sign c.val : ℤ) : ℂ) * F (v ∘ r.val ∘ c.val) := by
  simp only [youngMatrix, of_apply, star_intCast]
  simp only [youngEntry, Int.cast_sum, Finset.sum_mul,
    apply_ite Int.cast, Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp

theorem young_trace_pair (T : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (ht : ∀ π, placePermutation α π * T = T * placePermutation α π) :
    ((μ.youngMatrix α)ᴴ * μ.youngMatrix α * T).trace =
      (Fintype.card μ.RowPerm : ℂ) * Fintype.card μ.ColumnPerm * (μ.youngMatrix α * T).trace := by
  let Y := μ.youngMatrix α
  have h (v : μ.Box → α) (r : μ.RowPerm) (c : μ.ColumnPerm) :
      ((Equiv.Perm.sign c.val : ℤ) : ℂ) * (Y * T) v (v ∘ r.val ∘ c.val) =
        (Y * T) (v ∘ r.val) (v ∘ r.val) := by
    have hr (u : μ.Box → α) : (Y * T) (v ∘ r.val) u = (Y * T) v u := by
      simp only [Y, mul_apply, μ.youngMatrix_row]
    have hc : ((Equiv.Perm.sign c.val : ℤ) : ℂ) * ((Equiv.Perm.sign c.val : ℤ) : ℂ) = 1 := by
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      norm_num
    rw [hr, show v ∘ r.val ∘ c.val = (v ∘ r.val) ∘ c.val from rfl, μ.youngMul_column T ht,
      ← mul_assoc, hc, one_mul]
  have he (r : μ.RowPerm) :
      (∑ v, (Y * T) (v ∘ r.val) (v ∘ r.val)) = (Y * T).trace :=
    Equiv.sum_comp (Equiv.arrowCongr r.val.symm (Equiv.refl α))
      (fun v => (Y * T) v v)
  rw [Matrix.mul_assoc, Matrix.trace]
  simp only [diag_apply, mul_apply (M := (μ.youngMatrix α)ᴴ), conjTranspose_apply]
  rw [Finset.sum_comm]
  have ha (v : μ.Box → α) := μ.youngMatrix_sum_row v (fun w => (Y * T) v w)
  change (∑ v, ∑ w, star (μ.youngMatrix α v w) * (Y * T) v w) = _
  simp_rw [ha,h]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, he]
  change _ = _ * (Y * T).trace
  ring

theorem youngTrace_normalized (A : Matrix α α ℂ) :
    μ.youngTrace A = (μ.youngMatrix α * wordOperator μ.Box A).trace / μ.hooks := by
  rw [youngTrace, μ.young_trace_pair _ (fun π => placePermutation_wordOperator π A),
    normalization, Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast, Rat.cast_natCast]
  have hr : (Fintype.card μ.RowPerm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hc : (Fintype.card μ.ColumnPerm : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hh : (μ.hooks : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr μ.hooks_pos.ne'
  field_simp

end Vienna15.Shape
