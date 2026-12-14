module

public import Vienna15.HookAction

@[expose] public section

noncomputable section
open scoped Classical
open Equiv Matrix
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

def invColumn : Perm μ.ColumnPerm where
  toFun c := ⟨c.val⁻¹,fun b => by
    have h := c.property (c.val.symm b)
    rw [c.val.apply_symm_apply] at h
    exact h.symm⟩
  invFun c := ⟨c.val⁻¹,fun b => by
    have h := c.property (c.val.symm b)
    rw [c.val.apply_symm_apply] at h
    exact h.symm⟩
  left_inv c := Subtype.ext (inv_inv _)
  right_inv c := Subtype.ext (inv_inv _)

theorem row_times_young (F : μ.Filling → ℂ) (w : μ.Filling) :
    (∑ v, F v * μ.youngMatrix (Fin d) v w) = μ.columnSum (μ.rowSum 0 F) w := by
  rw [columnSum]
  conv_rhs =>
    rw [← Equiv.sum_comp μ.invColumn]
    simp only [μ.rowSum_inv 0,μ.activeRows_zero,Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [youngMatrix,of_apply,youngEntry,Int.cast_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  let u := (w ∘ (c.val⁻¹ : Perm μ.Box)) ∘ (r.val⁻¹ : Perm μ.Box)
  have h (v : μ.Filling) : w = v ∘ r.val ∘ c.val ↔ u = v := by
    constructor
    · rintro rfl
      ext x
      simp [u]
    · rintro rfl
      ext x
      simp [u]
  simp only [h,apply_ite Int.cast,Int.cast_zero,mul_ite,mul_zero,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  change F u * parity c.val = parity (c.val⁻¹) * F u
  rw [parity_inv,mul_comm]

def canonical := μ.rowWord (Equiv.refl (Fin d))

theorem fits_young : μ.fitsColumns (μ.youngMatrix (Fin d) μ.canonical) := by
  intro w hw b
  by_contra! hn
  have h (r : μ.RowPerm) (c : μ.ColumnPerm) : w ≠ μ.canonical ∘ r.val ∘ c.val := by
    intro he
    have hr : w b = (c.val b).1 := (congrFun he b).trans (r.property _)
    rw [hr] at hn
    exact (c.val b).2.isLt.not_ge (hn.trans_eq (c.property b).symm)
  simp [youngMatrix,youngEntry,h] at hw

theorem young_square_row (w : μ.Filling) :
    (μ.youngMatrix (Fin d) * μ.youngMatrix (Fin d)) μ.canonical w =
      (μ.hooks : ℂ) * μ.youngMatrix (Fin d) μ.canonical w := by
  rw [mul_apply,μ.row_times_young,μ.column_row_hook _ _ μ.fits_young]
  exact fun v c => μ.youngMatrix_column _ _ c

variable {α : Type} [Fintype α]

theorem polarize_matrix (B : Matrix (μ.Filling) (μ.Filling) ℂ)
    (D : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hrow : ∀ (r : μ.RowPerm) v w, D (v ∘ r.val) w = D v w)
    (hn : ∀ A : Matrix (Fin d) α ℂ, wordOperator μ.Box A * D = B * wordOperator μ.Box A)
    (hz : ∀ w, B μ.canonical w = 0) : D = 0 := by
  ext v w
  apply row_polarization μ.canonical (fun u => D u w) _ _ v
  · exact fun π hπ u => hrow ⟨π,fun b => (congrFun hπ b).symm⟩ u w
  · intro A
    change (wordOperator μ.Box A * D) μ.canonical w = 0
    rw [hn,mul_apply]
    simp [hz]

/-- The scalar in the square of the Young symmetrizer is the hook product. -/
theorem young_square (α : Type) [Fintype α] :
    μ.youngMatrix α * μ.youngMatrix α = (μ.hooks : ℂ) • μ.youngMatrix α := by
  apply sub_eq_zero.mp
  let B := μ.youngMatrix (Fin d) * μ.youngMatrix (Fin d) -
    (μ.hooks : ℂ) • μ.youngMatrix (Fin d)
  apply μ.polarize_matrix B
  · intro r v w
    simp only [Matrix.sub_apply,Matrix.smul_apply,mul_apply,μ.youngMatrix_row]
  · intro A
    unfold B
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
      ← μ.youngMatrix_word A,Matrix.mul_assoc,← μ.youngMatrix_word A,Matrix.mul_assoc]
  · intro w
    simp [B,μ.young_square_row]

end Vienna15.Shape
