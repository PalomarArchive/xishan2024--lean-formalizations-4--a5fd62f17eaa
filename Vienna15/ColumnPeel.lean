module

public import Vienna15.ColumnCollision

@[expose] public section

noncomputable section
open scoped Classical
open Equiv
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

theorem row_head_row (j : ℕ) (F : μ.Filling → ℂ) (hf : μ.columnAlt F) (w : μ.Filling) :
    μ.rowSum j (μ.headSum j (μ.rowSum j F)) w =
      (μ.columnHooks j : ℂ) * (μ.activeRows (j+1)).card * μ.rowSum j F w := by
  let P := fun (r : μ.RowPerm) (τ : μ.Head j) => ∀ b, μ.colAt r (τ b) = μ.colAt r b
  have hcount : (∑ r ∈ μ.activeRows j, ∑ τ : μ.Head j, if P r τ then (1 : ℂ) else 0) =
      (μ.columnHooks j : ℂ) * (μ.activeRows (j+1)).card := by
    have hh := congrArg (Nat.cast : ℕ → ℂ) (μ.column_hook_count j)
    simp only [Nat.cast_sum,Nat.cast_mul,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero] at hh
    exact hh
  rw [← hcount]
  change (∑ s ∈ μ.activeRows j, ∑ τ : μ.Head j,
    parity τ * μ.rowSum j F ((w ∘ s.val) ∘ Perm.ofSubtype τ)) = _
  conv_lhs => simp only [μ.rowSum_inv j F, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro τ _
  conv_rhs => rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [← Finset.mul_sum]
  have ht := μ.head_term F hf r hr τ w
  exact ht

theorem row_row (j : ℕ) (F : μ.Filling → ℂ) (w : μ.Filling) :
    μ.rowSum j (μ.rowSum (j+1) F) w =
      ((μ.activeRows (j+1)).card : ℂ) * μ.rowSum j F w := by
  unfold rowSum
  rw [Finset.sum_comm]
  have he (r : μ.RowPerm) (hr : r ∈ μ.activeRows (j+1)) :
      (∑ s ∈ μ.activeRows j, F ((w ∘ s.val) ∘ r.val)) = μ.rowSum j F w :=
    μ.rowSum_right F w (μ.activeRows_mono (Nat.le_succ _) hr)
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  rfl

def fitsColumns (F : μ.Filling → ℂ) :=
  ∀ w, F w ≠ 0 → ∀ b : μ.Box, b.2.val < (μ.val (w b)).val

theorem rowSum_fit (j i : ℕ) (hij : j ≤ i) (F : μ.Filling → ℂ) (hf : μ.fitsColumns F)
    (w : μ.Filling) (hw : μ.rowSum i F w ≠ 0) (b : μ.Box) (hb : b.2.val = j) :
    j < (μ.val (w b)).val := by
  obtain ⟨r,hr,hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  have h := hf _ hne (r.val.symm b)
  rw [Function.comp_apply,r.val.apply_symm_apply] at h
  exact lt_of_le_of_lt (μ.colAt_ge (μ.rowInv_mem (μ.activeRows_mono hij hr)) hb.ge) h

theorem head_row_alt {j : ℕ} (F : μ.Filling → ℂ) (hf : μ.columnAlt F)
    (w : μ.Filling) (τ : μ.Head j) :
    μ.rowSum (j+1) F (w ∘ Perm.ofSubtype τ) = parity τ * μ.rowSum (j+1) F w := by
  rw [rowSum,rowSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  change F (w ∘ (Perm.ofSubtype τ * r.val)) = _
  rw [← μ.head_comm τ hr,← μ.parity_head τ]
  exact hf (w ∘ r.val) ⟨Perm.ofSubtype τ,μ.head_col τ⟩

/-- Removing one column of a Young diagram from the row symmetrizer. -/
theorem peel_column (j : ℕ) (F : μ.Filling → ℂ) (hf : μ.columnAlt F) (hs : μ.fitsColumns F)
    (w : μ.Filling) :
    μ.headSum j (μ.rowSum j F) w = (μ.columnHooks j : ℂ) * μ.rowSum (j+1) F w := by
  let G := fun v => μ.headSum j (μ.rowSum j F) v - (μ.columnHooks j : ℂ) * μ.rowSum (j+1) F v
  apply sub_eq_zero.mp
  apply μ.rowSum_injective j G _ _ _ _ w
  · intro v τ
    dsimp only [G]
    rw [μ.headSum_alt,μ.head_row_alt F hf]
    ring
  · intro r hr v
    dsimp only [G]
    rw [μ.headSum_row _ (fun _ ht u => μ.rowSum_left F u (μ.activeRows_mono (Nat.le_succ _) ht))
        _ hr,μ.rowSum_left F v hr]
  · intro v hv b hb
    by_contra hn
    have h1 : μ.headSum j (μ.rowSum j F) v = 0 := by
      apply Finset.sum_eq_zero
      intro τ _
      apply mul_eq_zero_of_right
      by_contra hm
      have h := μ.rowSum_fit j j le_rfl F hs _ hm ((Perm.ofSubtype τ).symm b) (by
        rw [← μ.head_col τ,Equiv.apply_symm_apply,hb])
      rw [Function.comp_apply,Equiv.apply_symm_apply] at h
      exact hn h
    have h2 : μ.rowSum (j+1) F v = 0 :=
      by_contra fun hm => hn (μ.rowSum_fit j _ (Nat.le_succ _) F hs v hm b hb)
    exact hv (by simp [G,h1,h2])
  · intro v
    unfold rowSum
    dsimp only [G]
    rw [Finset.sum_sub_distrib,← Finset.mul_sum,← rowSum,← rowSum,
      μ.row_head_row j F hf,μ.row_row,mul_assoc,sub_self]

end Vienna15.Shape
