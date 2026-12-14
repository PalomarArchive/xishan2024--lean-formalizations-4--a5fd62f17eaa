module

public import Vienna15.HookRecurrence

@[expose] public section

noncomputable section
open scoped Classical
open Equiv
namespace Vienna15

def parity {I : Type} [Fintype I] [DecidableEq I] (π : Perm I) : ℂ :=
  ((Perm.sign π : ℤ) : ℂ)

theorem parity_mul {I : Type} [Fintype I] [DecidableEq I] (π σ : Perm I) :
    parity (π * σ) = parity π * parity σ := by
  simp [parity]

theorem parity_sq {I : Type} [Fintype I] [DecidableEq I] (π : Perm I) :
    parity π * parity π = 1 := by
  rw [parity, ← Int.cast_mul, ← Units.val_mul,Int.units_mul_self]
  norm_num

theorem parity_inv {I : Type} [Fintype I] [DecidableEq I] (π : Perm I) :
    parity π⁻¹ = parity π := by
  calc
    _ = parity π⁻¹ * (parity π * parity π) := by rw [parity_sq,mul_one]
    _ = _ := by rw [← mul_assoc,← parity_mul,inv_mul_cancel]; simp [parity]

namespace Shape

variable {d k : ℕ} (μ : Shape d k)

abbrev Filling := μ.Box → Fin d
abbrev Col (j : ℕ) := ↥(μ.colTail j 0)
abbrev Head (j : ℕ) := Perm (μ.Col j)

theorem mem_head {j : ℕ} {b : μ.Box} : b ∈ μ.colTail j 0 ↔ b.2.val = j := by
  simp [mem_colTail]

theorem head_col {j : ℕ} (π : μ.Head j) (b : μ.Box) :
    (Perm.ofSubtype π b).2.val = b.2.val := by
  by_cases h : b ∈ μ.colTail j 0
  · rw [Perm.ofSubtype_apply_of_mem π h, μ.mem_head.mp h]
    exact μ.mem_head.mp (π ⟨b,h⟩).property
  rw [Perm.ofSubtype_apply_of_not_mem π h]

theorem head_fix {j : ℕ} (π : μ.Head j) {b : μ.Box} (h : b.2.val ≠ j) :
    Perm.ofSubtype π b = b :=
  Perm.ofSubtype_apply_of_not_mem π (mt μ.mem_head.mp h)

theorem parity_head {j : ℕ} (π : μ.Head j) : parity (Perm.ofSubtype π) = parity π := by
  simp only [parity, Perm.sign_ofSubtype]

def rowSum (j : ℕ) (F : μ.Filling → ℂ) (w : μ.Filling) :=
  ∑ r ∈ μ.activeRows j, F (w ∘ r.val)

def headSum (j : ℕ) (F : μ.Filling → ℂ) (w : μ.Filling) :=
  ∑ π : μ.Head j, parity π * F (w ∘ Perm.ofSubtype π)

def columnSum (F : μ.Filling → ℂ) (w : μ.Filling) :=
  ∑ c : μ.ColumnPerm, parity c.val * F (w ∘ c.val)

def rowMul (r s : μ.RowPerm) : μ.RowPerm :=
  ⟨r.val * s.val,fun b => (r.property _).trans (s.property b)⟩

def rowInv (r : μ.RowPerm) : μ.RowPerm :=
  ⟨r.val⁻¹,fun b => by
    have h := r.property (r.val.symm b)
    rw [r.val.apply_symm_apply] at h
    exact h.symm⟩

theorem rowMul_mem {j : ℕ} {r s : μ.RowPerm} (hr : r ∈ μ.activeRows j)
    (hs : s ∈ μ.activeRows j) : μ.rowMul r s ∈ μ.activeRows j := by
  rw [mem_activeRows] at *
  intro b h
  exact (congrArg r.val (hs b h)).trans (hr b h)

theorem rowInv_mem {j : ℕ} {r : μ.RowPerm} (hr : r ∈ μ.activeRows j) :
    μ.rowInv r ∈ μ.activeRows j := by
  rw [mem_activeRows] at *
  intro b h
  exact r.val.symm_apply_eq.mpr (hr b h).symm

theorem activeRows_mono {i j : ℕ} (h : i ≤ j) {r : μ.RowPerm} (hr : r ∈ μ.activeRows j) :
    r ∈ μ.activeRows i := μ.mem_activeRows.mpr fun b hb => μ.mem_activeRows.mp hr b (hb.trans_le h)

theorem rowSum_left {j : ℕ} (F : μ.Filling → ℂ) (w : μ.Filling) {r : μ.RowPerm}
    (h : r ∈ μ.activeRows j) : μ.rowSum j F (w ∘ r.val) = μ.rowSum j F w := by
  refine Finset.sum_bij' (fun s _ => μ.rowMul r s) (fun s _ => μ.rowMul (μ.rowInv r) s)
    (fun _ hs => μ.rowMul_mem h hs) (fun _ hs => μ.rowMul_mem (μ.rowInv_mem h) hs) ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ _ => Subtype.ext (inv_mul_cancel_left _ _)
  · exact fun _ _ => Subtype.ext (mul_inv_cancel_left _ _)

theorem rowSum_right {j : ℕ} (F : μ.Filling → ℂ) (w : μ.Filling) {r : μ.RowPerm}
    (h : r ∈ μ.activeRows j) : μ.rowSum j (fun u => F (u ∘ r.val)) w = μ.rowSum j F w := by
  refine Finset.sum_bij' (fun s _ => μ.rowMul s r) (fun s _ => μ.rowMul s (μ.rowInv r))
    (fun _ hs => μ.rowMul_mem hs h) (fun _ hs => μ.rowMul_mem hs (μ.rowInv_mem h)) ?_ ?_
    (fun _ _ => rfl)
  · exact fun _ _ => Subtype.ext (mul_inv_cancel_right _ _)
  · exact fun _ _ => Subtype.ext (inv_mul_cancel_right _ _)

theorem rowSum_inv (j : ℕ) (F : μ.Filling → ℂ) (w : μ.Filling) :
    μ.rowSum j F w = ∑ r ∈ μ.activeRows j, F (w ∘ (r.val⁻¹ : Perm μ.Box)) := by
  refine Finset.sum_bij' (fun r _ => μ.rowInv r) (fun r _ => μ.rowInv r)
    (fun _ hr => μ.rowInv_mem hr) (fun _ hr => μ.rowInv_mem hr)
    (fun _ _ => Subtype.ext (inv_inv _)) (fun _ _ => Subtype.ext (inv_inv _)) ?_
  intro r _
  change _ = F (w ∘ ((r.val⁻¹)⁻¹ : Perm μ.Box))
  rw [inv_inv]

theorem headSum_alt {j : ℕ} (F : μ.Filling → ℂ) (w : μ.Filling) (π : μ.Head j) :
    μ.headSum j F (w ∘ Perm.ofSubtype π) = parity π * μ.headSum j F w := by
  rw [headSum,headSum,Finset.mul_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  change _ = parity π * (parity (π * σ) * F (w ∘ Perm.ofSubtype (π * σ)))
  rw [map_mul,parity_mul,← mul_assoc,← mul_assoc,parity_sq,one_mul]
  rfl

theorem head_comm {j : ℕ} (π : μ.Head j) {r : μ.RowPerm} (h : r ∈ μ.activeRows (j+1)) :
    r.val * Perm.ofSubtype π = Perm.ofSubtype π * r.val := by
  apply Equiv.ext
  intro b
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hb : b.2.val = j
  · rw [μ.mem_activeRows.mp h b (by omega),
      μ.mem_activeRows.mp h (Perm.ofSubtype π b) (by rw [μ.head_col];omega)]
  · have hc : (r.val b).2.val ≠ j := by
      intro he
      have h' := r.val.injective (μ.mem_activeRows.mp h (r.val b) (by omega))
      rw [h'] at he
      contradiction
    rw [μ.head_fix π hb,μ.head_fix π hc]

theorem headSum_row {j : ℕ} (F : μ.Filling → ℂ)
    (hr : ∀ (s : μ.RowPerm), s ∈ μ.activeRows (j+1) → ∀ w, F (w ∘ s.val) = F w)
    (w : μ.Filling) {r : μ.RowPerm} (h : r ∈ μ.activeRows (j+1)) :
    μ.headSum j F (w ∘ r.val) = μ.headSum j F w := by
  apply Finset.sum_congr rfl
  intro π _
  change parity π * F (w ∘ (r.val * Perm.ofSubtype π)) = _
  rw [μ.head_comm π h]
  exact congrArg (parity π * ·) (hr _ h (w ∘ Perm.ofSubtype π))

end Shape
end Vienna15
