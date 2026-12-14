module

public import Vienna15.ColumnPeel

@[expose] public section

noncomputable section
open scoped Classical
open Equiv
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

theorem columnSum_head (j : ℕ) (F : μ.Filling → ℂ) (w : μ.Filling) :
    μ.columnSum (μ.headSum j F) w = (Fintype.card (μ.Head j) : ℂ) * μ.columnSum F w := by
  simp only [columnSum,headSum,Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (τ : μ.Head j) :
      (∑ c : μ.ColumnPerm, parity c.val * (parity τ * F ((w ∘ c.val) ∘ Perm.ofSubtype τ))) =
        μ.columnSum F w := by
    let p : μ.ColumnPerm := ⟨Perm.ofSubtype τ,μ.head_col τ⟩
    apply Fintype.sum_equiv (μ.rightColumn p)
    intro c
    change _ = parity (c.val * Perm.ofSubtype τ) * _
    rw [parity_mul,μ.parity_head,mul_assoc]
    rfl
  simp_rw [h]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [← Finset.mul_sum];rfl

theorem columnSum_alt (F : μ.Filling → ℂ) (hf : μ.columnAlt F) (w : μ.Filling) :
    μ.columnSum F w = (Fintype.card μ.ColumnPerm : ℂ) * F w := by
  unfold columnAlt at hf
  simp only [columnSum,hf, ← mul_assoc,parity_sq,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

theorem columnSum_step (j : ℕ) (F : μ.Filling → ℂ) (hf : μ.columnAlt F) (hs : μ.fitsColumns F)
    (w : μ.Filling) :
    (Fintype.card (μ.Head j) : ℂ) * μ.columnSum (μ.rowSum j F) w =
      (μ.columnHooks j : ℂ) * μ.columnSum (μ.rowSum (j+1) F) w := by
  rw [← μ.columnSum_head,columnSum,columnSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [μ.peel_column j F hf hs,mul_left_comm]

theorem columnHooks_prod : ∏ j ∈ Finset.range (k+1), μ.columnHooks j = μ.hooks := by
  have h (b : μ.Box) (_ : b ∈ Finset.univ) : b.2.val ∈ Finset.range (k+1) :=
    Finset.mem_range.mpr (μ.col_lt b)
  simp only [columnHooks,colTail,Nat.zero_le,and_true]
  exact Finset.prod_fiberwise_of_maps_to (g := fun b : μ.Box => b.2.val) h μ.hook

theorem headCard_prod :
    ∏ j ∈ Finset.range (k+1), Fintype.card (μ.Head j) = Fintype.card μ.ColumnPerm := by
  let f := fun b : μ.Box => (⟨b.2.val,μ.col_lt b⟩ : Fin (k+1))
  let e : μ.ColumnPerm ≃ {π : Perm μ.Box // ∀ b, f (π b) = f b} :=
    Equiv.subtypeEquiv (Equiv.refl _) fun π => forall_congr' fun b =>
      ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  rw [Fintype.card_congr (e.trans (preservingEquiv f)), Fintype.card_pi,
    ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.card_perm,Fintype.card_perm,Fintype.card_coe,Fintype.card_subtype]
  congr 2
  ext b
  simp only [μ.mem_head,Finset.mem_filter,Finset.mem_univ,true_and,Fin.ext_iff,f]

theorem activeRows_end : μ.activeRows (k+1) = {μ.rowIdentity} := by
  ext r
  rw [μ.mem_activeRows,Finset.mem_singleton]
  constructor
  · intro h
    exact Subtype.ext (Equiv.ext fun b => h b (μ.col_lt b))
  · rintro rfl b _
    rfl

theorem activeRows_zero : μ.activeRows 0 = Finset.univ := by
  ext r; simp [μ.mem_activeRows]

theorem column_row_hook (F : μ.Filling → ℂ) (hf : μ.columnAlt F) (hs : μ.fitsColumns F)
    (w : μ.Filling) :
    μ.columnSum (μ.rowSum 0 F) w = (μ.hooks : ℂ) * F w := by
  have h (n : ℕ) :
      (∏ j ∈ Finset.range n, (Fintype.card (μ.Head j) : ℂ)) * μ.columnSum (μ.rowSum 0 F) w =
      (∏ j ∈ Finset.range n, (μ.columnHooks j : ℂ)) * μ.columnSum (μ.rowSum n F) w := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.prod_range_succ,Finset.prod_range_succ,mul_comm _ (Fintype.card (μ.Head n) : ℂ),
        mul_assoc,ih,mul_left_comm,μ.columnSum_step n F hf hs,← mul_assoc]
  have he := h (k+1)
  have hr : μ.rowSum (k+1) F = F := by
    funext v
    rw [rowSum,μ.activeRows_end,Finset.sum_singleton]
    rfl
  rw [← Nat.cast_prod,← Nat.cast_prod,μ.headCard_prod,μ.columnHooks_prod,hr,
      μ.columnSum_alt F hf,mul_left_comm (μ.hooks : ℂ)] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne') he

end Vienna15.Shape
