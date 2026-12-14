module

public import Vienna15.HeadFilling

@[expose] public section

noncomputable section
open scoped Classical
open Equiv
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

def columnAlt (F : μ.Filling → ℂ) :=
  ∀ w (c : μ.ColumnPerm), F (w ∘ c.val) = parity c.val * F w

theorem row_collision {j : ℕ} (F : μ.Filling → ℂ) (hf : μ.columnAlt F)
    (π : Perm μ.Box) (hp : ∀ b : μ.Box, b.2.val < j → π b = b)
    (a b : μ.Box) (hrow : (π a).1 = (π b).1) (hcol : a.2.val = b.2.val) (hab : a ≠ b)
    (w : μ.Filling) : μ.rowSum j (fun v => F (v ∘ π)) w = 0 := by
  have hge : j ≤ a.2.val := by
    by_contra! h
    rw [hp a h,hp b (by omega)] at hrow
    exact hab (μ.box_ext hrow hcol)
  have he (x : μ.Box) (hx : x.2.val < j) : x ≠ π a ∧ x ≠ π b := by
    have hm : ∀ y, x = π y → x = y := fun y h => π.injective ((hp x hx).trans h)
    exact ⟨fun h => by rw [hm a h] at hx;omega,
      fun h => by rw [hm b h] at hx;omega⟩
  let r : μ.RowPerm := ⟨swap (π a) (π b),fun x => by
    rw [swap_apply_def]
    split_ifs with h h
    · subst x;exact hrow.symm
    · subst x;exact hrow
    · rfl⟩
  have hr : r ∈ μ.activeRows j := μ.mem_activeRows.mpr fun x hx =>
    swap_apply_of_ne_of_ne (he x hx).1 (he x hx).2
  let c : μ.ColumnPerm := ⟨swap a b,fun x => by
    by_cases h : x = a
    · subst x;rw [swap_apply_left];exact hcol.symm
    by_cases h' : x = b
    · subst x;rw [swap_apply_right];exact hcol
    rw [swap_apply_of_ne_of_ne h h']⟩
  have hh : r.val * π = π * c.val := by
    apply Equiv.ext
    intro x
    change swap (π a) (π b) (π x) = π (swap a b x)
    simp only [swap_apply_def,π.injective.eq_iff,apply_ite π]
  have hneg (v : μ.Filling) : F ((v ∘ r.val) ∘ π) = - F (v ∘ π) := by
    change F (v ∘ (r.val * π)) = _
    rw [hh,show v ∘ (π * c.val) = (v ∘ π) ∘ c.val from rfl,hf]
    simp [parity,c,Perm.sign_swap hab]
  have h := μ.rowSum_right (fun v => F (v ∘ π)) w hr
  simp only [rowSum,hneg,Finset.sum_neg_distrib] at h
  exact neg_eq_self.mp h

theorem head_matching {j : ℕ} (r : μ.RowPerm) (τ : μ.Head j)
    (hi : ∀ a b : μ.Box, (Perm.ofSubtype τ (r.val.symm a)).1 =
      (Perm.ofSubtype τ (r.val.symm b)).1 → a.2.val = b.2.val → a = b) :
    ∀ b : μ.Col j, μ.colAt r (τ b) = μ.colAt r b := by
  let π := Perm.ofSubtype τ * r.val⁻¹
  let f := Equiv.refl (Fin d)
  let v := μ.rowWord f
  obtain ⟨c,he⟩ := columnPermutation_of_content f (v ∘ π) (content_permute v π) hi
  have hrow (x : μ.Box) : (Perm.ofSubtype τ x).1 = (c.val (r.val x)).1 := by
    have h : (Perm.ofSubtype τ (r.val.symm (r.val x))).1 = (c.val (r.val x)).1 :=
      congrFun he (r.val x)
    rwa [r.val.symm_apply_apply] at h
  have hfix (x : μ.Box) (hx : x.2.val ≠ j) : c.val (r.val x) = r.val x := by
    have h := hrow x
    rw [μ.head_fix τ hx] at h
    exact μ.box_ext (h.symm.trans (r.property x).symm) (c.property _)
  intro b
  let y := r.val.symm (c.val (r.val b.val))
  have hy : r.val y = c.val (r.val b.val) := r.val.apply_symm_apply _
  have hyc : y.2.val = j := by
    by_contra hn
    have h := c.val.injective ((hfix y hn).trans hy)
    have hb := r.val.injective h
    exact hn (hb ▸ μ.mem_head.mp b.property)
  have heq : (τ b).val = y := by
    refine μ.box_ext ?_ ((μ.mem_head.mp (τ b).property).trans hyc.symm)
    have h := hrow b.val
    rw [Perm.ofSubtype_apply_of_mem τ b.property,← hy,r.property] at h
    exact h
  rw [colAt,heq,hy]
  exact c.property _

theorem head_term {j : ℕ} (F : μ.Filling → ℂ) (hf : μ.columnAlt F)
    (r : μ.RowPerm) (hr : r ∈ μ.activeRows j) (τ : μ.Head j) (w : μ.Filling) :
    parity τ * μ.rowSum j (fun v => F (v ∘ (Perm.ofSubtype τ * r.val⁻¹))) w =
      (if ∀ b, μ.colAt r (τ b) = μ.colAt r b then 1 else 0 : ℂ) * μ.rowSum j F w := by
  let π := Perm.ofSubtype τ * r.val⁻¹
  split_ifs with h
  · have hc (a : μ.Box) : (r.val (Perm.ofSubtype τ (r.val.symm a))).2.val = a.2.val := by
      by_cases ha : r.val.symm a ∈ μ.colTail j 0
      · rw [Perm.ofSubtype_apply_of_mem τ ha]
        exact (h ⟨_,ha⟩).trans (congrArg (fun z : μ.Box => z.2.val) (r.val.apply_symm_apply a))
      rw [Perm.ofSubtype_apply_of_not_mem _ ha,r.val.apply_symm_apply]
    let c : μ.ColumnPerm := ⟨r.val * π,hc⟩
    have hp : parity c.val = parity τ := by
      change parity (r.val * (Perm.ofSubtype τ * r.val⁻¹)) = _
      rw [parity_mul,parity_mul,μ.parity_head,parity_inv,mul_left_comm,parity_sq,mul_one]
    have he (v : μ.Filling) : F (v ∘ π) = parity τ * F (v ∘ (r.val⁻¹ : Perm μ.Box)) := by
      have hπ : v ∘ π = (v ∘ (r.val⁻¹ : Perm μ.Box)) ∘ c.val := by
        change v ∘ π = v ∘ (r.val⁻¹ * (r.val * π))
        rw [inv_mul_cancel_left]
      rw [hπ,hf,hp]
    change parity τ * μ.rowSum j (fun v => F (v ∘ π)) w = _
    have hs : μ.rowSum j (fun v => F (v ∘ π)) w =
        parity τ * μ.rowSum j (fun v => F (v ∘ (μ.rowInv r).val)) w := by
      rw [rowSum,rowSum,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => he _
    rw [hs,μ.rowSum_right F w (μ.rowInv_mem hr),← mul_assoc,parity_sq]
  · have hi := mt (μ.head_matching r τ) h
    push Not at hi
    obtain ⟨a,b,hrow,hcol,hab⟩ := hi
    have hp (x : μ.Box) (hx : x.2.val < j) : π x = x := by
      change Perm.ofSubtype τ (r.val.symm x) = x
      rw [show r.val.symm x = x from r.val.symm_apply_eq.mpr (μ.mem_activeRows.mp hr x hx).symm,
        μ.head_fix τ hx.ne]
    rw [μ.row_collision F hf π hp a b hrow hcol hab w,mul_zero,zero_mul]

end Vienna15.Shape
