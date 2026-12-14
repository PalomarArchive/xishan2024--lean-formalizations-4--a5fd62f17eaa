module

public import Vienna15.SlotTransport

@[expose] public section

noncomputable section
open Matrix Equiv
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α : Type} [Fintype α]

theorem extend_young_scalar (N : Matrix μ.Filling μ.Filling ℂ)
    (M : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hn : ∀ A : Matrix (Fin d) α ℂ, wordOperator μ.Box A * M = N * wordOperator μ.Box A)
    (t : ℂ) (ht : ∀ w, (μ.youngMatrix (Fin d) * N) μ.canonical w =
      t * μ.youngMatrix (Fin d) μ.canonical w) :
    μ.youngMatrix α * M = t • μ.youngMatrix α := by
  apply sub_eq_zero.mp
  let B := μ.youngMatrix (Fin d) * N - t • μ.youngMatrix (Fin d)
  apply μ.polarize_matrix B
  · intro r v w
    simp only [Matrix.sub_apply,Matrix.smul_apply,mul_apply,μ.youngMatrix_row]
  · intro A
    unfold B
    rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,
      ← μ.youngMatrix_word A,Matrix.mul_assoc,hn,Matrix.mul_assoc]
  · intro w
    simp [B,ht]

theorem young_canonical_ne :
    μ.youngMatrix (Fin d) μ.canonical μ.canonical ≠ 0 := by
  have h := μ.youngEntry_row id Function.injective_id
  change μ.youngEntry μ.canonical μ.canonical = _ at h
  change (μ.youngEntry μ.canonical μ.canonical : ℂ) ≠ 0
  rw [h,Int.cast_natCast]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

theorem young_sandwich (α : Type) [Fintype α] (π : Perm μ.Box) :
    ∃ t : ℂ, μ.youngMatrix α * slots α π * μ.youngMatrix α = t • μ.youngMatrix α := by
  let Y := μ.youngMatrix (Fin d)
  let N := slots (Fin d) π * Y
  let v := μ.canonical
  let t := (Y * N) v v / Y v v
  have hnc (x y : μ.Filling) (h : content x ≠ content y) : N x y = 0 := by
    rw [show N = slots (Fin d) π * Y from rfl,slots_left]
    exact μ.youngMatrix_content _ _ (by rw [content_permute];exact h)
  have halt (w : μ.Filling) (c : μ.ColumnPerm) :
      (Y * N) v (w ∘ c.val) = parity c.val * (Y * N) v w := by
    simp only [N,Y,mul_apply (M := μ.youngMatrix (Fin d)),slots_left,μ.youngMatrix_column,
      Finset.mul_sum,parity]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [Matrix.mul_assoc]
  refine ⟨t,μ.extend_young_scalar N _ ?_ t ?_⟩
  · intro A
    unfold N Y
    rw [← Matrix.mul_assoc,← slots_word,Matrix.mul_assoc,← μ.youngMatrix_word,Matrix.mul_assoc]
  · intro w
    apply sub_eq_zero.mp
    apply μ.alternating_vanish (Equiv.refl _) (fun u => (Y * N) v u - t * Y v u) _ _ _ w
    · exact sub_eq_zero.mpr (div_mul_cancel₀ _ μ.young_canonical_ne).symm
    · intro u hu
      change content v ≠ content u at hu
      dsimp only [Y]
      rw [μ.youngMul_content N hnc _ _ hu,μ.youngMatrix_content _ _ hu,mul_zero,sub_zero]
    · intro u c
      rw [halt]
      dsimp only [Y,parity]
      rw [μ.youngMatrix_column]
      ring

theorem classSum_scalar (ν : Shape d k) :
    ∃ t : ℂ, ∀ (α : Type) [Fintype α],
      μ.youngMatrix α * ν.classSum μ.Box α = t • μ.youngMatrix α := by
  obtain ⟨t,ht⟩ := μ.canonical_row_scalar (Equiv.refl (Fin d)) (ν.classSum μ.Box (Fin d))
    ν.classSum_content (fun π => ν.classSum_slots π)
  exact ⟨t,fun α _ => μ.extend_young_scalar _ _ (fun A => (ν.classSum_word A).symm) t ht⟩

theorem young_identity_entry : μ.youngMatrix μ.Box id id = 1 := by
  have he (r : μ.RowPerm) (c : μ.ColumnPerm)
      (h : (id : μ.Box → μ.Box) = id ∘ r.val ∘ c.val) : r = μ.rowIdentity ∧ c = μ.columnIdentity := by
    have hc : c = μ.columnIdentity := by
      refine Subtype.ext (Equiv.ext fun b => μ.box_ext ?_ (c.property b))
      exact (r.property (c.val b)).symm.trans (congrArg Sigma.fst (congrFun h.symm b))
    subst c
    exact ⟨Subtype.ext (Equiv.ext fun b => congrFun h.symm b),rfl⟩
  unfold youngMatrix youngEntry
  rw [of_apply,Finset.sum_eq_single μ.rowIdentity]
  · rw [Finset.sum_eq_single μ.columnIdentity]
    · rw [ite_eq_left (show (id : μ.Box → μ.Box) =
          id ∘ μ.rowIdentity.val ∘ μ.columnIdentity.val from rfl)]
      simp [columnIdentity]
    · exact fun c _ hc => ite_eq_right (fun h => hc (he _ c h).2)
    · simp
  · exact fun r _ hr => Finset.sum_eq_zero fun c _ => ite_eq_right (fun h => hr (he r c h).1)
  · simp

theorem young_identity_weight (T : Perm μ.Box → ℂ) :
    (∑ π : Perm μ.Box, μ.youngMatrix μ.Box id π * T π) =
      ∑ r : μ.RowPerm, ∑ c : μ.ColumnPerm, parity c.val * T (r.val * c.val) := by
  have he (π : Perm μ.Box) (r : μ.RowPerm) (c : μ.ColumnPerm) :
      ⇑π = id ∘ r.val ∘ c.val ↔ π = r.val * c.val :=
    ⟨fun h => Equiv.ext fun i => congrFun h i,fun h => by rw [h];rfl⟩
  simp only [youngMatrix, of_apply, youngEntry, Int.cast_sum, Finset.sum_mul,he,
    apply_ite Int.cast, Int.cast_zero, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm]
  simp [parity]

theorem classSum_regular :
    (μ.youngMatrix μ.Box * μ.classSum μ.Box μ.Box) id id = (μ.hooks : ℂ)^2 := by
  let Y := μ.youngMatrix μ.Box
  let T := fun π : Perm μ.Box => (Y * slots μ.Box π * Y) id id
  have h (π : Perm μ.Box) :
      (Y * (slots μ.Box π * Y * slots μ.Box π.symm)) id id = Y id π * T π := by
    obtain ⟨t,ht⟩ := μ.young_sandwich μ.Box π
    change Y * slots μ.Box π * Y = t • Y at ht
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,slots_right,ht]
    dsimp only [T]
    rw [ht,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,
      show Y id id = 1 from μ.young_identity_entry,mul_one,mul_comm]
    rfl
  have h3 : (Y * Y * Y) id id = (μ.hooks : ℂ)^2 := by
    dsimp only [Y]
    rw [μ.young_square,Matrix.smul_mul,μ.young_square,Matrix.smul_apply,Matrix.smul_apply,
        μ.young_identity_entry,smul_eq_mul,smul_eq_mul,mul_one,sq]
  rw [classSum,Matrix.mul_sum,Matrix.sum_apply,← h3]
  change (∑ π : Perm μ.Box, (Y * (slots μ.Box π * Y * slots μ.Box π.symm)) id id) = _
  simp_rw [h]
  rw [μ.young_identity_weight]
  let g := fun M : Matrix (μ.Box → μ.Box) (μ.Box → μ.Box) ℂ => (Y * M * Y) id id
  change _ = g Y
  rw [show Y = _ from μ.youngMatrix_sum μ.Box]
  unfold g
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.sum_apply,
    Matrix.smul_apply]
  simp only [zsmul_eq_mul]
  rfl

theorem young_classSum (α : Type) [Fintype α] :
    μ.youngMatrix α * μ.classSum μ.Box α = (μ.hooks : ℂ)^2 • μ.youngMatrix α := by
  obtain ⟨t,ht⟩ := μ.classSum_scalar μ
  have he := μ.classSum_regular
  rw [ht,Matrix.smul_apply,smul_eq_mul,μ.young_identity_entry,mul_one] at he
  rw [ht,he]

end Vienna15.Shape
