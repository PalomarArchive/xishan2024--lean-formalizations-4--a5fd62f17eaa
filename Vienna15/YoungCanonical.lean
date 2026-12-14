module

public import Vienna15.YoungActions

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {α : Type} [Fintype α] [DecidableEq α]

theorem alternating_vanish (f : Fin d ≃ α) (F : (μ.Box → α) → ℂ)
    (hz : F (μ.rowWord f) = 0)
    (hw : ∀ w, content (μ.rowWord f) ≠ content w → F w = 0)
    (hc : ∀ w (c : μ.ColumnPerm),
      F (w ∘ c.val) = ((Equiv.Perm.sign c.val : ℤ) : ℂ) * F w)
    (w : μ.Box → α) : F w = 0 := by
  by_cases he : content (μ.rowWord f) = content w
  · by_cases hi : ∀ a b : μ.Box, w a = w b → a.2.val = b.2.val → a = b
    · obtain ⟨c,heq⟩ := columnPermutation_of_content f w he.symm hi
      rw [heq, hc, hz, mul_zero]
    push Not at hi
    obtain ⟨a,b,hwab,hcol,hab⟩ := hi
    have hp : ∀ x : μ.Box, (Equiv.swap a b x).2.val = x.2.val := by
      intro x
      by_cases ha : x = a
      · subst x; rw [Equiv.swap_apply_left]; exact hcol.symm
      by_cases hb : x = b
      · subst x; rw [Equiv.swap_apply_right]; exact hcol
      rw [Equiv.swap_apply_of_ne_of_ne ha hb]
    have hh := hc w ⟨Equiv.swap a b,hp⟩
    have hsw : w ∘ Equiv.swap a b = w := by
      funext x
      simp only [Function.comp_apply, Equiv.swap_apply_def]
      split_ifs with h h
      · subst x; exact hwab.symm
      · subst x; exact hwab
      · rfl
    change F (w ∘ Equiv.swap a b) = ((Equiv.Perm.sign (Equiv.swap a b) : ℤ) : ℂ) * F w at hh
    rw [hsw, Equiv.Perm.sign_swap hab] at hh
    norm_num at hh
    exact neg_eq_self.mp hh.symm
  · exact hw w he

theorem youngMul_content (M : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hm : ∀ v w, content v ≠ content w → M v w = 0)
    (v w : μ.Box → α) (h : content v ≠ content w) :
    (μ.youngMatrix α * M) v w = 0 := by
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro u _
  by_cases he : content v = content u
  · rw [hm u w (he ▸ h), mul_zero]
  · rw [μ.youngMatrix_content _ _ he, zero_mul]

theorem youngMul_column (M : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hm : ∀ π, placePermutation α π * M = M * placePermutation α π)
    (v w : μ.Box → α) (c : μ.ColumnPerm) :
    (μ.youngMatrix α * M) v (w ∘ c.val) =
      ((Equiv.Perm.sign c.val : ℤ) : ℂ) * (μ.youngMatrix α * M) v w := by
  rw [mul_apply, mul_apply, Finset.mul_sum]
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr c.val.symm (Equiv.refl α))
  intro u
  change _ = μ.youngMatrix α v (u ∘ c.val) * M (u ∘ c.val) (w ∘ c.val)
  rw [μ.youngMatrix_column, matrix_invariant_of_place M _ (hm c.val), mul_assoc]

theorem canonical_row_scalar (f : Fin d ≃ α) (M : Matrix (μ.Box → α) (μ.Box → α) ℂ)
    (hm : ∀ v w, content v ≠ content w → M v w = 0)
    (hp : ∀ π, placePermutation α π * M = M * placePermutation α π) :
    ∃ t : ℂ, ∀ w, (μ.youngMatrix α * M) (μ.rowWord f) w = t * μ.youngMatrix α (μ.rowWord f) w := by
  let v := μ.rowWord f
  let Y := μ.youngMatrix α
  let t := (Y * M) v v / Y v v
  have hne : Y v v ≠ 0 := by
    have h := μ.youngEntry_row f f.injective
    change μ.youngEntry v v = _ at h
    change (μ.youngEntry v v : ℂ) ≠ 0
    rw [h,Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  refine ⟨t,fun w => sub_eq_zero.mp (μ.alternating_vanish f
    (fun u => (Y * M) v u - t * Y v u) ?_ ?_ ?_ w)⟩
  · exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm
  · intro u hu
    dsimp only [Y,v]
    rw [μ.youngMul_content M hm _ _ hu, μ.youngMatrix_content _ _ hu, mul_zero, sub_zero]
  · intro u c
    dsimp only [Y,v]
    rw [μ.youngMul_column M hp, μ.youngMatrix_column]
    ring

end Vienna15.Shape
