module

public import Vienna15.TensorCommutant

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} {μ : Shape d k} {α : Type} [DecidableEq α]

def rowWord (μ : Shape d k) (f : Fin d ≃ α) : μ.Box → α := fun b => f b.1

theorem content_rowWord (f : Fin d ≃ α) (i : Fin d) :
    content (μ.rowWord f) (f i) = (μ.val i).val := by
  let e : Fin (μ.val i).val ≃ {b // μ.rowWord f b = f i} :=
    Equiv.ofBijective (fun j => ⟨⟨i,j⟩,rfl⟩) (by
      constructor
      · intro j l he
        simpa using congrArg Subtype.val he
      · rintro ⟨⟨a,j⟩,ha⟩
        have : a = i := f.injective ha
        subst a
        exact ⟨j,rfl⟩)
  exact (Fintype.card_congr e).symm.trans (Fintype.card_fin _)

/-- Earlier columns containing the given entry of the filling. -/
def preceding (w : μ.Box → α) (b : μ.Box) : Finset μ.Box :=
  Finset.univ.filter fun a => w a = w b ∧ a.2.val < b.2.val

theorem preceding_strict (w : μ.Box → α) (a b : μ.Box)
    (he : w a = w b) (hlt : a.2.val < b.2.val) :
    (preceding w a).card < (preceding w b).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_def.mpr ⟨?_,?_⟩
  · intro c hc
    simp only [preceding, Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact ⟨hc.1.trans he,hc.2.trans hlt⟩
  · intro hs
    have ha := hs (show a ∈ preceding w b by simp [preceding,he,hlt])
    simp [preceding] at ha

theorem preceding_lt_content (w : μ.Box → α) (b : μ.Box) :
    (preceding w b).card < content w (w b) := by
  rw [content, Fintype.card_subtype]
  apply Finset.card_lt_card
  refine Finset.ssubset_def.mpr ⟨?_,?_⟩
  · intro c hc
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hc).2.1⟩
  · intro hs
    have hb := hs (show b ∈ Finset.univ.filter (fun a => w a = w b) by simp)
    simp [preceding] at hb

/-- A filling with row content and no equal entries in any one column
is obtained from the row word by permuting positions within columns. -/
theorem columnPermutation_of_content (f : Fin d ≃ α) (w : μ.Box → α)
    (he : content w = content (μ.rowWord f))
    (hi : ∀ a b : μ.Box, w a = w b → a.2.val = b.2.val → a = b) :
    ∃ c : μ.ColumnPerm, w = μ.rowWord f ∘ c.val := by
  have hlen (b : μ.Box) : (preceding w b).card < (μ.val (f.symm (w b))).val := by
    rw [← content_rowWord f, f.apply_symm_apply, ← he]
    exact preceding_lt_content w b
  let p : μ.Box → μ.Box := fun b => ⟨f.symm (w b),⟨_,hlen b⟩⟩
  have hinj : Function.Injective p := by
    intro a b hab
    have h : w a = w b := f.symm.injective (congrArg Sigma.fst hab)
    have h' : (preceding w a).card = (preceding w b).card :=
      congrArg (fun z : μ.Box => z.2.val) hab
    apply hi _ _ h
    exact le_antisymm (le_of_not_gt fun hlt => (preceding_strict w b a h.symm hlt).ne h'.symm)
      (le_of_not_gt fun hlt => (preceding_strict w a b h hlt).ne h')
  let e : Equiv.Perm μ.Box :=
    Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj,rfl⟩)
  have hle (b : μ.Box) : (e b).2.val ≤ b.2.val := by
    change (preceding w b).card ≤ _
    refine (Finset.card_le_card_of_injOn (t := Finset.Iio b.2.val)
      (fun a : μ.Box => a.2.val) ?_ ?_).trans_eq (Nat.card_Iio _)
    · intro a ha
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp ha).2.2
    · intro a ha c hc h
      exact hi a c ((Finset.mem_filter.mp ha).2.1.trans
        (Finset.mem_filter.mp hc).2.1.symm) h
  have hcol := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (fun b _ => hle b)).mp
    (Equiv.sum_comp e (fun b => b.2.val))
  refine ⟨⟨e,fun b => hcol b (Finset.mem_univ _)⟩,?_⟩
  funext b
  exact (f.apply_symm_apply (w b)).symm

end Vienna15.Shape
