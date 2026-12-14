module

public import Vienna15.YoungSandwich

@[expose] public section

noncomputable section
open scoped Classical
open Equiv Matrix
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

def rowTotal := ∑ b : μ.Box, b.1.val

def lowerLabels (w : μ.Filling) (b : μ.Box) :=
  Finset.univ.filter fun a : μ.Box => a.2.val = b.2.val ∧ w a < w b

theorem lower_strict (w : μ.Filling) (a b : μ.Box)
    (hc : a.2.val = b.2.val) (hlt : w a < w b) :
    (μ.lowerLabels w a).card < (μ.lowerLabels w b).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_def.mpr ⟨?_,?_⟩
  · intro c hh
    simp only [lowerLabels, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact ⟨hh.1.trans hc,hh.2.trans hlt⟩
  · intro hs
    have ha := hs (show a ∈ μ.lowerLabels w b by simp [lowerLabels,hc,hlt])
    simp [lowerLabels] at ha

theorem rank_has_box (w : μ.Filling) (b : μ.Box) (i : Fin d)
    (hi : i.val = (μ.lowerLabels w b).card) : b.2.val < (μ.val i).val := by
  by_contra! h
  let S := μ.lowerLabels w b
  have hn : b ∉ S := by simp [S,lowerLabels]
  have he (a : μ.Box) (ha : a ∈ insert b S) : a.2.val = b.2.val := by
    rcases Finset.mem_insert.mp ha with he|hs
    · rw [he]
    exact (Finset.mem_filter.mp hs).2.1
  have hle : (insert b S).card ≤ (Finset.Iio i.val).card := by
    apply Finset.card_le_card_of_injOn (fun a : μ.Box => a.1.val)
    · intro a ha
      apply Finset.mem_Iio.mpr
      by_contra! hge
      have hi' : (μ.val a.1).val ≤ (μ.val i).val := μ.property.1 hge
      exact a.2.isLt.not_ge ((hi'.trans h).trans_eq (he a ha).symm)
    · intro a ha c hc e
      exact μ.box_ext (Fin.ext e) ((he a ha).trans (he c hc).symm)
  rw [Finset.card_insert_of_notMem hn,Nat.card_Iio,hi] at hle
  exact Nat.not_succ_le_self _ hle

theorem rank_permutation (w : μ.Filling)
    (hi : ∀ a b, w a = w b → a.2.val = b.2.val → a = b) :
    ∃ e : Perm μ.Box, ∀ b, (e b).1.val ≤ (w b).val := by
  have hle (b : μ.Box) : (μ.lowerLabels w b).card ≤ (w b).val := by
    refine (Finset.card_le_card_of_injOn (t := Finset.Iio (w b).val)
      (fun a => (w a).val) ?_ ?_).trans_eq (Nat.card_Iio _)
    · intro a ha
      exact Finset.mem_Iio.mpr (Finset.mem_filter.mp ha).2.2
    · intro a ha c hc e
      exact hi a c (Fin.ext e) ((Finset.mem_filter.mp ha).2.1.trans
        (Finset.mem_filter.mp hc).2.1.symm)
  let r := fun b : μ.Box => (⟨(μ.lowerLabels w b).card,(hle b).trans_lt (w b).isLt⟩ : Fin d)
  let f : μ.Box → μ.Box := fun b => ⟨r b,b.2.val,μ.rank_has_box w b (r b) rfl⟩
  have hf : Function.Injective f := by
    intro a b he
    have hcol : a.2.val = b.2.val := by
      have h := congrArg (fun z : μ.Box => z.2.val) he
      exact h
    have hr : (μ.lowerLabels w a).card = (μ.lowerLabels w b).card :=
      congrArg (fun z : μ.Box => z.1.val) he
    apply hi _ _ _ hcol
    exact le_antisymm (le_of_not_gt fun h => (μ.lower_strict w b a hcol.symm h).ne hr.symm)
      (le_of_not_gt fun h => (μ.lower_strict w a b hcol h).ne hr)
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf),hle⟩

theorem young_labels (v w : μ.Filling) (hne : μ.youngMatrix (Fin d) v w ≠ 0)
    (a b : μ.Box) (he : w a = w b) (hc : a.2.val = b.2.val) : a = b := by
  by_contra hn
  let c : μ.ColumnPerm := ⟨swap a b,fun x => by
    by_cases h : x = a
    · subst x;rw [swap_apply_left];exact hc.symm
    by_cases h' : x = b
    · subst x;rw [swap_apply_right];exact hc
    rw [swap_apply_of_ne_of_ne h h']⟩
  have hs : w ∘ c.val = w := by
    funext x
    change w (swap a b x) = w x
    rw [swap_apply_def]
    split_ifs with h h
    · subst x;exact he.symm
    · subst x;exact he
    · rfl
  have h := μ.youngMatrix_column v w c
  rw [hs] at h
  simp [c,Perm.sign_swap hn] at h
  exact hne (neg_eq_self.mp h.symm)

theorem rowTotal_separates (ν : Shape d k) (e : μ.Box ≃ ν.Box)
    (h : ν.rowTotal ≤ μ.rowTotal) (v : μ.Filling)
    (hne : μ.youngMatrix (Fin d) v (ν.canonical ∘ e) ≠ 0) : μ = ν := by
  obtain ⟨π,hπ⟩ := μ.rank_permutation _ (μ.young_labels _ _ hne)
  have hle (b : μ.Box) (_ : b ∈ Finset.univ) : (π b).1.val ≤ (e b).1.val := hπ b
  have he : (∑ b, (e b).1.val) ≤ ∑ b, (π b).1.val := by
    rw [Equiv.sum_comp e (fun b => b.1.val),Equiv.sum_comp π (fun b => b.1.val)]
    exact h
  have hh := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) he)
  have hc : content μ.canonical = content ν.canonical := by
    have hw : μ.canonical ∘ π = ν.canonical ∘ e :=
      funext fun b => Fin.ext (hh b (Finset.mem_univ _))
    funext i
    rw [← content_permute μ.canonical π,hw]
    exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  apply Subtype.ext
  funext i
  apply Fin.ext
  exact (content_rowWord (μ := μ) (Equiv.refl _) i).symm.trans
    ((congrFun hc i).trans (content_rowWord (μ := ν) (Equiv.refl _) i))

theorem young_classSum_zero (ν : Shape d k) (h : μ.rowTotal ≤ ν.rowTotal) (hne : μ ≠ ν)
    (α : Type) [Fintype α] : μ.youngMatrix α * ν.classSum μ.Box α = 0 := by
  obtain ⟨t,ht⟩ := μ.classSum_scalar ν
  have hz : (μ.youngMatrix (Fin d) * ν.classSum μ.Box (Fin d)) μ.canonical μ.canonical = 0 := by
    rw [mul_apply]
    apply Finset.sum_eq_zero
    intro v _
    apply mul_eq_zero_of_right
    rw [ν.classSum_entry]
    exact Finset.sum_eq_zero fun e _ => by_contra fun hn =>
      hne (ν.rowTotal_separates μ e h (v ∘ e) hn).symm
  rw [ht,Matrix.smul_apply,smul_eq_mul] at hz
  rw [ht,(mul_eq_zero.mp hz).resolve_right μ.young_canonical_ne,zero_smul]

end Vienna15.Shape
