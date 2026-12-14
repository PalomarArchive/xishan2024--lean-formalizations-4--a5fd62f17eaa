module

public import Vienna15.ColumnActions

@[expose] public section

noncomputable section
open scoped Classical
open Equiv
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

def headCorrect (j : ℕ) (w : μ.Filling) := ∀ b : μ.Box, b.2.val = j → w b = b.1

def tailCost (j : ℕ) (w : μ.Filling) : ℕ :=
  ∑ b : μ.Box, if j ≤ b.2.val ∧ w b ≠ b.1 then 1 else 0

theorem cost_le_iff (j : ℕ) (w : μ.Filling) :
    μ.tailCost j w ≤ μ.tailCost (j+1) w ↔ μ.headCorrect j w := by
  let g := fun (i : ℕ) (b : μ.Box) => if i ≤ b.2.val ∧ w b ≠ b.1 then 1 else 0
  have h (b : μ.Box) (_ : b ∈ Finset.univ) : g (j+1) b ≤ g j b := by
    dsimp [g];split_ifs <;> omega
  rw [show μ.tailCost j w = ∑ b, g j b from rfl,
    show μ.tailCost (j+1) w = ∑ b, g (j+1) b from rfl,
    show (∑ b, g j b ≤ ∑ b, g (j+1) b) ↔ (∑ b, g (j+1) b = ∑ b, g j b) from
      ⟨le_antisymm (Finset.sum_le_sum h), fun e => e.ge⟩,Finset.sum_eq_sum_iff_of_le h]
  constructor
  · intro he b hb
    have hh := he b (Finset.mem_univ _)
    simpa [g,hb] using hh
  · intro he b _
    by_cases hb : b.2.val = j
    · simp [g,he b hb]
    · have hh : j+1 ≤ b.2.val ↔ j ≤ b.2.val := by omega
      simp only [g,hh]

theorem cost_correct {j : ℕ} {w : μ.Filling} (h : μ.headCorrect j w) :
    μ.tailCost j w = μ.tailCost (j+1) w := by
  apply le_antisymm ((μ.cost_le_iff _ _).mpr h)
  apply Finset.sum_le_sum
  intro b _
  split_ifs <;> omega

theorem cost_row {j : ℕ} {r : μ.RowPerm} (hr : r ∈ μ.activeRows j) (w : μ.Filling) :
    μ.tailCost j (w ∘ r.val) = μ.tailCost j w := by
  apply Fintype.sum_equiv r.val
  intro b
  have he : j ≤ b.2.val ↔ j ≤ (r.val b).2.val := by
    constructor
    · exact μ.colAt_ge hr
    · intro h
      by_contra! hn
      rw [μ.mem_activeRows.mp hr b hn] at h
      exact hn.not_ge h
  simp only [Function.comp_apply,he]
  exact if_congr (and_congr Iff.rfl (not_congr (by rw [r.property]))) rfl rfl

theorem cost_head {j : ℕ} (π : μ.Head j) (w : μ.Filling) :
    μ.tailCost (j+1) (w ∘ Perm.ofSubtype π) = μ.tailCost (j+1) w := by
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : b.2.val = j
  · simp [h]
  simp [μ.head_fix π h]

theorem canonical_head {j : ℕ} (F : μ.Filling → ℂ)
    (ha : ∀ w (π : μ.Head j), F (w ∘ Perm.ofSubtype π) = parity π * F w)
    (w : μ.Filling) (hw : F w ≠ 0)
    (hs : ∀ b : μ.Box, b.2.val = j → j < (μ.val (w b)).val) :
    ∃ π : μ.Head j, μ.headCorrect j (w ∘ Perm.ofSubtype π) ∧ F (w ∘ Perm.ofSubtype π) ≠ 0 := by
  have hi : Function.Injective (fun b : μ.Col j => w b.val) := by
    intro a b he
    by_contra hn
    have hsw : w ∘ Perm.ofSubtype (swap a b) = w := by
      funext x
      by_cases hx : x ∈ μ.colTail j 0
      · rw [Function.comp_apply,Perm.ofSubtype_apply_of_mem _ hx,swap_apply_def]
        split_ifs with h h
        · rw [← show a.val = x by rw [← h]]; exact he.symm
        · rw [← show b.val = x by rw [← h]]; exact he
        · rfl
      exact congrArg w (Perm.ofSubtype_apply_of_not_mem _ hx)
    have h := ha w (swap a b)
    rw [hsw,parity,Perm.sign_swap hn] at h
    norm_num at h
    exact hw (neg_eq_self.mp h.symm)
  let f : μ.Col j → μ.Col j := fun b =>
    ⟨⟨w b.val,j,hs _ (μ.mem_head.mp b.property)⟩,μ.mem_head.mpr rfl⟩
  have hf : Function.Injective f := by
    intro a b h
    exact hi (congrArg (fun z : μ.Col j => z.val.1) h)
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  refine ⟨e.symm,?_,?_⟩
  · intro b hb
    let y : μ.Col j := ⟨b,μ.mem_head.mpr hb⟩
    rw [Function.comp_apply,Perm.ofSubtype_apply_of_mem e.symm y.property]
    exact congrArg (fun z : μ.Col j => z.val.1) (e.apply_symm_apply y)
  · rw [ha]
    exact mul_ne_zero (left_ne_zero_of_mul_eq_one (parity_sq _)) hw

theorem row_fixing {j : ℕ} (w : μ.Filling) {r : μ.RowPerm} (hr : r ∈ μ.activeRows j)
    (hw : μ.headCorrect j w) (hu : μ.headCorrect j (w ∘ r.val)) :
    ∃ s ∈ μ.activeRows (j+1), w ∘ s.val = w ∘ r.val := by
  let S := (μ.activeRows j).filter fun t => w ∘ t.val = w ∘ r.val
  let fixed := fun t : μ.RowPerm => Finset.univ.filter fun b => t.val b = b
  obtain ⟨s,hs,hmax⟩ := S.exists_max_image (fun t => (fixed t).card)
    ⟨r,Finset.mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨hs,he⟩ := Finset.mem_filter.mp hs
  refine ⟨s,μ.mem_activeRows.mpr ?_,he⟩
  intro b hb
  by_cases h : b.2.val < j
  · exact μ.mem_activeRows.mp hs b h
  have hc : b.2.val = j := by omega
  by_contra hn
  let t := μ.swapRow b (s.val b) (s.property b) s
  have ht (x : μ.Box) (hx : s.val x = x) : t.val x = x := by
    have h1 : x ≠ b := by rintro rfl;contradiction
    have h2 : x ≠ s.val b := fun h' => h1 (s.val.injective (hx.trans h'))
    exact (congrArg (swap b (s.val b)) hx).trans (swap_apply_of_ne_of_ne h1 h2)
  have hwb : w (s.val b) = w b := (congrFun he b).trans ((hu b hc).trans (hw b hc).symm)
  have hm : t ∈ S := by
    refine Finset.mem_filter.mpr ⟨μ.mem_activeRows.mpr
      (fun a ha => ht a (μ.mem_activeRows.mp hs a ha)),?_⟩
    rw [← he]
    funext a
    change w (swap b (s.val b) (s.val a)) = w (s.val a)
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1,hwb]
    · rw [h2,hwb]
    · rfl
  have hlt : fixed s ⊂ fixed t := by
    refine Finset.ssubset_def.mpr ⟨fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ht a (Finset.mem_filter.mp ha).2⟩,?_⟩
    intro hsub
    exact hn (Finset.mem_filter.mp (hsub (show b ∈ fixed t from
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,swap_apply_right _ _⟩))).2
  exact (Finset.card_lt_card hlt).not_ge (hmax t hm)

theorem rowSum_injective (j : ℕ) (F : μ.Filling → ℂ)
    (ha : ∀ w (π : μ.Head j), F (w ∘ Perm.ofSubtype π) = parity π * F w)
    (hr : ∀ r ∈ μ.activeRows (j+1), ∀ w, F (w ∘ r.val) = F w)
    (hs : ∀ w, F w ≠ 0 → ∀ b : μ.Box, b.2.val = j → j < (μ.val (w b)).val)
    (hz : ∀ w, μ.rowSum j F w = 0) (v : μ.Filling) : F v = 0 := by
  by_contra hn
  let S := Finset.univ.filter fun w => F w ≠ 0
  obtain ⟨w,hw,hmin⟩ := S.exists_min_image (μ.tailCost (j+1))
    ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
  have hnw := (Finset.mem_filter.mp hw).2
  obtain ⟨π,hπ,hne⟩ := μ.canonical_head F ha w hnw (hs w hnw)
  let u := w ∘ Perm.ofSubtype π
  let T := (μ.activeRows j).filter fun r => F (u ∘ r.val) ≠ 0
  have ht : T.Nonempty := by
    exact ⟨μ.rowIdentity,Finset.mem_filter.mpr ⟨μ.mem_activeRows.mpr (fun _ _ => rfl),hne⟩⟩
  have he (r : μ.RowPerm) (h : r ∈ T) : F (u ∘ r.val) = F u := by
    obtain ⟨hr',hu⟩ := Finset.mem_filter.mp h
    have hc : μ.headCorrect j (u ∘ r.val) := by
      rw [← μ.cost_le_iff,μ.cost_row hr',μ.cost_correct hπ,μ.cost_head]
      exact hmin _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)
    obtain ⟨s,hsm,he⟩ := μ.row_fixing u hr' hπ hc
    rw [← he,hr s hsm]
  have hzero := hz u
  have he' : μ.rowSum j F u = ∑ r ∈ T, F (u ∘ r.val) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro r hr' hn'
    exact not_not.mp (fun h => hn' (Finset.mem_filter.mpr ⟨hr',h⟩))
  rw [he',Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul] at hzero
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ht).ne') hne hzero

end Vienna15.Shape
