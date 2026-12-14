module

public import Vienna15.HookWeights

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k)

theorem col_lt (b : μ.Box) : b.2.val < k + 1 :=
  b.2.isLt.trans (μ.val b.1).isLt

theorem colAt_ge {j t : ℕ} {r : μ.RowPerm} (hr : r ∈ μ.rowRange j t)
    {b : μ.Box} (hb : j ≤ b.2.val) : j ≤ μ.colAt r b := by
  by_contra! h
  have he := r.val.injective (μ.mem_rowRange.mp hr (r.val b) (Or.inl h))
  unfold colAt at h
  rw [he] at h
  exact h.not_ge hb

theorem rowRange_succ (a : μ.Box) (r : μ.RowPerm) :
    r ∈ μ.rowRange a.2.val (a.1.val+1) ↔
      r ∈ μ.rowRange a.2.val a.1.val ∧ r.val a = a := by
  rw [mem_rowRange,mem_rowRange]
  constructor
  · intro h
    exact ⟨fun b hb => h b (by omega),h a (by omega)⟩
  · rintro ⟨h,ha⟩ b hb
    by_cases hc : b.2.val = a.2.val ∧ b.1.val = a.1.val
    · rwa [μ.box_ext (Fin.ext hc.2) hc.1]
    exact h b (by omega)

def swapRow (a b : μ.Box) (h : b.1 = a.1) (r : μ.RowPerm) : μ.RowPerm :=
  ⟨Equiv.swap a b * r.val,fun x => by
    rw [Equiv.Perm.mul_apply,Equiv.swap_apply_def]
    have hx := r.property x
    split_ifs with he he
    · exact h.trans ((congrArg Sigma.fst he).symm.trans hx)
    · exact h.symm.trans ((congrArg Sigma.fst he).symm.trans hx)
    · exact hx⟩

theorem swapRow_mem {a b : μ.Box} (hb : b ∈ μ.rowChoices a) {r : μ.RowPerm}
    (hr : r ∈ μ.rowRange a.2.val a.1.val) :
    μ.swapRow a b (μ.mem_rowChoices.mp hb).1 r ∈ μ.rowRange a.2.val a.1.val := by
  obtain ⟨h1,h2⟩ := μ.mem_rowChoices.mp hb
  rw [mem_rowRange] at hr ⊢
  intro x hx
  have ha : x ≠ a := by rintro rfl; omega
  have hb' : x ≠ b := by rintro rfl; omega
  exact (congrArg (Equiv.swap a b) (hr x hx)).trans (Equiv.swap_apply_of_ne_of_ne ha hb')

theorem swapRow_colAt {a b : μ.Box} (h : b.1 = a.1) (r : μ.RowPerm)
    {x : μ.Box} (hx : x ∈ μ.colTail a.2.val (a.1.val+1)) :
    μ.colAt (μ.swapRow a b h r) x = μ.colAt r x := by
  have hx' := (μ.mem_colTail.mp hx).2
  have he := r.property x
  have h1 : r.val x ≠ a := fun e => by have := congrArg Sigma.fst e; omega
  have h2 : r.val x ≠ b := fun e => by have := congrArg Sigma.fst e; omega
  exact congrArg (fun z : μ.Box => z.2.val) (Equiv.swap_apply_of_ne_of_ne h1 h2)

theorem hook_choice_sum (a : μ.Box) {r : μ.RowPerm}
    (hr : r ∈ μ.rowRange a.2.val a.1.val) :
    (∑ b ∈ μ.rowChoices a,
      (((μ.colTail a.2.val (a.1.val+1)).filter fun x => μ.colAt r x = b.2.val).card + 1)) =
      μ.hook a := by
  let S := μ.colTail a.2.val (a.1.val+1)
  let U := μ.rowChoices a
  let g := fun b : μ.Box => b.2.val
  have h : ∀ x ∈ S, μ.colAt r x ∈ U.image g := by
    intro x hx
    obtain ⟨h1,h2⟩ := μ.mem_colTail.mp hx
    have hlt : μ.colAt r x < (μ.val a.1).val := by
      have hle : (μ.val x.1).val ≤ (μ.val a.1).val := μ.property.1 (by omega)
      have hy := (r.val x).2.isLt
      exact hy.trans_le (le_trans (le_of_eq (congrArg (fun i => (μ.val i).val) (r.property x))) hle)
    exact Finset.mem_image.mpr ⟨⟨a.1,_,hlt⟩, μ.mem_rowChoices.mpr
      ⟨rfl,μ.colAt_ge hr h1.ge⟩,rfl⟩
  have hi : Set.InjOn g U := by
    intro b hb c hc he
    exact μ.box_ext ((μ.mem_rowChoices.mp hb).1.trans (μ.mem_rowChoices.mp hc).1.symm) he
  have he := Finset.sum_card_fiberwise_eq_card_filter S (U.image g) (μ.colAt r)
  rw [Finset.sum_image hi,Finset.filter_true_of_mem h] at he
  rw [Finset.sum_add_distrib,Finset.sum_const, smul_eq_mul,mul_one,μ.hook_split,add_comm]
  exact congrArg (_ + ·) he

def hookSum (j t : ℕ) : ℕ :=
  ∑ r ∈ μ.rowRange j t, fiberWeight (μ.colTail j t) (μ.colAt r) (k+1)

theorem colTail_succ (a : μ.Box) :
    μ.colTail a.2.val a.1.val = insert a (μ.colTail a.2.val (a.1.val+1)) := by
  ext b
  rw [mem_colTail, Finset.mem_insert, mem_colTail]
  by_cases h : b = a
  · subst b; simp
  rw [or_iff_right h]
  have hn : b.2.val = a.2.val → b.1.val ≠ a.1.val :=
    fun h1 h2 => h (μ.box_ext (Fin.ext h2) h1)
  omega

theorem hookSum_step (a : μ.Box) :
    μ.hookSum a.2.val a.1.val = μ.hook a * μ.hookSum a.2.val (a.1.val+1) := by
  let S := μ.colTail a.2.val (a.1.val+1)
  let T := μ.rowRange a.2.val a.1.val
  let T' := μ.rowRange a.2.val (a.1.val+1)
  let U := μ.rowChoices a
  have hu (r : μ.RowPerm) (hr : r ∈ T) : r.val a ∈ U :=
    μ.mem_rowChoices.mpr ⟨r.property a,μ.colAt_ge hr le_rfl⟩
  let s := fun (b : μ.Box) (hb : b ∈ U) (r : μ.RowPerm) =>
    μ.swapRow a b (μ.mem_rowChoices.mp hb).1 r
  have hsw (b : μ.Box) (hb : b ∈ U) (r : μ.RowPerm) : s b hb (s b hb r) = r := by
    apply Subtype.ext
    apply Equiv.ext; intro x
    change Equiv.swap a b (Equiv.swap a b (r.val x)) = _
    simp
  let G := fun (r : μ.RowPerm) (b : μ.Box) =>
    ((S.filter fun x => μ.colAt r x = b.2.val).card + 1) * fiberWeight S (μ.colAt r) (k+1)
  have hn : a ∉ S := by simp [S, mem_colTail]
  unfold hookSum
  trans ∑ p ∈ T' ×ˢ U, G p.1 p.2
  · refine Finset.sum_bij' (fun r hr => (s (r.val a) (hu r hr) r, r.val a))
      (fun p hp => s p.2 (Finset.mem_product.mp hp).2 p.1) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      refine Finset.mem_product.mpr ⟨(μ.rowRange_succ a _).mpr
        ⟨μ.swapRow_mem (hu r hr) hr,?_⟩, hu r hr⟩
      exact Equiv.swap_apply_right a _
    · rintro ⟨r,b⟩ hp
      obtain ⟨hr,hb⟩ := Finset.mem_product.mp hp
      exact μ.swapRow_mem hb ((μ.rowRange_succ a r).mp hr).1
    · intro r hr
      exact hsw _ (hu r hr) r
    · rintro ⟨r,b⟩ hp
      obtain ⟨hr,hb⟩ := Finset.mem_product.mp hp
      have he : (s b hb r).val a = b := by
        change Equiv.swap a b (r.val a) = b
        rw [((μ.rowRange_succ a r).mp hr).2,Equiv.swap_apply_left]
      refine Prod.ext ?_ he
      apply Subtype.ext
      change Equiv.swap a ((s b hb r).val a) * (s b hb r).val = r.val
      rw [he]
      exact congrArg Subtype.val (hsw b hb r)
    · intro r hr
      rw [μ.colTail_succ, fiberWeight_insert _ _ _ _ hn (μ.col_lt (r.val a))]
      have he : ∀ x ∈ S, μ.colAt (s (r.val a) (hu r hr) r) x = μ.colAt r x :=
        fun _ hx => μ.swapRow_colAt _ _ hx
      dsimp only [G]
      rw [fiberWeight_congr he,Finset.filter_congr (show ∀ x ∈ S,
        μ.colAt (s (r.val a) (hu r hr) r) x = (r.val a).2.val ↔
        μ.colAt r x = (r.val a).2.val by intro x hx; rw [he x hx])]
      rfl
  · rw [Finset.sum_product,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    dsimp only [G]
    rw [← Finset.sum_mul, μ.hook_choice_sum a ((μ.rowRange_succ a r).mp hr).1]

def activeRows (j : ℕ) := μ.rowRange j 0

def columnHooks (j : ℕ) := ∏ b ∈ μ.colTail j 0, μ.hook b

theorem mem_activeRows {j : ℕ} {r : μ.RowPerm} :
    r ∈ μ.activeRows j ↔ ∀ b : μ.Box, b.2.val < j → r.val b = b := by
  simp [activeRows,mem_rowRange]

theorem hookSum_eq (j t : ℕ) (ht : t ≤ d) :
    μ.hookSum j t = (∏ b ∈ μ.colTail j t, μ.hook b) * (μ.activeRows (j+1)).card := by
  induction ht using Nat.decreasingInduction with
  | self =>
    have he : μ.colTail j d = ∅ := by
      ext b
      simp [mem_colTail]
    have hr : μ.rowRange j d = μ.activeRows (j+1) := by
      ext r
      rw [mem_rowRange,mem_activeRows]
      exact forall_congr' fun b => imp_congr_left (by omega)
    simp [hookSum,he,hr,fiberWeight]
  | of_succ t ht ih =>
    by_cases ha : ∃ a : μ.Box, a.1.val = t ∧ a.2.val = j
    · obtain ⟨a,rfl,rfl⟩ := ha
      rw [μ.hookSum_step,ih,μ.colTail_succ,Finset.prod_insert (by simp [mem_colTail]),mul_assoc]
    · push Not at ha
      have hc : μ.colTail j t = μ.colTail j (t+1) := by
        ext b
        rw [mem_colTail,mem_colTail]
        have := ha b
        omega
      have hr : μ.rowRange j t = μ.rowRange j (t+1) := by
        ext r
        rw [mem_rowRange,mem_rowRange]
        refine forall_congr' fun b => imp_congr_left ?_
        have := ha b
        omega
      unfold hookSum at ih ⊢
      rw [hr,hc,ih]

theorem column_hook_count (j : ℕ) :
    (∑ r ∈ μ.activeRows j, ∑ π : Equiv.Perm (↥(μ.colTail j 0)),
      if ∀ b, μ.colAt r (π b) = μ.colAt r b then 1 else 0) =
        μ.columnHooks j * (μ.activeRows (j+1)).card := by
  have he (r : μ.RowPerm) := fiberWeight_count (μ.colTail j 0) (μ.colAt r) (k+1)
    (fun b _ => μ.col_lt (r.val b))
  trans ∑ r ∈ μ.activeRows j, fiberWeight (μ.colTail j 0) (μ.colAt r) (k+1)
  · exact Finset.sum_congr rfl (fun r _ => he r)
  exact μ.hookSum_eq j 0 (Nat.zero_le _)

end Vienna15.Shape
