module

public import Vienna15.YoungNormalization

@[expose] public section

noncomputable section
open scoped Classical

namespace Vienna15

def fiberWeight {I : Type} (s : Finset I) (g : I → ℕ) (n : ℕ) : ℕ :=
  ∏ i ∈ Finset.range n, (s.filter fun b => g b = i).card.factorial

theorem fiberWeight_insert {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℕ) (n : ℕ)
    (b : I) (hb : b ∉ s) (hn : g b < n) :
    fiberWeight (insert b s) g n =
      ((s.filter fun a => g a = g b).card + 1) * fiberWeight s g n := by
  have h (i : ℕ) : ((insert b s).filter fun a => g a = i).card.factorial =
      (if g b = i then (s.filter fun a => g a = i).card + 1 else 1) *
      (s.filter fun a => g a = i).card.factorial := by
    rw [Finset.filter_insert]
    by_cases he : g b = i <;> simp [he,hb,Nat.factorial_succ]
  simp only [fiberWeight, h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_range,hn,
    ite_true]

theorem fiberWeight_congr {I : Type} {s : Finset I} {g f : I → ℕ}
    (h : ∀ b ∈ s, g b = f b) (n : ℕ) : fiberWeight s g n = fiberWeight s f n := by
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.filter_congr (show ∀ b ∈ s, g b = i ↔ f b = i by
    intro b hb; rw [h b hb])]

def preservingEquiv {I J : Type} (g : I → J) :
    {π : Equiv.Perm I // ∀ b, g (π b) = g b} ≃
      ((i : J) → Equiv.Perm {b // g b = i}) where
  toFun π i := π.val.subtypePerm fun b => by rw [π.property b]
  invFun e := ⟨(Equiv.sigmaFiberEquiv g).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv g)),
      fun b => (e (g b) ⟨b,rfl⟩).property⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨b,rfl⟩
    rfl

theorem fiberWeight_count {I : Type} [DecidableEq I] (s : Finset I) (g : I → ℕ) (n : ℕ)
    (hn : ∀ b ∈ s, g b < n) :
    (∑ π : Equiv.Perm (↥s), if ∀ b, g (π b) = g b then 1 else 0) =
      fiberWeight s g n := by
  let f : ↥s → Fin n := fun b => ⟨g b,hn _ b.property⟩
  have he (π : Equiv.Perm (↥s)) :
      (∀ b, g (π b) = g b) ↔ ∀ b, f (π b) = f b :=
    forall_congr' fun b => ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
  simp only [he, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    Fintype.card_congr (preservingEquiv f), Fintype.card_pi, Fintype.card_perm]
  rw [fiberWeight, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have hi : {b // f b = i} ≃ ↥(s.filter fun b => g b = i.val) :=
    { toFun := fun b => ⟨b.val,Finset.mem_filter.mpr ⟨b.val.property,congrArg Fin.val b.property⟩⟩
      invFun := fun b => ⟨⟨b.val,(Finset.mem_filter.mp b.property).1⟩,
        Fin.ext (Finset.mem_filter.mp b.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr hi, Fintype.card_coe]

namespace Shape

variable {d k : ℕ} (μ : Shape d k)

def colTail (j t : ℕ) : Finset μ.Box :=
  Finset.univ.filter fun b => b.2.val = j ∧ t ≤ b.1.val

def rowRange (j t : ℕ) : Finset μ.RowPerm :=
  Finset.univ.filter fun r => ∀ b : μ.Box, b.2.val < j ∨ (b.2.val = j ∧ b.1.val < t) → r.val b = b

def colAt (r : μ.RowPerm) (b : μ.Box) := (r.val b).2.val

def rowChoices (a : μ.Box) : Finset μ.Box :=
  Finset.univ.filter fun b => b.1 = a.1 ∧ a.2.val ≤ b.2.val

theorem mem_colTail {j t : ℕ} {b : μ.Box} :
    b ∈ μ.colTail j t ↔ b.2.val = j ∧ t ≤ b.1.val := by simp [colTail]

theorem mem_rowChoices {a b : μ.Box} :
    b ∈ μ.rowChoices a ↔ b.1 = a.1 ∧ a.2.val ≤ b.2.val := by simp [rowChoices]

theorem mem_rowRange {j t : ℕ} {r : μ.RowPerm} :
    r ∈ μ.rowRange j t ↔ ∀ b : μ.Box, b.2.val < j ∨ (b.2.val = j ∧ b.1.val < t) → r.val b = b := by
  simp [rowRange]

theorem box_ext {a b : μ.Box} (hr : a.1 = b.1) (hc : a.2.val = b.2.val) : a = b :=
  Sigma.ext hr ((Fin.heq_ext_iff (by rw [hr])).mpr hc)

theorem hook_split (a : μ.Box) :
    μ.hook a = (μ.rowChoices a).card + (μ.colTail a.2.val (a.1.val + 1)).card := by
  have he : μ.rowChoices a ∪ μ.colTail a.2.val (a.1.val + 1) =
      insert a (Finset.univ.filter (fun c : μ.Box =>
        (a.1 = c.1 ∧ a.2.val < c.2.val) ∨ (a.2.val = c.2.val ∧ a.1 < c.1))) := by
    ext b
    simp only [Finset.mem_union, mem_rowChoices, mem_colTail, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h : b = a
    · subst b; simp
    have : b.1 = a.1 → b.2.val ≠ a.2.val := fun h' he => h (μ.box_ext h' he)
    rw [or_iff_right h]
    omega
  have hd : Disjoint (μ.rowChoices a) (μ.colTail a.2.val (a.1.val + 1)) := by
    rw [Finset.disjoint_left]
    intro b hb hc
    have h := (μ.mem_rowChoices.mp hb).1
    have h' := (μ.mem_colTail.mp hc).2
    omega
  rw [← Finset.card_union_of_disjoint hd, he, Finset.card_insert_of_notMem (by simp)]
  exact add_comm _ _

end Shape
end Vienna15
