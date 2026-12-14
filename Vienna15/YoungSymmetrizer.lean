module

public import Vienna15.Specification
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

/-- Weakly decreasing row lengths with zero padding to d rows. -/
abbrev Shape (d k : ℕ) :=
  {r : Fin d → Fin (k+1) // Antitone r ∧ ∑ i, (r i).val = k}

namespace Shape
variable {d k : ℕ} (μ : Shape d k)

abbrev Box := Σ i : Fin d, Fin (μ.val i).val

theorem card_box : Fintype.card μ.Box = k := by
  unfold Box
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using μ.property.2

def hook (b : μ.Box) : ℕ :=
  1 + (Finset.univ.filter (fun c : μ.Box =>
    (b.1 = c.1 ∧ b.2.val < c.2.val) ∨ (b.2.val = c.2.val ∧ b.1 < c.1))).card

def hooks := ∏ b, μ.hook b

def hookDimension : ℚ := (k.factorial : ℚ) / μ.hooks

theorem hooks_pos : 0 < μ.hooks :=
  Finset.prod_pos fun _ _ => Nat.add_pos_left Nat.one_pos _

theorem hookDimension_pos : 0 < μ.hookDimension :=
  div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr μ.hooks_pos)

abbrev RowPerm := {π : Equiv.Perm μ.Box // ∀ b, (π b).1 = b.1}
abbrev ColumnPerm := {π : Equiv.Perm μ.Box // ∀ b, (π b).2.val = b.2.val}

def rowIdentity : μ.RowPerm := ⟨1,fun _ => rfl⟩
def columnIdentity : μ.ColumnPerm := ⟨1,fun _ => rfl⟩

instance : Nonempty μ.RowPerm := ⟨μ.rowIdentity⟩
instance : Nonempty μ.ColumnPerm := ⟨μ.columnIdentity⟩

def normalization : ℚ :=
  (μ.hooks : ℚ) * Fintype.card μ.RowPerm * Fintype.card μ.ColumnPerm

theorem normalization_pos : 0 < μ.normalization := by
  have hh := μ.hooks_pos
  unfold normalization
  positivity

variable {α : Type}

def youngEntry (v w : μ.Box → α) : ℤ :=
  ∑ r : μ.RowPerm, ∑ c : μ.ColumnPerm,
    if w = v ∘ r.val ∘ c.val then (Equiv.Perm.sign c.val : ℤ) else 0

theorem youngEntry_injective {β : Type} (f : α → β) (hf : Function.Injective f)
    (v w : μ.Box → α) : μ.youngEntry (f ∘ v) (f ∘ w) = μ.youngEntry v w := by
  unfold youngEntry
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro c _
  have he : f ∘ w = (f ∘ v) ∘ r.val ∘ c.val ↔ w = v ∘ r.val ∘ c.val := by
    exact ⟨fun h => funext fun b => hf (congrFun h b),fun h => congrArg (f ∘ ·) h⟩
  simp only [he]

theorem youngEntry_row (f : Fin d → α) (hf : Function.Injective f) :
    let v := fun b : μ.Box => f b.1
    μ.youngEntry v v = (Fintype.card μ.RowPerm : ℤ) := by
  intro v
  unfold youngEntry
  have hh (r : μ.RowPerm) : (∑ c : μ.ColumnPerm,
      if v = v ∘ r.val ∘ c.val then (Equiv.Perm.sign c.val : ℤ) else 0) = 1 := by
    rw [Finset.sum_eq_single μ.columnIdentity]
    · have he : v = v ∘ r.val ∘ μ.columnIdentity.val := by
        funext b
        exact congrArg f (r.property b).symm
      rw [ite_eq_left he]
      simp [columnIdentity]
    · intro c _ hc
      apply ite_eq_right
      intro he
      apply hc
      apply Subtype.ext
      apply Equiv.ext
      intro b
      have h : b.1 = (r.val (c.val b)).1 := hf (congrFun he b)
      rw [r.property] at h
      change c.val b = b
      exact Sigma.ext h.symm ((Fin.heq_ext_iff (by rw [h])).mpr (c.property b))
    · simp
  simp [hh]

def youngWeight [Fintype α] (v : μ.Box → α) : ℚ :=
  (∑ w : μ.Box → α, (μ.youngEntry v w : ℚ)^2) / μ.normalization

theorem youngWeight_nonneg [Fintype α] (v : μ.Box → α) : 0 ≤ μ.youngWeight v :=
  div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) μ.normalization_pos.le

theorem youngWeight_row_pos [Fintype α] (f : Fin d → α) (hf : Function.Injective f) :
    0 < μ.youngWeight (fun b => f b.1) := by
  apply div_pos _ μ.normalization_pos
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨fun b => f b.1,Finset.mem_univ _,?_⟩
  rw [μ.youngEntry_row f hf]
  positivity

theorem youngWeight_equiv [Fintype α] (π : Equiv.Perm α) (v : μ.Box → α) :
    μ.youngWeight (π ∘ v) = μ.youngWeight v := by
  unfold youngWeight
  apply congrArg (fun z : ℚ => z / μ.normalization)
  symm
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl μ.Box) π)
  intro w
  change _ = (μ.youngEntry (π ∘ v) (π ∘ w) : ℚ)^2
  rw [μ.youngEntry_injective π π.injective]

end Shape
end Vienna15
