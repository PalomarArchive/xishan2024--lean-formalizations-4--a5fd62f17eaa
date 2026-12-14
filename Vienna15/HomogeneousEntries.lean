module

public import Vienna15.TensorWords
public import Mathlib.Data.Sym.Card

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

variable {X α : Type} [TopologicalSpace X] {k : ℕ}

/-- Degree k monomials indexed by multisets, including repeated coordinates. -/
def monomialFamily (x : α → C(X, ℂ)) (k : ℕ) (s : Sym α k) : C(X, ℂ) :=
  (s.val.map x).prod

theorem monomialFamily_card (α : Type) [Fintype α] (k : ℕ) :
    Fintype.card (Sym α k) = symmetricDimension (Fintype.card α) k :=
  Sym.card_sym_eq_choose _

theorem word_mem_monomial_span (x : α → C(X, ℂ)) (w : Fin k → α) :
    (∏ l, x (w l)) ∈ Submodule.span ℂ (Set.range (monomialFamily x k)) := by
  refine Submodule.subset_span ⟨⟨Finset.univ.val.map w, by simp⟩,?_⟩
  simp only [monomialFamily, Multiset.map_map]
  rfl

theorem linear_product_mem_monomial_span [Fintype α] (x : α → C(X, ℂ)) (a : Fin k → α → ℂ) :
    (∏ l, ∑ i, a l i • x i) ∈ Submodule.span ℂ (Set.range (monomialFamily x k)) := by
  rw [Fintype.prod_sum]
  apply Submodule.sum_mem
  intro w _
  rw [Finset.prod_smul]
  exact Submodule.smul_mem _ _ (word_mem_monomial_span x w)

end Vienna15
