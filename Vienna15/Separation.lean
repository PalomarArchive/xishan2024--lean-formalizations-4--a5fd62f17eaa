module

public import Vienna15.Specification

@[expose] public section

noncomputable section
open scoped Matrix

namespace Vienna15

/-- An upper bound on pure product projectors holds on their convex hull. -/
theorem separable_le_of_product_le {m n : ℕ}
    (f : PairOperator m n →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
      IsUnitVector a → IsUnitVector b → f (pureProductProjector a b) ≤ c)
    {X : PairOperator m n} (hX : X ∈ separableStates m n) : f X ≤ c := by
  have hc : Convex ℝ (f ⁻¹' Set.Iic c) := (convex_Iic c).linear_preimage f
  apply convexHull_min (t := f ⁻¹' Set.Iic c) _ hc hX
  rintro Y ⟨a, b, ha, hb, rfl⟩
  exact h a b ha hb

/-- A product-state support bound is equivalent to the same bound on all separable states. -/
theorem separable_support_iff {m n : ℕ}
    (f : PairOperator m n →ₗ[ℝ] ℝ) (c : ℝ) :
    (∀ X ∈ separableStates m n, f X ≤ c) ↔
      ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
        IsUnitVector a → IsUnitVector b → f (pureProductProjector a b) ≤ c := by
  constructor
  · intro h a b ha hb
    exact h _ (subset_convexHull ℝ _ ⟨a, b, ha, hb, rfl⟩)
  · intro h X hX
    exact separable_le_of_product_le f c h hX

/-- A strict witness against one point of the full unitary orbit falsifies
absolute separability, with no assumption on spectral multiplicities. -/
theorem not_absolutelySeparable_of_strict_support_witness {m n : ℕ}
    (spectrum : LocalPair m n → ℝ)
    (U : Matrix.unitaryGroup (LocalPair m n) ℂ)
    (f : PairOperator m n →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
      IsUnitVector a → IsUnitVector b → f (pureProductProjector a b) ≤ c)
    (hs : let u : PairOperator m n := U
          c < f (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ)) :
    ¬ AbsolutelySeparable spectrum := by
  intro hA
  exact (not_lt_of_ge (separable_le_of_product_le f c h (hA U))) hs

end Vienna15
