module

public import Vienna15.OuterSampling
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

open Set

namespace Vienna15

/-- A nonvanishing least-order coefficient stays separated from the normalized
tail uniformly on a compact set. The coefficients may vary with the point. -/
theorem uniform_leading_coefficient {E : Type*} [TopologicalSpace E] {C : Set E}
    (hC : IsCompact C) (hne : C.Nonempty) (N : ℕ) (a : ℕ → E → ℝ)
    (ha : ∀ j, Continuous (a j)) (h0 : ∀ x ∈ C, a 0 x ≠ 0) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ C,
      |(a 0 x + ∑ j ∈ Finset.range N, a (j + 1) x * ε ^ (j + 1)) - a 0 x| <
        |a 0 x| := by
  have hhead : Continuous (fun x => |a 0 x|) := (ha 0).abs
  obtain ⟨u, hu, hmin⟩ := hC.exists_isMinOn hne hhead.continuousOn
  let F := fun x => ∑ j ∈ Finset.range N, |a (j + 1) x|
  have hF : Continuous F := continuous_finsetSum _ (fun j _ => (ha (j + 1)).abs)
  obtain ⟨v, hv, hmax⟩ := hC.exists_isMaxOn hne hF.continuousOn
  have hu' := abs_pos.mpr (h0 u hu)
  have hv' : 0 ≤ F v := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let δ := min 1 (|a 0 u| / (F v + 1))
  have hdiv : 0 < |a 0 u| / (F v + 1) := div_pos hu' (by linarith)
  refine ⟨δ, lt_min zero_lt_one hdiv, ?_⟩
  intro ε hε hεδ x hx
  have hε₁ : ε ≤ 1 := (hεδ.trans_le (min_le_left _ _)).le
  have hε₂ : ε * (F v + 1) < |a 0 u| :=
    (lt_div_iff₀ (by linarith)).mp (hεδ.trans_le (min_le_right _ _))
  have hb (j : ℕ) : ε ^ (j + 1) ≤ ε := by
    rw [pow_succ]
    exact mul_le_of_le_one_left hε.le (pow_le_one₀ hε.le hε₁)
  rw [add_sub_cancel_left]
  calc
    |∑ j ∈ Finset.range N, a (j + 1) x * ε ^ (j + 1)|
        ≤ ∑ j ∈ Finset.range N, |a (j + 1) x * ε ^ (j + 1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range N, |a (j + 1) x| * ε := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
      exact mul_le_mul_of_nonneg_left (hb j) (abs_nonneg _)
    _ = F x * ε := by rw [Finset.sum_mul]
    _ ≤ F v * ε := mul_le_mul_of_nonneg_right (hmax hx) hε.le
    _ < |a 0 u| := by nlinarith
    _ ≤ |a 0 x| := hmin hx

end Vienna15
