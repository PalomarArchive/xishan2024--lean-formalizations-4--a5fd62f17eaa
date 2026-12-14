module

public import Vienna15.UniformCoefficient
public import Vienna15.InertiaRank

@[expose] public section

noncomputable section

open Set Matrix Polynomial

namespace Vienna15

/-- Uniformly in a compact parameter family, the first coefficient with a
nonvanishing leading term identifies the least nonzero polynomial degree. -/
theorem uniform_lowest_polynomial_degree
    {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (P : ℝ → E → ℝ[X]) (i j N : ℕ) (a : ℕ → E → ℝ)
    (ha : ∀ l, Continuous (a l))
    (hhead : ∀ x ∈ K, a 0 x ≠ 0)
    (hlow : ∀ ε x, x ∈ K → ∀ l < i, (P ε x).coeff l = 0)
    (hfactor : ∀ ε x, x ∈ K → (P ε x).coeff i =
      ε ^ j * (a 0 x + ∑ l ∈ Finset.range N, a (l + 1) x * ε ^ (l + 1))) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x ∈ K, (P ε x).natTrailingDegree = i := by
  obtain ⟨δ, hδ, hu⟩ := uniform_leading_coefficient hK hne N a ha hhead
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hεδ x hx
  have hb := hu ε hε hεδ x hx
  have hn : a 0 x + ∑ l ∈ Finset.range N, a (l + 1) x * ε ^ (l + 1) ≠ 0 := by
    intro h
    rw [h, zero_sub, abs_neg] at hb
    exact (lt_irrefl _ hb)
  have hcoef : (P ε x).coeff i ≠ 0 := by
    rw [hfactor ε x hx]
    exact mul_ne_zero (pow_ne_zero _ hε.ne') hn
  have hP : P ε x ≠ 0 := by intro h; simp [h] at hcoef
  exact le_antisymm (natTrailingDegree_le_of_ne_zero hcoef)
    (le_natTrailingDegree hP (hlow ε x hx))

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first coefficient argument yields uniform signature constancy on a
compact connected path of symmetric matrices. -/
theorem uniform_matrix_inertia
    {E : Type*} [TopologicalSpace E] [PreconnectedSpace E] [CompactSpace E] [Nonempty E]
    (M : ℝ → E → Matrix ι ι ℝ) (i j N : ℕ) (a : ℕ → E → ℝ)
    (hc : ∀ ε r s, Continuous (fun x => M ε x r s))
    (hs : ∀ ε x, (M ε x).IsSymm)
    (ha : ∀ l, Continuous (a l))
    (hhead : ∀ x, a 0 x ≠ 0)
    (hlow : ∀ ε x l, l < i → (M ε x).charpoly.coeff l = 0)
    (hfactor : ∀ ε x, (M ε x).charpoly.coeff i =
      ε ^ j * (a 0 x + ∑ l ∈ Finset.range N, a (l + 1) x * ε ^ (l + 1))) :
    ∃ δ > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < δ → ∀ x y,
      sigPos (M ε x).toQuadraticForm' = sigPos (M ε y).toQuadraticForm' ∧
      sigNeg (M ε x).toQuadraticForm' = sigNeg (M ε y).toQuadraticForm' := by
  obtain ⟨δ, hd, hh⟩ := uniform_lowest_polynomial_degree
    (K := (univ : Set E)) isCompact_univ Set.univ_nonempty
    (fun ε x => (M ε x).charpoly) i j N a ha
    (fun x _ => hhead x) (fun ε x _ l => hlow ε x l) (fun ε x _ => hfactor ε x)
  refine ⟨δ, hd, fun ε hε hεδ => symmetric_inertia_constant_of_trailing
    (M ε) (hc ε) (hs ε) ?_⟩
  intro x y
  exact (hh ε hε hεδ x trivial).trans (hh ε hε hεδ y trivial).symm

end Vienna15
