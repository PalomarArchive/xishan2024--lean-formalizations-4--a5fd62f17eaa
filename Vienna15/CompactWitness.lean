module

public import Vienna15.Separation
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.StdSimplex
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Set

namespace Vienna15

/-- A compact set has a compact convex hull in finite-dimensional real space. -/
theorem compact_convexHull_finite_dimensional
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ E + 2
  let B (j : Fin N) : Set E :=
    (fun p : (Fin (j : ℕ) → ℝ) × (Fin (j : ℕ) → E) =>
       ∑ i, p.1 i • p.2 i) ''
     (stdSimplex ℝ (Fin (j : ℕ)) ×ˢ (Set.univ.pi fun _ => s))
  have hB (j : Fin N) : IsCompact (B j) := by
    refine ((isCompact_stdSimplex ℝ _).prod (isCompact_univ_pi fun _ => hs)).image ?_
    fun_prop
  have heq : convexHull ℝ s = ⋃ j, B j := by
    ext x
    constructor
    · intro hx
      obtain ⟨ι, hi, z, w, hz, hind, hw, hsum, hval⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      letI : Fintype ι := hi
      have hk : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hind.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      let j : Fin N := ⟨Fintype.card ι, by dsimp [N]; omega⟩
      let e := Fintype.equivFin ι
      apply Set.mem_iUnion.mpr
      refine ⟨j, ⟨(fun i => w (e.symm i), fun i => z (e.symm i)), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩
      · intro i
        exact (hw _).le
      · simpa only [Function.comp_apply] using (e.symm.sum_comp w).trans hsum
      · intro i _
        exact hz ⟨e.symm i, rfl⟩
      · simpa only [Function.comp_apply] using (e.symm.sum_comp (fun i => w i • z i)).trans hval
    · intro hx
      obtain ⟨j, ⟨w, z⟩, ⟨hw, hz⟩, rfl⟩ := Set.mem_iUnion.mp hx
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [heq]
  exact isCompact_iUnion hB

theorem compact_local_unit_vectors (k : ℕ) :
    IsCompact {a : Fin k → ℂ | IsUnitVector a} := by
  classical
  have hcont : Continuous (fun a : Fin k → ℂ => ∑ i, Complex.normSq (a i)) :=
    continuous_finsetSum _ (fun i _ => Complex.continuous_normSq.comp (continuous_apply i))
  refine (isCompact_univ_pi fun _ : Fin k => isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_eq hcont continuous_const) ?_
  intro a ha i _
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ zero_le_one
  rw [← Complex.normSq_eq_norm_sq, one_pow]
  calc
    Complex.normSq (a i) ≤ ∑ j, Complex.normSq (a j) :=
      Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (a j)) (Finset.mem_univ i)
    _ = 1 := ha

/-- The separable set used in the full spectral statement is compact. -/
theorem compact_separableStates (m n : ℕ) : IsCompact (separableStates m n) := by
  classical
  have hc : Continuous (fun p : (Fin m → ℂ) × (Fin n → ℂ) =>
       pureProductProjector p.1 p.2) := by
    unfold pureProductProjector
    fun_prop
  have hs := ((compact_local_unit_vectors m).prod (compact_local_unit_vectors n)).image hc
  apply compact_convexHull_finite_dimensional
  have heq : {X : PairOperator m n | ∃ (a : Fin m → ℂ) (b : Fin n → ℂ),
      IsUnitVector a ∧ IsUnitVector b ∧ X = pureProductProjector a b} =
      (fun p : (Fin m → ℂ) × (Fin n → ℂ) => pureProductProjector p.1 p.2) ''
        ({a | IsUnitVector a} ×ˢ {b | IsUnitVector b}) := by
    apply Set.ext
    intro X
    constructor
    · rintro ⟨a,b,ha,hb,rfl⟩
      exact ⟨(a,b),⟨ha,hb⟩,rfl⟩
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨a,b,ha,hb,rfl⟩
  rw [heq]
  exact hs

/-- Hahn--Banach produces a strict support witness on every entangled orbit point. -/
theorem strict_support_witness_of_not_absolutelySeparable {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (h : ¬ AbsolutelySeparable spectrum) :
    ∃ (U : Matrix.unitaryGroup (LocalPair m n) ℂ) (f : PairOperator m n →L[ℝ] ℝ) (c : ℝ),
      (∀ (a : Fin m → ℂ) (b : Fin n → ℂ),
        IsUnitVector a → IsUnitVector b → f (pureProductProjector a b) < c) ∧
      (let u : PairOperator m n := U
       c < f (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ)) := by
  classical
  unfold AbsolutelySeparable at h
  push Not at h
  obtain ⟨U, hU⟩ := h
  letI : LocallyConvexSpace ℝ (PairOperator m n) := by
    exact NormedSpace.toLocallyConvexSpace
  obtain ⟨f,c,hf,hc⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) (compact_separableStates m n).isClosed hU
  refine ⟨U, f, c, ?_, hc⟩
  intro a b ha hb
  exact hf _ (subset_convexHull ℝ _ ⟨a,b,ha,hb,rfl⟩)

end Vienna15
