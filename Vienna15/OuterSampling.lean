module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Algebra.Ring.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

open Set

namespace Vienna15

/-- A small nonnegative perturbation does not move a positive maximum to the
boundary of an open set. This is the compact-closure step in the outer
Hermite sampling argument. -/
theorem exists_interior_perturbed_max {E : Type*} [TopologicalSpace E]
    {C : Set E} (hC : IsOpen C) (hcomp : IsCompact (closure C))
    {F G : E → ℝ} (hF : Continuous F) (hG : Continuous G)
    (hzero : ∀ x ∈ frontier C, F x = 0) (hGnonneg : ∀ x, 0 ≤ G x)
    {x : E} (hx : x ∈ C) (hxpos : 0 < F x) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → η < δ →
      ∃ y ∈ C, IsMaxOn (fun z => F z - η * G z) (closure C) y := by
  let δ := F x / (G x + 1)
  have hd : 0 < δ := div_pos hxpos (by linarith [hGnonneg x])
  refine ⟨δ, hd, ?_⟩
  intro η hη hηδ
  have hηbound : η * (G x + 1) < F x :=
    (lt_div_iff₀ (by linarith [hGnonneg x])).mp hηδ
  have hpos : 0 < F x - η * G x := by linarith
  let K := fun z => F z - η * G z
  have hK : Continuous K := hF.sub (continuous_const.mul hG)
  have hx' : x ∈ closure C := subset_closure hx
  obtain ⟨y,hy,hmax⟩ := hcomp.exists_isMaxOn ⟨x,hx'⟩ hK.continuousOn
  refine ⟨y, ?_, hmax⟩
  by_contra h
  have hyboundary : y ∈ frontier C := by
    rw [frontier, hC.interior_eq]
    exact ⟨hy,h⟩
  have hy0 : K y ≤ 0 := by
    dsimp [K]
    rw [hzero y hyboundary]
    exact sub_nonpos.mpr (mul_nonneg hη.le (hGnonneg y))
  exact (not_lt_of_ge (hy0.trans' (hmax hx'))) hpos

end Vienna15
