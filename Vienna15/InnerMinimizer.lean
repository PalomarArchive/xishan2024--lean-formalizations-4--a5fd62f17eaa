module

public import Vienna15.OuterStationary
public import Vienna15.InnerSignature
public import Vienna15.Witness
public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open Set MvPolynomial

namespace Vienna15

/-- Inside the open witness ball the quartic penalty controls the sum of the
two squared local norms. -/
theorem innerValue_coercive_bound {u w p score : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hp : 0 ≤ p) (hs : score ≤ u * w) :
    u + w - 8 ≤ innerValue u w p score := by
  have hprod : 0 ≤ p * u * w := mul_nonneg (mul_nonneg hp hu) hw
  unfold innerValue
  nlinarith only [hs, hprod, sq_nonneg (u - w), sq_nonneg (u - 3), sq_nonneg (w - 3)]

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

omit [Fintype σ] [DecidableEq σ] in
/-- A continuous objective bounding the squared coordinates from below attains
a global minimum, at a point no worse than any supplied trial. -/
theorem exists_isMin_of_sq_bound (F : (σ → ℝ) → ℝ) (hF : Continuous F)
    (B : ℝ) (hB : ∀ (y : σ → ℝ) i, (y i)^2 ≤ F y + B) (x : σ → ℝ) :
    ∃ y, IsMinOn F univ y ∧ F y ≤ F x := by
  let D := {z | F z ≤ F x}
  have hx : x ∈ D := by
    change F x ≤ F x
    exact le_rfl
  have hclosed : IsClosed D := isClosed_le hF continuous_const
  let R₀ := Real.sqrt (max 0 (F x + B))
  let K : Set (σ → ℝ) := Icc (fun _ => -R₀) (fun _ => R₀)
  have hK : IsCompact K := isCompact_Icc
  have hD : D ⊆ K := by
    intro z hz
    have hz' : F z ≤ F x := hz
    have h₁ (i) : (z i) ^ 2 ≤ R₀ ^ 2 := by
      rw [Real.sq_sqrt (le_max_left _ _)]
      exact (hB z i).trans ((show F z + B ≤ F x + B by linarith only [hz']).trans (le_max_right _ _))
    have h₂ (i) := abs_le.mpr (show -R₀ ≤ z i ∧ z i ≤ R₀ by
      have hzabs : |z i| ≤ R₀ := by
        have hn := Real.sqrt_nonneg (max 0 (F x + B))
        rw [← Real.sqrt_sq_eq_abs]
        exact (Real.sqrt_le_left hn).mpr (h₁ i)
      exact abs_le.mp hzabs)
    exact ⟨fun i => (abs_le.mp (h₂ i)).1, fun i => (abs_le.mp (h₂ i)).2⟩
  have hcomp : IsCompact D := hK.of_isClosed_subset hclosed hD
  obtain ⟨y, hy, hmin⟩ := hcomp.exists_isMinOn ⟨x, hx⟩ hF.continuousOn
  refine ⟨y, ?_, hmin hx⟩
  intro z _
  by_cases hz : z ∈ D
  · exact hmin hz
  · exact (hmin hx).trans (le_of_not_ge hz)

/-- A sub-cutoff trial yields a sub-cutoff stationary point of the inner
sextic perturbation, with the exact monic quintic stationary equations. -/
theorem exists_inner_stationary (p : MvPolynomial σ ℝ)
    (ε : ℝ) (hε : 0 < ε) (B : ℝ)
    (hB : ∀ y i, (y i)^2 ≤ MvPolynomial.eval y (powerPerturbation p 5 ε) + B)
    (x : σ → ℝ) (hx : MvPolynomial.eval x (powerPerturbation p 5 ε) < ε) :
    ∃ y, (∀ i, y i ^ 5 = MvPolynomial.eval y (C (-ε⁻¹) * pderiv i p)) ∧
      MvPolynomial.eval y (powerPerturbation p 5 ε) < ε := by
  obtain ⟨y, hmin, hy⟩ :=
    exists_isMin_of_sq_bound _ (continuous_polynomial_evaluation (powerPerturbation p 5 ε)) B hB x
  exact ⟨y, stationary_of_local_extremum p 5 hε.ne' y (.inl (hmin.isLocalMin Filter.univ_mem)),
    hy.trans_lt hx⟩

end Vienna15
