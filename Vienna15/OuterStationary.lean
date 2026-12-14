module

public import Vienna15.StationaryCalculus
public import Vienna15.OuterSampling
public import Mathlib.Algebra.Order.Ring.Basic

@[expose] public section

noncomputable section

open MvPolynomial Set

namespace Vienna15

variable {σ : Type*}

theorem continuous_polynomial_evaluation (p : MvPolynomial σ ℝ) :
    Continuous (fun x : σ → ℝ => MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa only [MvPolynomial.eval_C] using (continuous_const : Continuous fun _ : σ → ℝ => a)
  | add p q hp hq =>
    apply (hp.add hq).congr
    intro x
    exact (map_add (MvPolynomial.eval x) p q).symm
  | mul_X p i hp =>
    apply (hp.mul (continuous_apply i)).congr
    intro x
    rw [map_mul, MvPolynomial.eval_X]
    rfl

variable [Fintype σ] [DecidableEq σ]

/-- A strictly positive polynomial vanishing on the boundary of an open,
relatively compact component has a stationary sample after adding the prescribed
small negative even-power term. -/
theorem exists_outer_stationary
    (D : MvPolynomial σ ℝ) (q : ℕ) (hq : Even (q + 1))
    {C₀ : Set (σ → ℝ)} (hC : IsOpen C₀) (hcomp : IsCompact (closure C₀))
    (hzero : ∀ x ∈ frontier C₀, MvPolynomial.eval x D = 0)
    {x : σ → ℝ} (hx : x ∈ C₀) (hDx : 0 < MvPolynomial.eval x D) :
    ∃ δ > (0 : ℝ), ∀ η : ℝ, 0 < η → η < δ →
      ∃ y ∈ C₀, ∀ i, y i ^ q = MvPolynomial.eval y (C η⁻¹ * pderiv i D) := by
  let F := fun x : σ → ℝ => MvPolynomial.eval x D
  let G := fun x : σ → ℝ => (∑ j : σ, x j ^ (q + 1)) / ((q : ℝ) + 1)
  have hF : Continuous F := continuous_polynomial_evaluation D
  have hG : Continuous G := by
    apply Continuous.div_const
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).pow _)
  have hG0 (x) : 0 ≤ G x := div_nonneg (Finset.sum_nonneg fun _ _ => hq.pow_nonneg _) (by positivity)
  obtain ⟨δ, hd, hδ⟩ := exists_interior_perturbed_max hC hcomp hF hG hzero hG0 hx hDx
  refine ⟨δ, hd, ?_⟩
  intro η hη hηδ
  obtain ⟨y, hy, hmax⟩ := hδ η hη hηδ
  refine ⟨y, hy, ?_⟩
  have hlocal : IsLocalMax (fun z => F z - η * G z) y :=
    hmax.isLocalMax (Filter.mem_of_superset (hC.mem_nhds hy) subset_closure)
  have he (z : σ → ℝ) : MvPolynomial.eval z (powerPerturbation D q (-η)) = F z - η * G z := by
    rw [powerPerturbation, map_add, map_mul, MvPolynomial.eval_C, map_sum]
    simp only [map_pow, MvPolynomial.eval_X]
    unfold F G
    ring
  have hm : IsLocalMax (fun z => MvPolynomial.eval z (powerPerturbation D q (-η))) y := by
    simpa only [he] using hlocal
  have hs := stationary_of_local_extremum D q (neg_ne_zero.mpr hη.ne') y (.inr hm)
  simpa only [inv_neg, neg_neg] using hs

end Vienna15
