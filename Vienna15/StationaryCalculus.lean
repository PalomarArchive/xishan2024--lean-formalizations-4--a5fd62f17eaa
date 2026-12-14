module

public import Vienna15.StationaryPoints
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

open MvPolynomial

namespace Vienna15

variable {σ : Type*} [DecidableEq σ]

def coordinateLine (i : σ) (x : σ → ℝ) (t : ℝ) : σ → ℝ :=
  fun j => x j + if j = i then t else 0

@[simp]
theorem coordinateLine_zero (i : σ) (x : σ → ℝ) : coordinateLine i x 0 = x := by
  funext j
  by_cases h : j = i <;> simp [coordinateLine, h]

theorem continuous_coordinateLine (i : σ) (x : σ → ℝ) :
    Continuous (coordinateLine i x) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · apply (continuous_const.add continuous_id : Continuous ((fun _ : ℝ => x j) + id)).congr
    intro s
    change x j + s = coordinateLine i x s j
    simp [coordinateLine, h]
  · simpa [coordinateLine, h] using (continuous_const : Continuous fun _ : ℝ => x j)

theorem hasDerivAt_eval_line (i : σ) (x : σ → ℝ) (p : MvPolynomial σ ℝ) (t : ℝ) :
    HasDerivAt (fun s => MvPolynomial.eval (coordinateLine i x s) p)
      (MvPolynomial.eval (coordinateLine i x t) (pderiv i p)) t := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa only [MvPolynomial.eval_C, MvPolynomial.pderiv_C, map_zero] using hasDerivAt_const t a
  | add p q hp hq =>
    simp only [map_add]
    apply (hp.add hq).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ => rfl)
  | mul_X p j hp =>
    have hj : HasDerivAt (fun s => coordinateLine i x s j)
        (if j = i then 1 else 0) t := by
      by_cases h : j = i
      · simpa [coordinateLine, h] using (hasDerivAt_id t).const_add (x j)
      · simpa [coordinateLine, h] using hasDerivAt_const t (x j)
    have he : MvPolynomial.eval (coordinateLine i x t) (pderiv i (X j : MvPolynomial σ ℝ)) =
        (if j = i then 1 else 0) := by
      by_cases h : j = i
      · subst j
        simp
      · simp [pderiv_X_of_ne h, h]
    simp only [MvPolynomial.pderiv_mul, map_mul, map_add, MvPolynomial.eval_X, he]
    apply (hp.mul hj).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun _ => rfl)

theorem partial_zero_of_isLocalMin (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (hx : IsLocalMin (fun y => MvPolynomial.eval y p) x) (i : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i p) = 0 := by
  have hm : IsLocalMin (fun t => MvPolynomial.eval (coordinateLine i x t) p) 0 := by
    have hh : IsLocalMin (fun y => MvPolynomial.eval y p) (coordinateLine i x 0) := by simpa using hx
    exact hh.comp_continuous (continuous_coordinateLine i x).continuousAt
  have hd := (hasDerivAt_eval_line i x p 0).deriv
  rw [hm.deriv_eq_zero, coordinateLine_zero] at hd
  exact hd.symm

theorem partial_zero_of_isLocalMax (p : MvPolynomial σ ℝ) (x : σ → ℝ)
    (hx : IsLocalMax (fun y => MvPolynomial.eval y p) x) (i : σ) :
    MvPolynomial.eval x (MvPolynomial.pderiv i p) = 0 := by
  have hm : IsLocalMax (fun t => MvPolynomial.eval (coordinateLine i x t) p) 0 := by
    have hh : IsLocalMax (fun y => MvPolynomial.eval y p) (coordinateLine i x 0) := by simpa using hx
    exact hh.comp_continuous (continuous_coordinateLine i x).continuousAt
  have hd := (hasDerivAt_eval_line i x p 0).deriv
  rw [hm.deriv_eq_zero, coordinateLine_zero] at hd
  exact hd.symm


variable [Fintype σ]

def powerPerturbation (p : MvPolynomial σ ℝ) (q : ℕ) (η : ℝ) : MvPolynomial σ ℝ :=
  p + C (η / ((q : ℝ) + 1)) * ∑ j : σ, X j ^ (q + 1)

theorem pderiv_powerPerturbation (p : MvPolynomial σ ℝ) (q : ℕ) (η : ℝ) (i : σ) :
    pderiv i (powerPerturbation p q η) = pderiv i p + C η * X i ^ q := by
  rw [powerPerturbation, map_add, pderiv_C_mul, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, Nat.add_sub_cancel, pderiv_X_self, mul_one, ← map_natCast (C : ℝ →+* MvPolynomial σ ℝ), ← mul_assoc, ← map_mul]
    congr 2
    push_cast
    field_simp
  · intro j _ hij
    rw [pderiv_pow, pderiv_X_of_ne hij, mul_zero]
  · simp

/-- Both extrema of the signed power perturbations give roots of the monic
stationary equations, with the same sign and normalizing coefficient. -/
theorem stationary_of_local_extremum (p : MvPolynomial σ ℝ) (q : ℕ) {η : ℝ} (hη : η ≠ 0)
    (x : σ → ℝ)
    (hx : IsLocalMin (fun y => MvPolynomial.eval y (powerPerturbation p q η)) x ∨
      IsLocalMax (fun y => MvPolynomial.eval y (powerPerturbation p q η)) x) :
    ∀ i, x i ^ q =
      MvPolynomial.eval x (C (-η⁻¹) * pderiv i p) := by
  intro i
  have h := hx.elim
    (fun e => partial_zero_of_isLocalMin _ x e i)
    (fun e => partial_zero_of_isLocalMax _ x e i)
  rw [pderiv_powerPerturbation, map_add, map_mul, MvPolynomial.eval_C, map_pow,
    MvPolynomial.eval_X] at h
  rw [map_mul, MvPolynomial.eval_C]
  field_simp
  linarith only [h]

end Vienna15
