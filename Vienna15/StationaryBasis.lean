module

public import Vienna15.StationaryQuotient
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

@[expose] public section

noncomputable section
open MvPolynomial
namespace Vienna15

variable {σ R : Type*} [Fintype σ] [CommRing R]

def boxExponent {q : ℕ} (a : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

@[simp] theorem boxExponent_apply {q : ℕ} (a : σ → Fin q) (i : σ) :
    boxExponent a i = (a i).val := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun i => (a i).val)) i

theorem boxExponent_injective (q : ℕ) :
    Function.Injective (boxExponent : (σ → Fin q) → σ →₀ ℕ) := by
  intro a b h
  ext i
  simpa using DFunLike.congr_fun h i

variable (q : ℕ) (tail : σ → MvPolynomial σ R) (hd : ∀ i, (tail i).totalDegree < q)

private theorem step_lt (u : σ →₀ ℕ) (i : σ) (hi : q ≤ u i)
    (w : ↥(tail i).support) (h : (tail i).totalDegree < q) :
    expDegree (u - Finsupp.single i q + w.val) < expDegree u := by
  have he := congrArg expDegree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rw [expDegree_add, expDegree_single] at he
  rw [expDegree_add]
  exact (Nat.add_lt_add_left ((expDegree_le w.property).trans_lt h) _).trans_eq he

open Classical in
/-- Reduction of one monomial, tested against prescribed values on the box. -/
def reduceMonomial (hd : ∀ i, (tail i).totalDegree < q) (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ) : R :=
  if h : ∃ i, q ≤ u i then
    ∑ w ∈ (tail h.choose).support.attach,
      (tail h.choose).coeff w.val *
        reduceMonomial hd f (u - Finsupp.single h.choose q + w.val)
  else f u
termination_by expDegree u
decreasing_by exact step_lt q tail u h.choose h.choose_spec w (hd h.choose)

theorem reduceMonomial_box (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ) (hu : ∀ i, u i < q) :
    reduceMonomial q tail hd f u = f u := by
  rw [reduceMonomial, dite_eq_right (show ¬ ∃ i, q ≤ u i from by simpa using hu)]

private def reductionStep (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ) (i : σ) : R :=
  ∑ w ∈ (tail i).support, (tail i).coeff w * f (u - Finsupp.single i q + w)

private theorem overlap (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ)
    (ih : ∀ v, expDegree v < expDegree u → ∀ j, q ≤ v j → f v = reductionStep q tail f v j)
    (i j : σ) (hi : q ≤ u i) (hj : q ≤ u j) (hne : i ≠ j)
    (h : (tail i).totalDegree < q) :
    reductionStep q tail f u i =
      ∑ w ∈ (tail i).support, ∑ t ∈ (tail j).support,
        (tail i).coeff w * ((tail j).coeff t *
          f (u - Finsupp.single i q - Finsupp.single j q + w + t)) := by
  classical
  apply Finset.sum_congr rfl
  intro w hw
  have hj' : Finsupp.single j q ≤ u - Finsupp.single i q := by
    rw [Finsupp.single_le_iff]
    simpa [Finsupp.single_apply, hne] using hj
  have hx := ih _ (step_lt q tail u i hi ⟨w,hw⟩ h) j
    (Finsupp.single_le_iff.mp (hj'.trans (le_add_of_nonneg_right (show (0 : σ →₀ ℕ) ≤ w from zero_le))))
  dsimp only at hx
  rw [hx, reductionStep, Finset.mul_sum]
  simp only [add_comm (u - Finsupp.single i q) w, add_tsub_assoc_of_le hj', add_comm w (u - Finsupp.single i q - Finsupp.single j q)]

/-- Pairwise disjoint leading powers give the same reduction for every
eligible variable, including when the lower terms involve other variables. -/
theorem reduceMonomial_step (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ) (i : σ) (hi : q ≤ u i) :
    reduceMonomial q tail hd f u =
      ∑ w ∈ (tail i).support, (tail i).coeff w *
        reduceMonomial q tail hd f (u - Finsupp.single i q + w) := by
  classical
  revert i
  refine (measure expDegree).wf.induction (C := fun v => ∀ j, q ≤ v j →
    reduceMonomial q tail hd f v = reductionStep q tail (reduceMonomial q tail hd f) v j) u ?_
  intro u ih i hi
  have h : ∃ j, q ≤ u j := ⟨i, hi⟩
  let j := h.choose
  have hj : q ≤ u j := h.choose_spec
  let F := reduceMonomial q tail hd f
  change F u = reductionStep q tail F u i
  have hstep : F u = reductionStep q tail F u j := by
    unfold F
    rw [reduceMonomial, dite_eq_left h]
    exact Finset.sum_attach _ (fun w => (tail j).coeff w *
      reduceMonomial q tail hd f (u - Finsupp.single j q + w))
  rw [hstep]
  by_cases he : j = i
  · rw [he]
  rw [overlap q tail F u ih j i hj hi he (hd j),
      overlap q tail F u ih i j hi hj (Ne.symm he) (hd i), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro t _
  rw [tsub_right_comm, add_right_comm, mul_left_comm]

/-- Linear extension of monomial reduction to arbitrary polynomials. -/
def normalFunctional (hd : ∀ i, (tail i).totalDegree < q) (f : (σ →₀ ℕ) → R) :
    MvPolynomial σ R →ₗ[R] R :=
  Finsupp.linearCombination R (reduceMonomial q tail hd f) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

theorem normalFunctional_monomial (f : (σ →₀ ℕ) → R) (u : σ →₀ ℕ) (c : R) :
    normalFunctional q tail hd f (monomial u c) = c * reduceMonomial q tail hd f u :=
  Finsupp.linearCombination_single R (v := reduceMonomial q tail hd f) c u

theorem normalFunctional_mul (f : (σ →₀ ℕ) → R) (p : MvPolynomial σ R) (i : σ) :
    normalFunctional q tail hd f (p * X i ^ q) =
      normalFunctional q tail hd f (p * tail i) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p r hp hr => rw [add_mul, add_mul, map_add, map_add, hp, hr]
  | monomial u c =>
    rw [← monomial_add_single, normalFunctional_monomial,
        reduceMonomial_step q tail hd f _ i (by simp), add_tsub_cancel_right, Finset.mul_sum]
    conv_rhs => rw [(tail i).as_sum, Finset.mul_sum, map_sum]
    apply Finset.sum_congr rfl
    intro w _
    rw [monomial_mul_monomial, normalFunctional_monomial, mul_assoc]

theorem normalFunctional_vanishes (f : (σ →₀ ℕ) → R) {p : MvPolynomial σ R}
    (hp : p ∈ stationaryIdeal q tail) : normalFunctional q tail hd f p = 0 := by
  have h : ∀ a, normalFunctional q tail hd f (a * p) = 0 := by
    unfold stationaryIdeal at hp
    induction hp using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i,rfl⟩ := hx
      intro a
      rw [mul_sub, map_sub, normalFunctional_mul, sub_self]
    | zero => simp
    | add _ _ _ _ hx hy =>
      intro a
      rw [mul_add, map_add, hx, hy, add_zero]
    | smul r x _ hx =>
      intro a
      rw [smul_eq_mul, ← mul_assoc]
      exact hx _
  simpa using h 1

def stationaryMonomial (a : σ → Fin q) : MvPolynomial σ R ⧸ stationaryIdeal q tail :=
  Ideal.Quotient.mk (stationaryIdeal q tail) (monomial (boxExponent a) 1)

include hd in
theorem stationary_linearIndependent :
    LinearIndependent R (stationaryMonomial q tail) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro g hg a
  let p : MvPolynomial σ R := ∑ b, g b • monomial (boxExponent b) 1
  have hp : p ∈ stationaryIdeal q tail := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ R (stationaryIdeal q tail) p = 0
    simpa only [p, map_sum, map_smul, Ideal.Quotient.mkₐ_eq_mk, stationaryMonomial] using hg
  let f := fun u => if u = boxExponent a then (1 : R) else 0
  have hh := normalFunctional_vanishes q tail hd f hp
  have he (b : σ → Fin q) : reduceMonomial q tail hd f (boxExponent b) =
      if b = a then 1 else 0 := by
    rw [reduceMonomial_box _ _ _ _ _ (by intro i; rw [boxExponent_apply]; exact (b i).isLt)]
    simp only [f, (boxExponent_injective q).eq_iff]
  simpa [p, map_smul, normalFunctional_monomial, he] using hh

/-- The pure powers cut out a free quotient of rank q to the number of variables. -/
def stationaryBasis (hd : ∀ i, (tail i).totalDegree < q) :
    Module.Basis (σ → Fin q) R (MvPolynomial σ R ⧸ stationaryIdeal q tail) := by
  classical
  refine Module.Basis.mk (stationary_linearIndependent q tail hd) ?_
  rw [← stationary_span q tail hd]
  apply Submodule.span_mono
  rintro _ ⟨u, hu, rfl⟩
  let a := fun i => (⟨u i, hu i⟩ : Fin q)
  have he : boxExponent a = u := by ext i; simp [a]
  exact ⟨a, by rw [stationaryMonomial, he]⟩

theorem stationaryBasis_apply (a : σ → Fin q) :
    stationaryBasis q tail hd a = stationaryMonomial q tail a :=
  Module.Basis.mk_apply _ _ _

end Vienna15
