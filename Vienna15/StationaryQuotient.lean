module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Finiteness.Basic

@[expose] public section

noncomputable section

open MvPolynomial

namespace Vienna15

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The ideal of a stationary system written in monic pure-power form. -/
def stationaryIdeal (q : ℕ) (tail : σ → MvPolynomial σ R) :
    Ideal (MvPolynomial σ R) :=
  Ideal.span (Set.range (fun i => X i ^ q - tail i))

-- Both stationary quotients use the same reduction rule.
omit [Fintype σ] in
theorem stationary_relation (q : ℕ) (tail : σ → MvPolynomial σ R) (i : σ) :
    Ideal.Quotient.mk (stationaryIdeal q tail) (X i ^ q) =
      Ideal.Quotient.mk (stationaryIdeal q tail) (tail i) := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)

def expDegree (u : σ →₀ ℕ) : ℕ := ∑ i, u i

theorem expDegree_add (u v : σ →₀ ℕ) :
    expDegree (u + v) = expDegree u + expDegree v := by
  classical
  simp only [expDegree, Finsupp.add_apply, Finset.sum_add_distrib]

theorem expDegree_single (i : σ) (q : ℕ) :
    expDegree (Finsupp.single i q) = q := by
  classical
  simp [expDegree, Finsupp.single_apply]

theorem expDegree_le {p : MvPolynomial σ R} {u : σ →₀ ℕ}
    (hu : u ∈ p.support) : expDegree u ≤ p.totalDegree := by
  simpa [expDegree, Finsupp.sum_fintype] using MvPolynomial.le_totalDegree hu

def reducedMonomials (q : ℕ) (tail : σ → MvPolynomial σ R) :
    Set ((MvPolynomial σ R) ⧸ stationaryIdeal q tail) :=
  {z | ∃ u : σ →₀ ℕ, (∀ i, u i < q) ∧
    z = Ideal.Quotient.mk (stationaryIdeal q tail) (monomial u 1)}

/-- Strict total-degree descent makes the bounded monomials span the quotient. -/
theorem stationary_span (q : ℕ) (tail : σ → MvPolynomial σ R)
    (hdeg : ∀ i, (tail i).totalDegree < q) :
    Submodule.span R (reducedMonomials q tail) = ⊤ := by
  classical
  let I := stationaryIdeal q tail
  let S := Submodule.span R (reducedMonomials q tail)
  let f := Ideal.Quotient.mkₐ R I
  have hmono : ∀ u : σ →₀ ℕ, ∀ c : R, f (monomial u c) ∈ S := by
    intro u
    refine (measure expDegree).wf.induction (C := fun z => ∀ c : R, f (monomial z c) ∈ S) u ?_
    intro u ih c
    by_cases hu : ∀ i, u i < q
    · have hbase : f (monomial u 1) ∈ S :=
        Submodule.subset_span ⟨u, hu, rfl⟩
      have he : f (monomial u c) = c • f (monomial u 1) := by
        calc
          f (monomial u c) = f (C c * monomial u 1) := by rw [C_mul_monomial, mul_one]
          _ = c • f (monomial u 1) := by
            rw [map_mul]
            exact (congrArg (fun x => x * f (monomial u 1)) (f.commutes c)).trans (Algebra.smul_def c _).symm
      exact he ▸ S.smul_mem c hbase
    · push Not at hu
      obtain ⟨i, hi⟩ := hu
      let v := u - Finsupp.single i q
      have hle : Finsupp.single i q ≤ u := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa using hi
        · simp [hj]
      have huv : v + Finsupp.single i q = u := tsub_add_cancel_of_le hle
      have huDeg : expDegree u = expDegree v + q := by
        rw [← huv, expDegree_add, expDegree_single]
      have hre : f (monomial u c) = f (monomial v c * tail i) := by
        rw [← huv, monomial_add_single, map_mul, map_mul]
        congr 1
        exact stationary_relation q tail i
      rw [hre, (tail i).as_sum, Finset.mul_sum, map_sum]
      apply S.sum_mem
      intro w hw
      rw [monomial_mul_monomial]
      apply ih (v + w) _ (c * (tail i).coeff w)
      change expDegree (v + w) < expDegree u
      rw [expDegree_add, huDeg]
      exact Nat.add_lt_add_left ((expDegree_le hw).trans_lt (hdeg i)) _
  apply top_unique
  intro z hz
  clear hz
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mkₐ_surjective R I z
  induction p using MvPolynomial.induction_on' with
  | monomial u c => exact hmono u c
  | add p p' hp hp' => simpa only [map_add] using S.add_mem hp hp'


/-- The finite parameter set of bounded exponent vectors indexes the spanning family. -/
theorem reducedMonomials_finite (q : ℕ) (tail : σ → MvPolynomial σ R) :
    (reducedMonomials q tail).Finite := by
  classical
  let g : (σ → Fin q) → (MvPolynomial σ R) ⧸ stationaryIdeal q tail := fun v =>
    Ideal.Quotient.mk (stationaryIdeal q tail)
      (monomial (Finsupp.equivFunOnFinite.symm fun i => (v i).val) 1)
  refine (Set.finite_range g).subset ?_
  rintro z ⟨u, hu, rfl⟩
  refine ⟨fun i => ⟨u i, hu i⟩, ?_⟩
  have he : Finsupp.equivFunOnFinite.symm (fun i => u i) = u :=
    Finsupp.equivFunOnFinite.symm_apply_apply u
  simp only [g, he]

theorem stationary_finite (q : ℕ) (tail : σ → MvPolynomial σ R)
    (hdeg : ∀ i, (tail i).totalDegree < q) :
    Module.Finite R ((MvPolynomial σ R) ⧸ stationaryIdeal q tail) := by
  rw [Module.finite_def, ← stationary_span q tail hdeg]
  exact Submodule.fg_span (reducedMonomials_finite q tail)

omit [Fintype σ] in
theorem stationaryIdeal_le_ker_eval_iff (q : ℕ) (tail : σ → MvPolynomial σ R)
    (x : σ → R) :
    stationaryIdeal q tail ≤ RingHom.ker (MvPolynomial.eval x) ↔
      ∀ i, x i ^ q = MvPolynomial.eval x (tail i) := by
  rw [stationaryIdeal, Ideal.span_le]
  constructor
  · intro h i
    have he := RingHom.mem_ker.mp (h ⟨i, rfl⟩)
    simpa only [map_sub, map_pow, MvPolynomial.eval_X, sub_eq_zero] using he
  · rintro h _ ⟨i, rfl⟩
    apply RingHom.mem_ker.mpr
    simp only [map_sub, map_pow, MvPolynomial.eval_X, sub_eq_zero]
    exact h i


theorem totalDegree_pderiv_le (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  rw [MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro u hu
  have hn := MvPolynomial.mem_support_iff.mp hu
  rw [MvPolynomial.coeff_pderiv] at hn
  have hs : u + Finsupp.single i 1 ∈ p.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have h := expDegree_le hs
  rw [expDegree_add, expDegree_single] at h
  have he : expDegree u = u.sum (fun _ e => e) := by
    simp [expDegree, Finsupp.sum_fintype]
  rw [← he]
  omega

/-- The stationary equation of a power-perturbed polynomial, in monic form.
Use q = 5 and a = -ε⁻¹ for the inner quotient, and q = 4D+3 and a = η⁻¹ for the outer. -/
def perturbedStationaryIdeal (q : ℕ) (a : R) (p : MvPolynomial σ R) :
    Ideal (MvPolynomial σ R) :=
  stationaryIdeal q (fun i => C a * pderiv i p)

theorem perturbed_stationary_finite (q : ℕ) (a : R) (p : MvPolynomial σ R)
    (hdeg : p.totalDegree - 1 < q) :
    Module.Finite R ((MvPolynomial σ R) ⧸ perturbedStationaryIdeal q a p) := by
  apply stationary_finite
  intro i
  apply lt_of_le_of_lt _ hdeg
  calc
    (C a * pderiv i p).totalDegree ≤ (C a : MvPolynomial σ R).totalDegree +
        (pderiv i p).totalDegree := MvPolynomial.totalDegree_mul _ _
    _ ≤ p.totalDegree - 1 := by simpa using totalDegree_pderiv_le i p


theorem inner_stationary_finite (ε : ℝ) (p : MvPolynomial σ ℝ)
    (hp : p.totalDegree ≤ 4) :
    Module.Finite ℝ ((MvPolynomial σ ℝ) ⧸ perturbedStationaryIdeal 5 (-ε⁻¹) p) :=
  perturbed_stationary_finite 5 _ p (by omega)

theorem outer_stationary_finite (η : ℝ) (D : ℕ) (p : MvPolynomial σ ℝ)
    (hp : p.totalDegree ≤ 4 * D + 2) :
    Module.Finite ℝ ((MvPolynomial σ ℝ) ⧸ perturbedStationaryIdeal (4 * D + 3) η⁻¹ p) :=
  perturbed_stationary_finite (4 * D + 3) _ p (by omega)

end Vienna15
