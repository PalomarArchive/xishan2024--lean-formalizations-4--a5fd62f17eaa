module

public import Vienna15.FormalInner

@[expose] public section

noncomputable section
open Matrix MvPolynomial
namespace Vienna15
variable {m n : ℕ} (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) (ε : ℝ)

theorem specialize_twoWeights {σ R : Type*} [CommRing R] (φ : R →+* ℝ)
    (t : R) (F : MvPolynomial σ R) (ε : ℝ) (G : MvPolynomial σ ℝ)
    (ht : φ t = ε) (hF : MvPolynomial.map φ F = G) :
    (twoWeights t F).map (MvPolynomial.map φ) = innerWeights 1 ε G := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [twoWeights, innerWeights, ht, hF]

theorem specialize_quintic {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (tail : σ → MvPolynomial σ R) (t : R) (φ : R →+* ℝ)
    (hd : ∀ i, (tail i).totalDegree ≤ 3)
    (F : MvPolynomial σ R) (hdeg : F.totalDegree ≤ 6)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4)
    (e : ℝ) (he : e ≠ 0) (heq : φ t = e)
    (hta : specializedTail tail t φ = innerQuinticTail p e)
    (hF : MvPolynomial.map φ F = powerPerturbation p 5 e) :
    (clearedHermite 5 tail t (6 * Fintype.card σ + 3) (twoWeights t F)).map φ =
      e ^ (6 * Fintype.card σ + 3) • innerHermiteForm p e
        (stationaryBasis 5 _ (innerQuinticTail_degree p hp e)) :=
  cleared_quintic_specialization tail t φ hd _ (twoWeights_degree t F hdeg) p hp e he
    heq hta (specialize_twoWeights φ t F e _ heq hF)

theorem specialize_at_objective (φ : EpsilonRing m n →+* ℝ) (F : InnerRing m n) (hd : F.totalDegree ≤ 6)
    (he : ε ≠ 0) (heq : φ Polynomial.X = ε)
    (ht : specializedTail (R := EpsilonRing m n) (formalTail m n) Polynomial.X φ =
      innerQuinticTail (concreteInnerPolynomial s (unpackWitness z)) ε)
    (hev : MvPolynomial.map φ F =
      powerPerturbation (concreteInnerPolynomial s (unpackWitness z)) 5 ε) :
    (clearedHermite (R := EpsilonRing m n) 5 (formalTail m n) Polynomial.X (innerL m n)
      (twoWeights (R := EpsilonRing m n) Polynomial.X F)).map φ =
        innerMatrix s (unpackWitness z) ε := by
  have h := specialize_quintic (R := EpsilonRing m n) (σ := ProductCoordinate m n)
    (formalTail m n) (Polynomial.X : EpsilonRing m n)
    φ formalTail_degree F hd
    (concreteInnerPolynomial s (unpackWitness z)) (degree_concreteInnerPolynomial s (unpackWitness z))
    ε he heq ht hev
  unfold innerL innerMatrix innerBasis
  exact h

/-- Specialization retains the actual quintic quotient and the scale ε^L. -/
theorem eval_formalH (he : ε ≠ 0) :
    (formalH m n).map (evalInner s z ε) = innerMatrix s (unpackWitness z) ε := by
  unfold formalH formalWeights
  exact specialize_at_objective s z ε (evalInner s z ε) (formalSextic m n) (formalSextic_degree m n) he
    (evalInner_X s z ε) (eval_formalTail s z ε) (eval_formalSextic s z ε)

theorem inner_charpoly_specialization (he : ε ≠ 0) (i : ℕ) :
    (innerMatrix s (unpackWitness z) ε).charpoly.coeff i =
      Polynomial.eval₂ (evalWitness s z) ε ((formalH m n).charpoly.coeff i) := by
  rw [← eval_formalH s z ε he, Matrix.charpoly_map (formalH m n) (evalInner s z ε), Polynomial.coeff_map]
  rfl

end Vienna15
