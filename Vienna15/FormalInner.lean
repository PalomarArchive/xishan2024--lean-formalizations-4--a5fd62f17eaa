module

public import Vienna15.ObjectiveDegree

@[expose] public section

noncomputable section
open Matrix MvPolynomial
set_option maxHeartbeats 260000
namespace Vienna15

abbrev EpsilonRing (m n : ℕ) := Polynomial (WitnessRing m n)
abbrev InnerRing (m n : ℕ) := MvPolynomial (ProductCoordinate m n) (EpsilonRing m n)

variable {m n : ℕ}

def evalInner (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) (ε : ℝ) :
    EpsilonRing m n →+* ℝ := Polynomial.eval₂RingHom (evalWitness s z) ε

def formalTail (m n : ℕ) (i : ProductCoordinate m n) : InnerRing m n :=
  MvPolynomial.map Polynomial.C (-(pderiv i (rationalObjective m n)))

def formalSextic (m n : ℕ) : InnerRing m n :=
  MvPolynomial.map Polynomial.C (rationalObjective m n) +
    C (Polynomial.X * Polynomial.C (C (C (1/6 : ℚ)))) * ∑ i, X i ^ 6

def twoWeights {σ R : Type*} [CommRing R] (t : R) (p : MvPolynomial σ R) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial σ R) :=
  diagonal ![1, C t - p]

theorem twoWeights_degree {σ R : Type*} [CommRing R] (t : R) (p : MvPolynomial σ R)
    (hp : p.totalDegree ≤ 6) (i j : Fin 2) : (twoWeights t p i j).totalDegree ≤ 6 := by
  fin_cases i <;> fin_cases j <;> simp [twoWeights]
  exact (totalDegree_sub _ _).trans (max_le (by simp) hp)

def formalWeights (m n : ℕ) : Matrix (Fin 2) (Fin 2) (InnerRing m n) :=
  twoWeights (R := EpsilonRing m n) Polynomial.X (formalSextic m n)

def formalH (m n : ℕ) : Matrix (InnerIndex m n) (InnerIndex m n) (EpsilonRing m n) :=
  clearedHermite 5 (formalTail m n) Polynomial.X (innerL m n) (formalWeights m n)

theorem formalH_symm (m n : ℕ) : (formalH m n).IsSymm :=
  clearedHermite_symm _ _ _ _ _ (isSymm_diagonal _)

theorem formalTail_degree (i : ProductCoordinate m n) :
    (formalTail m n i).totalDegree ≤ 3 := by
  unfold formalTail
  refine (degree_map_le Polynomial.C (-(pderiv i (rationalObjective m n)))).trans ?_
  rw [totalDegree_neg]
  exact (totalDegree_pderiv_le _ _).trans (Nat.sub_le_sub_right (rationalObjective_degree m n).1 1)

theorem sumPowers_degree {R σ : Type*} [CommRing R] [Nontrivial R] [Fintype σ] (k : ℕ) :
    (∑ i : σ, (X i : MvPolynomial σ R) ^ k).totalDegree ≤ k :=
  mvDegree_sum _ _ fun i _ => (totalDegree_pow _ _).trans (by simp)

theorem formalSextic_degree (m n : ℕ) : (formalSextic m n).totalDegree ≤ 6 := by
  unfold formalSextic
  refine (totalDegree_add _ _).trans (max_le
    ((degree_map_le Polynomial.C (rationalObjective m n)).trans ((rationalObjective_degree m n).1.trans (by decide))) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact sumPowers_degree (R := EpsilonRing m n) (σ := ProductCoordinate m n) 6

theorem formalWeights_degree (m n : ℕ) (i j : Fin 2) :
    (formalWeights m n i j).totalDegree ≤ 6 := by
  exact twoWeights_degree (R := EpsilonRing m n) Polynomial.X _ (formalSextic_degree m n) i j

variable (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) (ε : ℝ)

@[simp] theorem evalInner_X : evalInner s z ε Polynomial.X = ε :=
  Polynomial.eval₂_X _ _

@[simp] theorem evalInner_C (p : WitnessRing m n) :
    evalInner s z ε (Polynomial.C p) = evalWitness s z p :=
  Polynomial.eval₂_C _ _

theorem evalInner_lift (p : ProductRing m n) :
    MvPolynomial.map (evalInner s z ε) (MvPolynomial.map Polynomial.C p) =
      MvPolynomial.map (evalWitness s z) p := by
  rw [MvPolynomial.map_map]
  have h : (evalInner s z ε).comp Polynomial.C = evalWitness s z :=
    RingHom.ext (fun r => evalInner_C s z ε r)
  rw [h]

theorem eval_formalTail : specializedTail (R := EpsilonRing m n) (formalTail m n) (Polynomial.X : EpsilonRing m n) (evalInner s z ε) =
    innerQuinticTail (concreteInnerPolynomial s (unpackWitness z)) ε := by
  funext i
  simp only [specializedTail, formalTail, innerQuinticTail, evalInner_X, evalInner_lift,
    map_neg, ← pderiv_map, map_rationalObjective, neg_mul, mul_neg]

theorem eval_formalSextic :
    MvPolynomial.map (evalInner s z ε) (formalSextic m n) =
      powerPerturbation (concreteInnerPolynomial s (unpackWitness z)) 5 ε := by
  simp only [formalSextic, map_add, evalInner_lift, map_rationalObjective, map_mul,
    MvPolynomial.map_C, evalInner_X, evalInner_C, map_sum, map_pow, MvPolynomial.map_X,
    powerPerturbation]
  norm_num [evalWitness, evalLambda, div_eq_mul_inv]

theorem eval_formalWeights :
    (formalWeights m n).map (MvPolynomial.map (evalInner s z ε)) =
    innerWeights 1 ε (powerPerturbation (concreteInnerPolynomial s (unpackWitness z)) 5 ε) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [formalWeights, twoWeights, innerWeights, eval_formalSextic]

def quotientHermite {σ ι : Type*} [Fintype σ] (q : ℕ) (tail : σ → MvPolynomial σ ℝ)
    (hd : ∀ i, (tail i).totalDegree < q) (B : Matrix ι ι (MvPolynomial σ ℝ)) :=
  weightedHermite (stationaryBasis q tail hd) (B.map (Ideal.Quotient.mk (stationaryIdeal q tail)))

theorem quotientHermite_congr {σ ι : Type*} [Fintype σ] {q : ℕ}
    {a b : σ → MvPolynomial σ ℝ} {ha : ∀ i, (a i).totalDegree < q}
    {hb : ∀ i, (b i).totalDegree < q} {A B : Matrix ι ι (MvPolynomial σ ℝ)}
    (h : a = b) (he : A = B) :
    quotientHermite q a ha A = quotientHermite q b hb B := by
  subst b B
  rfl

theorem eval_cleared_as {σ R ι : Type*} [Fintype σ] [CommRing R] (q : ℕ)
    (tail : σ → MvPolynomial σ R) (t : R) (k : ℕ) (φ : R →+* ℝ)
    (hd : ∀ i, (tail i).totalDegree < q) (ht : φ t ≠ 0) (r : ℕ)
    (hs : ∀ i, (tail i).totalDegree + r ≤ q)
    (B : Matrix ι ι (MvPolynomial σ R))
    (hb : ∀ i j, 3 * ((q-1)*Fintype.card σ) + (B i j).totalDegree < q + k*r)
    (a : σ → MvPolynomial σ ℝ) (ha : ∀ i, (a i).totalDegree < q)
    (A : Matrix ι ι (MvPolynomial σ ℝ)) (e : ℝ)
    (he : φ t = e) (hta : specializedTail tail t φ = a)
    (hB : B.map (MvPolynomial.map φ) = A) :
    (clearedHermite q tail t k B).map φ = e ^ k • quotientHermite q a ha A := by
  rw [eval_clearedHermite q tail t k φ hd ht r hs B hb, he]
  exact congrArg (fun M : Matrix ((σ → Fin q) × ι) ((σ → Fin q) × ι) ℝ => e ^ k • M)
    (quotientHermite_congr (ha := specializedTail_degree q tail t φ hd) (hb := ha) hta hB)

theorem cleared_quintic_specialization {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (tail : σ → MvPolynomial σ R) (t : R) (φ : R →+* ℝ)
    (hd : ∀ i, (tail i).totalDegree ≤ 3)
    (B : Matrix (Fin 2) (Fin 2) (MvPolynomial σ R))
    (hb : ∀ i j, (B i j).totalDegree ≤ 6)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4)
    (e : ℝ) (he : e ≠ 0) (heq : φ t = e)
    (hta : specializedTail tail t φ = innerQuinticTail p e)
    (hB : B.map (MvPolynomial.map φ) = innerWeights 1 e (powerPerturbation p 5 e)) :
    (clearedHermite 5 tail t (6 * Fintype.card σ + 3) B).map φ =
      e ^ (6 * Fintype.card σ + 3) • innerHermiteForm p e
        (stationaryBasis 5 _ (innerQuinticTail_degree p hp e)) := by
  have h (i j : Fin 2) : 3 * ((5-1)*Fintype.card σ) + (B i j).totalDegree <
      5 + (6*Fintype.card σ+3)*2 := by
    have := hb i j
    omega
  exact eval_cleared_as 5 tail t _ φ (fun i => (hd i).trans_lt (by decide))
    (heq.trans_ne he) 2 (fun i => Nat.add_le_add_right (hd i) 2) B h _
    (innerQuinticTail_degree p hp e) _ e heq hta hB

def coefficientG (m n i j : ℕ) : WitnessRing m n :=
  ((formalH m n).charpoly.coeff i).coeff j

end Vienna15
