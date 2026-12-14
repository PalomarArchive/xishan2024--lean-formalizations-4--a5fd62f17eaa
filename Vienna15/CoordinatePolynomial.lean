module

public import Vienna15.OpenWitness
public import Vienna15.Witness
public import Vienna15.StationaryQuotient
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

noncomputable section

open MvPolynomial Matrix

namespace Vienna15

variable {σ : Type*}

/-- Take the real part coefficientwise, keeping the underlying variables real. -/
def realPartPolynomial (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  ∑ u ∈ p.support, monomial u (p.coeff u).re

theorem eval_realPartPolynomial (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (realPartPolynomial p) =
      (MvPolynomial.eval (fun i => (x i : ℂ)) p).re := by
  conv_rhs => rw [p.as_sum]
  simp only [realPartPolynomial, map_sum, Complex.re_sum, MvPolynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro u _
  have hprod :
      u.prod (fun i k => (x i : ℂ) ^ k) = ((u.prod (fun i k => x i ^ k) : ℝ) : ℂ) := by
    simp only [Finsupp.prod, Complex.ofReal_prod]
    simp only [Complex.ofReal_pow]
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

def complexCoordinate (r i : σ) : MvPolynomial σ ℂ :=
  X r + C Complex.I * X i

@[simp]
theorem eval_complexCoordinate (x : σ → ℝ) (r i : σ) :
    MvPolynomial.eval (fun j => (x j : ℂ)) (complexCoordinate r i) =
      (x r : ℂ) + Complex.I * (x i : ℂ) := by
  simp [complexCoordinate]

def conjugatePolynomial (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ) p

@[simp]
theorem eval_conjugatePolynomial (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (fun i => (x i : ℂ)) (conjugatePolynomial p) =
      star (MvPolynomial.eval (fun i => (x i : ℂ)) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [conjugatePolynomial]
  | add p q hp hq => simp [conjugatePolynomial] at *; simp [hp, hq]
  | mul_X p j hp => simp [conjugatePolynomial] at *; simp [hp]


section Witness

variable {m n : ℕ}

abbrev PolynomialOperator (σ : Type*) (m n : ℕ) :=
  Matrix (LocalPair m n) (LocalPair m n) (MvPolynomial σ ℂ)

def polynomialAdjoint (Z : PolynomialOperator σ m n) : PolynomialOperator σ m n :=
  Matrix.of fun i j => conjugatePolynomial (Z j i)

def polynomialProductProjector (a : Fin m → MvPolynomial σ ℂ)
    (b : Fin n → MvPolynomial σ ℂ) : PolynomialOperator σ m n :=
  Matrix.of fun i j => (a i.1 * b i.2) * conjugatePolynomial (a j.1 * b j.2)

def evalComplexAtReal (x : σ → ℝ) : MvPolynomial σ ℂ →+* ℂ :=
  MvPolynomial.eval (fun j => (x j : ℂ))

theorem eval_polynomialAdjoint (x : σ → ℝ) (Z : PolynomialOperator σ m n) :
    (polynomialAdjoint Z).map (evalComplexAtReal x) = (Z.map (evalComplexAtReal x))ᴴ := by
  ext i j
  exact eval_conjugatePolynomial (Z j i) x

theorem eval_polynomialProductProjector (x : σ → ℝ) (a : Fin m → MvPolynomial σ ℂ)
    (b : Fin n → MvPolynomial σ ℂ) :
    (polynomialProductProjector a b).map (evalComplexAtReal x) =
      pureProductProjector (fun i => evalComplexAtReal x (a i))
        (fun j => evalComplexAtReal x (b j)) := by
  ext i j
  simp [polynomialProductProjector, pureProductProjector, evalComplexAtReal]

def spectralWitnessPolynomial (spectrum : LocalPair m n → MvPolynomial σ ℝ)
    (Z : PolynomialOperator σ m n) : MvPolynomial σ ℝ :=
  realPartPolynomial (trace
    (diagonal (fun i => MvPolynomial.map Complex.ofRealHom (spectrum i)) *
      (polynomialAdjoint Z * Z)))

theorem eval_spectralWitnessPolynomial (x : σ → ℝ)
    (spectrum : LocalPair m n → MvPolynomial σ ℝ) (Z : PolynomialOperator σ m n) :
    MvPolynomial.eval x (spectralWitnessPolynomial spectrum Z) =
      spectralWitnessValue (fun i => MvPolynomial.eval x (spectrum i)) (Z.map (evalComplexAtReal x)) := by
  classical
  rw [spectralWitnessPolynomial, eval_realPartPolynomial, spectralWitnessValue]
  change (evalComplexAtReal x (trace _)).re = _
  rw [AddMonoidHom.map_trace (evalComplexAtReal x), Matrix.map_mul, Matrix.map_mul, eval_polynomialAdjoint]
  congr 3
  ext i j
  by_cases h : i = j
  · subst j
    simp [evalComplexAtReal]
    exact (MvPolynomial.eval₂_comp Complex.ofRealHom x (spectrum i)).symm
  · simp [h]

def productScorePolynomial (Z : PolynomialOperator σ m n)
    (a : Fin m → MvPolynomial σ ℂ) (b : Fin n → MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  realPartPolynomial (trace ((Z * polynomialAdjoint Z) * polynomialProductProjector a b))

theorem eval_productScorePolynomial (x : σ → ℝ) (Z : PolynomialOperator σ m n)
    (a : Fin m → MvPolynomial σ ℂ) (b : Fin n → MvPolynomial σ ℂ) :
    MvPolynomial.eval x (productScorePolynomial Z a b) =
      traceFunctional (Z.map (evalComplexAtReal x) * (Z.map (evalComplexAtReal x))ᴴ)
        (pureProductProjector (fun i => evalComplexAtReal x (a i))
          (fun j => evalComplexAtReal x (b j))) := by
  classical
  rw [productScorePolynomial, eval_realPartPolynomial, traceFunctional_apply]
  change (evalComplexAtReal x (trace _)).re = _
  rw [AddMonoidHom.map_trace (evalComplexAtReal x), Matrix.map_mul, Matrix.map_mul, eval_polynomialAdjoint,
    eval_polynomialProductProjector]


def squaredNormPolynomial {ι : Type*} [Fintype ι] (a : ι → MvPolynomial σ ℂ) :
    MvPolynomial σ ℝ :=
  realPartPolynomial (∑ i, conjugatePolynomial (a i) * a i)

theorem eval_squaredNormPolynomial {ι : Type*} [Fintype ι] (x : σ → ℝ)
    (a : ι → MvPolynomial σ ℂ) :
    MvPolynomial.eval x (squaredNormPolynomial a) =
      ∑ i, Complex.normSq (evalComplexAtReal x (a i)) := by
  rw [squaredNormPolynomial, eval_realPartPolynomial, map_sum, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, eval_conjugatePolynomial]
  change (star (evalComplexAtReal x (a i)) * evalComplexAtReal x (a i)).re = _
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

def innerObjectivePolynomial (spectrum : LocalPair m n → MvPolynomial σ ℝ)
    (Z : PolynomialOperator σ m n) (a : Fin m → MvPolynomial σ ℂ)
    (b : Fin n → MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  let u := squaredNormPolynomial a
  let w := squaredNormPolynomial b
  (u - 1)^2 + (w - 1)^2 + spectralWitnessPolynomial spectrum Z * u * w -
    productScorePolynomial Z a b

theorem eval_innerObjectivePolynomial (x : σ → ℝ)
    (spectrum : LocalPair m n → MvPolynomial σ ℝ) (Z : PolynomialOperator σ m n)
    (a : Fin m → MvPolynomial σ ℂ) (b : Fin n → MvPolynomial σ ℂ) :
    MvPolynomial.eval x (innerObjectivePolynomial spectrum Z a b) =
      innerValue (∑ i, Complex.normSq (evalComplexAtReal x (a i)))
        (∑ j, Complex.normSq (evalComplexAtReal x (b j)))
        (spectralWitnessValue (fun i => MvPolynomial.eval x (spectrum i))
          (Z.map (evalComplexAtReal x)))
        (traceFunctional (Z.map (evalComplexAtReal x) * (Z.map (evalComplexAtReal x))ᴴ)
          (pureProductProjector (fun i => evalComplexAtReal x (a i))
            (fun j => evalComplexAtReal x (b j)))) := by
  simp only [innerObjectivePolynomial, innerValue, map_sub, map_add, map_mul, map_pow, map_one,
    eval_squaredNormPolynomial, eval_spectralWitnessPolynomial, eval_productScorePolynomial]


def witnessBallPolynomial (Z : PolynomialOperator σ m n) : MvPolynomial σ ℝ :=
  1 - ∑ i, squaredNormPolynomial (fun j => Z i j)

theorem eval_witnessBallPolynomial (x : σ → ℝ) (Z : PolynomialOperator σ m n) :
    MvPolynomial.eval x (witnessBallPolynomial Z) = 1 - matrixMass (Z.map (evalComplexAtReal x)) := by
  simp only [witnessBallPolynomial, matrixMass, map_sub, map_one, map_sum,
    eval_squaredNormPolynomial, Matrix.map_apply]

end Witness

private theorem degree_sum_bound {R ι : Type*} [CommSemiring R]
    (s : Finset ι) (p : ι → MvPolynomial σ R) (d : ℕ)
    (h : ∀ i ∈ s, (p i).totalDegree ≤ d) : (∑ i ∈ s, p i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (totalDegree_add _ _).trans
      (max_le (h i (Finset.mem_insert_self _ _))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

theorem degree_realPartPolynomial (p : MvPolynomial σ ℂ) :
    (realPartPolynomial p).totalDegree ≤ p.totalDegree := by
  unfold realPartPolynomial
  apply degree_sum_bound
  intro i hi
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hi)

theorem degree_conjugatePolynomial (p : MvPolynomial σ ℂ) :
    (conjugatePolynomial p).totalDegree ≤ p.totalDegree :=
  totalDegree_le_of_support_subset (support_map_subset _ _)

theorem degree_complexCoordinate (i j : σ) :
    (complexCoordinate i j).totalDegree ≤ 1 := by
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · exact (totalDegree_mul _ _).trans (by simp)

theorem degree_squaredNormPolynomial {ι : Type*} [Fintype ι]
    (p : ι → MvPolynomial σ ℂ) (d : ℕ)
    (h : ∀ i, (p i).totalDegree ≤ d) : (squaredNormPolynomial p).totalDegree ≤ 2*d := by
  unfold squaredNormPolynomial
  apply (degree_realPartPolynomial _).trans
  apply degree_sum_bound
  intro i _
  exact (totalDegree_mul _ _).trans (by
    have h' := (degree_conjugatePolynomial (p i)).trans (h i)
    have hi := h i
    omega)

theorem degree_witnessBallPolynomial {m n : ℕ}
    (Z : PolynomialOperator σ m n) (h : ∀ i j, (Z i j).totalDegree ≤ 1) :
    (witnessBallPolynomial Z).totalDegree ≤ 2 := by
  unfold witnessBallPolynomial
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  apply max_le
  · simp
  · rw [totalDegree_neg]
    apply degree_sum_bound
    intro i _
    exact degree_squaredNormPolynomial _ 1 (h i)


private theorem degree_mul_bound {R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) {a b : ℕ}
    (hp : p.totalDegree ≤ a) (hq : q.totalDegree ≤ b) :
    (p*q).totalDegree ≤ a+b :=
  (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem degree_matrix_mul_bound {ι : Type*} [Fintype ι]
    (P Q : Matrix ι ι (MvPolynomial σ ℂ)) {a b : ℕ}
    (hP : ∀ i j, (P i j).totalDegree ≤ a) (hQ : ∀ i j, (Q i j).totalDegree ≤ b)
    (i j : ι) : ((P*Q) i j).totalDegree ≤ a+b := by
  rw [Matrix.mul_apply]
  exact degree_sum_bound _ _ _ (fun k _ => degree_mul_bound _ _ (hP i k) (hQ k j))

private theorem degree_trace_bound {ι : Type*} [Fintype ι]
    (P : Matrix ι ι (MvPolynomial σ ℂ)) {a : ℕ}
    (hP : ∀ i, (P i i).totalDegree ≤ a) : (trace P).totalDegree ≤ a :=
  degree_sum_bound _ _ _ (fun i _ => hP i)

theorem degree_productScorePolynomial {m n : ℕ} (Z : PolynomialOperator σ m n)
    (a : Fin m → MvPolynomial σ ℂ) (b : Fin n → MvPolynomial σ ℂ)
    (hZ : ∀ i j, (Z i j).totalDegree ≤ 0)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ j, (b j).totalDegree ≤ 1) :
    (productScorePolynomial Z a b).totalDegree ≤ 4 := by
  classical
  unfold productScorePolynomial
  apply (degree_realPartPolynomial _).trans
  apply degree_trace_bound
  intro i
  have hA : ∀ i j, ((Z * polynomialAdjoint Z) i j).totalDegree ≤ 0 :=
    degree_matrix_mul_bound _ _ hZ (fun i j =>
      (degree_conjugatePolynomial _).trans (hZ j i))
  have hB : ∀ i j, ((polynomialProductProjector a b) i j).totalDegree ≤ 4 := by
    intro i j
    exact degree_mul_bound _ _
      (degree_mul_bound _ _ (ha i.1) (hb i.2))
      ((degree_conjugatePolynomial _).trans (degree_mul_bound _ _ (ha j.1) (hb j.2)))
  exact degree_matrix_mul_bound _ _ hA hB i i

theorem degree_spectralWitnessPolynomial {m n : ℕ}
    (spectrum : LocalPair m n → MvPolynomial σ ℝ) (Z : PolynomialOperator σ m n)
    (hS : ∀ i, (spectrum i).totalDegree ≤ 0)
    (hZ : ∀ i j, (Z i j).totalDegree ≤ 0) :
    (spectralWitnessPolynomial spectrum Z).totalDegree ≤ 0 := by
  classical
  unfold spectralWitnessPolynomial
  apply (degree_realPartPolynomial _).trans
  apply degree_trace_bound
  intro i
  have hA : ∀ i j, ((diagonal (fun i =>
      MvPolynomial.map Complex.ofRealHom (spectrum i))) i j).totalDegree ≤ 0 := by
    intro i j
    by_cases h : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
      exact (Finset.sup_mono (support_map_subset Complex.ofRealHom (spectrum i))).trans (hS i)
    · simp [Matrix.diagonal_apply_ne _ h]
  have hB : ∀ i j, ((polynomialAdjoint Z * Z) i j).totalDegree ≤ 0 :=
    degree_matrix_mul_bound _ _ (fun i j => (degree_conjugatePolynomial _).trans (hZ j i)) hZ
  exact degree_matrix_mul_bound _ _ hA hB i i

theorem degree_innerObjectivePolynomial {m n : ℕ}
    (spectrum : LocalPair m n → MvPolynomial σ ℝ) (Z : PolynomialOperator σ m n)
    (a : Fin m → MvPolynomial σ ℂ) (b : Fin n → MvPolynomial σ ℂ)
    (hS : ∀ i, (spectrum i).totalDegree ≤ 0)
    (hZ : ∀ i j, (Z i j).totalDegree ≤ 0)
    (ha : ∀ i, (a i).totalDegree ≤ 1) (hb : ∀ j, (b j).totalDegree ≤ 1) :
    (innerObjectivePolynomial spectrum Z a b).totalDegree ≤ 4 := by
  have hU := degree_squaredNormPolynomial a 1 ha
  have hW := degree_squaredNormPolynomial b 1 hb
  have hpow (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 2) :
      ((p - 1)^2).totalDegree ≤ 4 := by
    have hs : (p-1).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (by simpa)
    exact (totalDegree_pow _ _).trans (by omega)
  dsimp only [innerObjectivePolynomial]
  exact (totalDegree_sub _ _).trans (max_le
    ((totalDegree_add _ _).trans (max_le
      ((totalDegree_add _ _).trans (max_le (hpow _ hU) (hpow _ hW)))
      (degree_mul_bound _ _ (degree_mul_bound _ _
        (degree_spectralWitnessPolynomial _ _ hS hZ) hU) hW)))
    (degree_productScorePolynomial _ _ _ hZ ha hb))


abbrev ProductCoordinate (m n : ℕ) := (Fin m ⊕ Fin n) × Bool

def concreteInnerPolynomial {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n) :
    MvPolynomial (ProductCoordinate m n) ℝ :=
  innerObjectivePolynomial
    (fun i => C (spectrum i)) (Z.map C)
    (fun i => complexCoordinate (Sum.inl i, false) (Sum.inl i, true))
    (fun j => complexCoordinate (Sum.inr j, false) (Sum.inr j, true))

theorem degree_concreteInnerPolynomial {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n) :
    (concreteInnerPolynomial spectrum Z).totalDegree ≤ 4 := by
  unfold concreteInnerPolynomial
  apply degree_innerObjectivePolynomial
  · simp
  · intro i j
    change (C (Z i j)).totalDegree ≤ 0
    simp
  · intro i
    apply degree_complexCoordinate
  · intro j
    apply degree_complexCoordinate

theorem concreteInnerStationary_finite {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n) (ε : ℝ) :
    Module.Finite ℝ (MvPolynomial (ProductCoordinate m n) ℝ ⧸
      perturbedStationaryIdeal 5 (-ε⁻¹) (concreteInnerPolynomial spectrum Z)) :=
  inner_stationary_finite _ _ (degree_concreteInnerPolynomial spectrum Z)

def packProductCoordinates {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    ProductCoordinate m n → ℝ :=
  fun (i, tag) => let z := Sum.elim a b i; if tag then z.im else z.re

theorem eval_concreteInnerPolynomial {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    MvPolynomial.eval (packProductCoordinates a b) (concreteInnerPolynomial spectrum Z) =
      innerValue (∑ i, Complex.normSq (a i)) (∑ j, Complex.normSq (b j))
        (spectralWitnessValue spectrum Z) (traceFunctional (Z * Zᴴ) (pureProductProjector a b)) := by
  classical
  have hA (i : Fin m) :
      evalComplexAtReal (packProductCoordinates a b)
        (complexCoordinate (Sum.inl i, false) (Sum.inl i, true)) = a i := by
    rw [evalComplexAtReal, eval_complexCoordinate]
    simpa [packProductCoordinates, mul_comm] using Complex.re_add_im (a i)
  have hB (j : Fin n) :
      evalComplexAtReal (packProductCoordinates a b)
        (complexCoordinate (Sum.inr j, false) (Sum.inr j, true)) = b j := by
    rw [evalComplexAtReal, eval_complexCoordinate]
    simpa [packProductCoordinates, mul_comm] using Complex.re_add_im (b j)
  have hZ : (Z.map C).map (evalComplexAtReal (packProductCoordinates a b)) = Z := by
    ext i j
    simp [evalComplexAtReal]
  rw [concreteInnerPolynomial, eval_innerObjectivePolynomial, hZ]
  simp only [hA, hB, eval_C]

end Vienna15
