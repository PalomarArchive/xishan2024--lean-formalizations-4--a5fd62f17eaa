module

public import Vienna15.ScaledReduction

@[expose] public section

noncomputable section
open Matrix MvPolynomial
namespace Vienna15

variable {σ R ι : Type*} [Fintype σ] [CommRing R]
variable (q : ℕ) (tail : σ → MvPolynomial σ R) (t : R) (k : ℕ)

def clearedCoordinate (a : σ → Fin q) (p : MvPolynomial σ R) : R :=
  ∑ u ∈ p.support, p.coeff u * clearedMonomial q tail t a k u

def boxMonomial (a : σ → Fin q) : MvPolynomial σ R := monomial (boxExponent a) 1

def clearedHermite (B : Matrix ι ι (MvPolynomial σ R)) :
    Matrix ((σ → Fin q) × ι) ((σ → Fin q) × ι) R := by
  classical
  exact Matrix.of fun i j => ∑ a : σ → Fin q, clearedCoordinate q tail t k a
    (boxMonomial q i.1 * boxMonomial q j.1 * B i.2 j.2 * boxMonomial q a)

theorem clearedHermite_symm (B : Matrix ι ι (MvPolynomial σ R)) (hB : B.IsSymm) :
    (clearedHermite q tail t k B).IsSymm := by
  ext i j
  simp only [clearedHermite, transpose_apply, of_apply]
  rw [mul_comm (boxMonomial q j.1), show B j.2 i.2 = B i.2 j.2 from
    congrFun (congrFun hB i.2) j.2]

variable (φ : R →+* ℝ) (hd : ∀ i, (tail i).totalDegree < q)

theorem eval_clearedCoordinate (ht : φ t ≠ 0) (s : ℕ)
    (hs : ∀ i, (tail i).totalDegree + s ≤ q) (a : σ → Fin q)
    (p : MvPolynomial σ R) (hp : p.totalDegree < q + k*s) :
    φ (clearedCoordinate q tail t k a p) = φ t ^ k *
      normalCoordinate q (specializedTail tail t φ) (specializedTail_degree q tail t φ hd)
        a (MvPolynomial.map φ p) := by
  classical
  rw [clearedCoordinate, map_sum]
  conv_rhs => rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [map_mul, eval_clearedMonomial q tail t φ hd ht s hs a k u ((expDegree_le hu).trans_lt hp),
    MvPolynomial.map_monomial, normalCoordinate_monomial _ _ _ _ _ (φ (p.coeff u)), mul_left_comm]

theorem degree_boxMonomial (a : σ → Fin q) :
    (boxMonomial q a : MvPolynomial σ R).totalDegree ≤ (q-1) * Fintype.card σ := by
  refine (totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc
    _ ≤ ∑ _ : σ, (q-1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [boxExponent_apply, id_eq]
      have := (a i).isLt
      omega
    _ = _ := by simp [mul_comm]

/-- The basis triple and the weight determine the required clearing power. -/
theorem eval_clearedHermite (ht : φ t ≠ 0) (s : ℕ)
    (hs : ∀ i, (tail i).totalDegree + s ≤ q)
    (B : Matrix ι ι (MvPolynomial σ R))
    (hb : ∀ i j, 3 * ((q-1)*Fintype.card σ) + (B i j).totalDegree < q + k*s) :
    (clearedHermite q tail t k B).map φ =
      (φ t ^ k) • weightedHermite
        (stationaryBasis q (specializedTail tail t φ) (specializedTail_degree q tail t φ hd))
        (Matrix.of fun i j =>
          Ideal.Quotient.mk (stationaryIdeal q (specializedTail tail t φ))
            (MvPolynomial.map φ (B i j))) := by
  classical
  ext i j
  simp only [Matrix.map_apply, clearedHermite, of_apply, map_sum, Matrix.smul_apply, smul_eq_mul,
    weightedHermite, stationaryBasis_apply, stationaryMonomial, ← map_mul]
  rw [trace_stationary_eq_reduction _ _ (specializedTail_degree q tail t φ hd),
    reductionTrace, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  have hdeg : (boxMonomial q i.1 * boxMonomial q j.1 * B i.2 j.2 *
      boxMonomial q a).totalDegree < q + k*s := by
    refine (totalDegree_mul _ _).trans_lt ?_
    refine (Nat.add_le_add (totalDegree_mul _ _) (degree_boxMonomial q _)).trans_lt ?_
    have h1 := totalDegree_mul (boxMonomial q i.1 : MvPolynomial σ R) (boxMonomial q j.1)
    have h2 := degree_boxMonomial (R := R) q i.1
    have h3 := degree_boxMonomial (R := R) q j.1
    have := hb i.2 j.2
    omega
  rw [eval_clearedCoordinate q tail t k φ hd ht s hs a _ hdeg]
  simp only [boxMonomial, map_mul, MvPolynomial.map_monomial, map_one]

end Vienna15
