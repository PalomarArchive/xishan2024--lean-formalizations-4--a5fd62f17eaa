module

public import Vienna15.InnerDecision
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix MvPolynomial

namespace Vienna15

private theorem complex_sum_mul_normSq_bound {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) :
    Complex.normSq (∑ j, a j * b j) ≤
      (∑ j, Complex.normSq (a j)) * (∑ j, Complex.normSq (b j)) := by
  classical
  simp only [Complex.normSq_eq_norm_sq]
  have h := norm_sum_le Finset.univ (fun j => a j * b j)
  simp only [norm_mul] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun j => ‖a j‖) (fun j => ‖b j‖))

private theorem complex_conj_mul_self (z : ℂ) : star z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.star_def, Complex.mul_conj]

theorem traceFunctional_gram_product_score {m n : ℕ}
    (Z : PairOperator m n) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    traceFunctional (Z * Zᴴ) (pureProductProjector a b) =
      ∑ j, Complex.normSq ((Zᴴ *ᵥ productVector a b) j) := by
  let v := productVector a b
  have hv : star v ᵥ* Z = star (Zᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [traceFunctional_product, ← mulVec_mulVec, dotProduct_mulVec, hv]
  dsimp only [v]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, complex_conj_mul_self, Complex.ofReal_re]

theorem productVector_mass {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    (∑ j, Complex.normSq (productVector a b j)) =
      (∑ j, Complex.normSq (a j)) * (∑ j, Complex.normSq (b j)) := by
  rw [Fintype.sum_prod_type]
  simp only [productVector, Complex.normSq_mul, ← Finset.mul_sum, Finset.sum_mul]

theorem traceFunctional_gram_product_bound {m n : ℕ}
    (Z : PairOperator m n) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    traceFunctional (Z * Zᴴ) (pureProductProjector a b) ≤
      matrixMass Z * ((∑ i, Complex.normSq (a i)) * ∑ j, Complex.normSq (b j)) := by
  rw [traceFunctional_gram_product_score, ← productVector_mass, matrixMass, Finset.sum_mul]
  have h (j : LocalPair m n) :
      Complex.normSq ((Zᴴ *ᵥ productVector a b) j) ≤
        (∑ i, Complex.normSq (Z i j)) *
          (∑ i, Complex.normSq (productVector a b i)) := by
    have h := complex_sum_mul_normSq_bound (fun i => Zᴴ j i) (productVector a b)
    simpa only [mulVec, dotProduct, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
      using h
  calc
    _ ≤ ∑ j, (∑ i, Complex.normSq (Z i j)) * ∑ i, Complex.normSq (productVector a b i) :=
      Finset.sum_le_sum (fun i _ => h i)
    _ = _ := by
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm

theorem spectralWitnessValue_nonneg_of_nonneg {m n : ℕ} (spectrum : LocalPair m n → ℝ)
    (hs : ∀ i, 0 ≤ spectrum i) (Z : PairOperator m n) :
    0 ≤ spectralWitnessValue spectrum Z := by
  unfold spectralWitnessValue
  classical
  simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, complex_conj_mul_self,
    ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  exact Finset.sum_nonneg (fun i _ => mul_nonneg (hs i)
    (Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (Z j i))))

theorem spectralWitnessValue_nonneg {m n : ℕ} (spectrum : LocalPair m n → ℝ)
    (hs : ProbabilitySpectrum spectrum) (Z : PairOperator m n) :
    0 ≤ spectralWitnessValue spectrum Z :=
  spectralWitnessValue_nonneg_of_nonneg spectrum hs.1 Z


def productCoordinateLeft {m n : ℕ} (x : ProductCoordinate m n → ℝ) (i : Fin m) : ℂ :=
  (x (Sum.inl i, false) : ℂ) + Complex.I * (x (Sum.inl i, true) : ℂ)

def productCoordinateRight {m n : ℕ} (x : ProductCoordinate m n → ℝ) (j : Fin n) : ℂ :=
  (x (Sum.inr j, false) : ℂ) + Complex.I * (x (Sum.inr j, true) : ℂ)

theorem packProductCoordinates_left_right {m n : ℕ} (x : ProductCoordinate m n → ℝ) :
    packProductCoordinates (productCoordinateLeft x) (productCoordinateRight x) = x := by
  funext q
  rcases q with ⟨i,t⟩
  cases i <;> cases t <;> simp [packProductCoordinates, productCoordinateLeft,
    productCoordinateRight, Complex.mul_re, Complex.mul_im]

private theorem coordinate_sq_le_local_normSq (r i : ℝ) (t : Bool) :
    (if t then i else r)^2 ≤ Complex.normSq ((r : ℂ) + Complex.I * (i : ℂ)) := by
  cases t <;> simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im] <;>
    nlinarith only [sq_nonneg r, sq_nonneg i]

theorem concreteInner_quartic_coercive_of_nonneg {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ∀ i, 0 ≤ spectrum i)
    (Z : PairOperator m n) (hZ : matrixMass Z ≤ 1)
    (x : ProductCoordinate m n → ℝ) (q : ProductCoordinate m n) :
    (x q)^2 ≤ MvPolynomial.eval x (concreteInnerPolynomial spectrum Z) + 8 := by
  let a := productCoordinateLeft x
  let b := productCoordinateRight x
  let u := ∑ i, Complex.normSq (a i)
  let w := ∑ j, Complex.normSq (b j)
  have he := eval_concreteInnerPolynomial spectrum Z a b
  rw [show packProductCoordinates a b = x from packProductCoordinates_left_right x] at he
  have hu : 0 ≤ u := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (a i))
  have hw : 0 ≤ w := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (b i))
  have hscore := (traceFunctional_gram_product_bound Z a b).trans
    (show matrixMass Z * (u*w) ≤ u*w by
      simpa using mul_le_mul_of_nonneg_right hZ (mul_nonneg hu hw))
  have hlow := innerValue_coercive_bound hu hw (spectralWitnessValue_nonneg_of_nonneg spectrum hs Z) hscore
  have hq : (x q)^2 ≤ u+w := by
    rcases q with ⟨q,t⟩
    cases q with
    | inl i =>
      have h1 : x (Sum.inl i,t)^2 ≤ Complex.normSq (a i) := by
        have h1 := coordinate_sq_le_local_normSq (x (Sum.inl i,false)) (x (Sum.inl i,true)) t
        cases t <;> simpa [a, productCoordinateLeft] using h1
      exact h1.trans ((Finset.single_le_sum (f := fun i => Complex.normSq (a i))
        (fun j _ => Complex.normSq_nonneg (a j)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_right hw))
    | inr j =>
      have h1 : x (Sum.inr j,t)^2 ≤ Complex.normSq (b j) := by
        have h1 := coordinate_sq_le_local_normSq (x (Sum.inr j,false)) (x (Sum.inr j,true)) t
        cases t <;> simpa [b, productCoordinateRight] using h1
      exact h1.trans ((Finset.single_le_sum (f := fun j => Complex.normSq (b j))
        (fun j _ => Complex.normSq_nonneg (b j)) (Finset.mem_univ j)).trans
          (le_add_of_nonneg_left hu))
  rw [he]
  linarith only [hq, hlow]

theorem concreteInner_quartic_coercive {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum)
    (Z : PairOperator m n) (hZ : matrixMass Z ≤ 1)
    (x : ProductCoordinate m n → ℝ) (q : ProductCoordinate m n) :
    (x q)^2 ≤ MvPolynomial.eval x (concreteInnerPolynomial spectrum Z) + 8 :=
  concreteInner_quartic_coercive_of_nonneg spectrum hs.1 Z hZ x q


theorem eval_sextic_ge (p : MvPolynomial σ ℝ) [Fintype σ] (ε : ℝ) (hε : 0 ≤ ε) (x : σ → ℝ) :
    MvPolynomial.eval x p ≤ MvPolynomial.eval x (powerPerturbation p 5 ε) := by
  simp only [powerPerturbation, map_add, map_mul, eval_C, map_sum, map_pow, eval_X]
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg hε (by norm_num))
    (Finset.sum_nonneg (fun i _ => (show Even (5+1 : ℕ) by decide).pow_nonneg (x i)))

theorem concreteInnerHermite_zero_iff_of_nonneg {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (spectrum : LocalPair m n → ℝ) (hs : ∀ i, 0 ≤ spectrum i)
    (Z : PairOperator m n) (hZ : matrixMass Z ≤ 1) (ε : ℝ) (hε : 0 < ε)
    [Fintype (StationaryPoint 5 (innerQuinticTail (concreteInnerPolynomial spectrum Z) ε))]
    (e : Module.Basis ι ℝ (MvPolynomial (ProductCoordinate m n) ℝ ⧸
      stationaryIdeal 5 (innerQuinticTail (concreteInnerPolynomial spectrum Z) ε))) :
    matrixSignature (innerHermiteForm (concreteInnerPolynomial spectrum Z) ε e) = 0 ↔
      ∀ x : ProductCoordinate m n → ℝ,
        ε < MvPolynomial.eval x (powerPerturbation (concreteInnerPolynomial spectrum Z) 5 ε) := by
  apply innerHermiteForm_zero_iff_all _ (degree_concreteInnerPolynomial spectrum Z) _ hε e 8
  intro y q
  exact (concreteInner_quartic_coercive_of_nonneg spectrum hs Z hZ y q).trans
    (add_le_add_left (eval_sextic_ge _ _ hε.le _) 8)

theorem concreteInnerHermite_zero_iff {m n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum)
    (Z : PairOperator m n) (hZ : matrixMass Z ≤ 1) (ε : ℝ) (hε : 0 < ε)
    [Fintype (StationaryPoint 5 (innerQuinticTail (concreteInnerPolynomial spectrum Z) ε))]
    (e : Module.Basis ι ℝ (MvPolynomial (ProductCoordinate m n) ℝ ⧸
      stationaryIdeal 5 (innerQuinticTail (concreteInnerPolynomial spectrum Z) ε))) :
    matrixSignature (innerHermiteForm (concreteInnerPolynomial spectrum Z) ε e) = 0 ↔
      ∀ x : ProductCoordinate m n → ℝ,
        ε < MvPolynomial.eval x (powerPerturbation (concreteInnerPolynomial spectrum Z) 5 ε) :=
  concreteInnerHermite_zero_iff_of_nonneg spectrum hs.1 Z hZ ε hε e

end Vienna15
