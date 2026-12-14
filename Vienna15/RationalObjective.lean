module

public import Vienna15.InnerMatrix
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
open Matrix MvPolynomial
namespace Vienna15

abbrev WitnessRing (m n : ℕ) := MvPolynomial (WitnessCoordinate m n) (LambdaRing m n)
abbrev ProductRing (m n : ℕ) := MvPolynomial (ProductCoordinate m n) (WitnessRing m n)

variable {m n : ℕ}

def evalWitness (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) :
    WitnessRing m n →+* ℝ := eval₂Hom (evalLambda s) z

def rationalBall (m n : ℕ) : WitnessRing m n :=
  1 - ∑ i, X i ^ 2

theorem eval_rationalBall (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) :
    evalWitness s z (rationalBall m n) = 1 - matrixMass (unpackWitness z) := by
  simp [rationalBall, evalWitness, witness_mass_coordinates]

def rationalScore (m n : ℕ) : WitnessRing m n :=
  ∑ j, C (X j) * ∑ i, (X (i,j,false) ^ 2 + X (i,j,true) ^ 2)

theorem eval_rationalScore (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ) :
    evalWitness s z (rationalScore m n) = spectralWitnessValue s (unpackWitness z) := by
  have hs (x : ℂ) : star x * x = (Complex.normSq x : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  simp only [spectralWitnessValue, Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hs, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  simp [rationalScore, evalWitness, evalLambda, unpackWitness_apply, Complex.normSq_apply, pow_two]

/-- Coordinates of the product vector and its image under the witness adjoint. -/
def leftNorm (m n : ℕ) : ProductRing m n :=
  ∑ i, (X (Sum.inl i,false) ^ 2 + X (Sum.inl i,true) ^ 2)

def rightNorm (m n : ℕ) : ProductRing m n :=
  ∑ j, (X (Sum.inr j,false) ^ 2 + X (Sum.inr j,true) ^ 2)

def productRe (i : LocalPair m n) : ProductRing m n :=
  X (Sum.inl i.1,false) * X (Sum.inr i.2,false) -
    X (Sum.inl i.1,true) * X (Sum.inr i.2,true)

def productIm (i : LocalPair m n) : ProductRing m n :=
  X (Sum.inl i.1,false) * X (Sum.inr i.2,true) +
    X (Sum.inl i.1,true) * X (Sum.inr i.2,false)

def contractionRe (j : LocalPair m n) : ProductRing m n :=
  ∑ i, (C (X (i,j,false)) * productRe i + C (X (i,j,true)) * productIm i)

def contractionIm (j : LocalPair m n) : ProductRing m n :=
  ∑ i, (C (X (i,j,false)) * productIm i - C (X (i,j,true)) * productRe i)

/-- The polynomial in x, with rational polynomial coefficients in the formal spectrum
and polynomial in the real and imaginary witness coordinates. -/
def rationalObjective (m n : ℕ) : ProductRing m n :=
  (leftNorm m n - 1)^2 + (rightNorm m n - 1)^2 +
    C (rationalScore m n) * leftNorm m n * rightNorm m n -
    ∑ j, (contractionRe j ^ 2 + contractionIm j ^ 2)

variable (s : LocalPair m n → ℝ) (z : WitnessCoordinate m n → ℝ)
variable (a : Fin m → ℂ) (b : Fin n → ℂ)

theorem eval_contractionRe (j : LocalPair m n) :
    MvPolynomial.eval (packProductCoordinates a b)
      (MvPolynomial.map (evalWitness s z) (contractionRe j)) =
        (((unpackWitness z)ᴴ *ᵥ productVector a b) j).re := by
  simp [contractionRe, productRe, productIm, packProductCoordinates, evalWitness,
    productVector, mulVec, dotProduct, unpackWitness_apply, Complex.mul_re, Complex.mul_im,
    sub_eq_add_neg]

theorem eval_contractionIm (j : LocalPair m n) :
    MvPolynomial.eval (packProductCoordinates a b)
      (MvPolynomial.map (evalWitness s z) (contractionIm j)) =
        (((unpackWitness z)ᴴ *ᵥ productVector a b) j).im := by
  simp [contractionIm, productRe, productIm, packProductCoordinates, evalWitness,
    productVector, mulVec, dotProduct, unpackWitness_apply, Complex.mul_re, Complex.mul_im,
    sub_eq_add_neg]

theorem map_rationalObjective :
    MvPolynomial.map (evalWitness s z) (rationalObjective m n) =
      concreteInnerPolynomial s (unpackWitness z) := by
  apply MvPolynomial.funext
  intro x
  let A := productCoordinateLeft x
  let B := productCoordinateRight x
  have h : packProductCoordinates A B = x := packProductCoordinates_left_right x
  rw [← h, eval_concreteInnerPolynomial, traceFunctional_gram_product_score, innerValue]
  simp only [rationalObjective, map_sub, map_add, map_pow, map_mul, map_one, map_sum,
    MvPolynomial.map_C, MvPolynomial.eval_C, eval_rationalScore, eval_contractionRe,
    eval_contractionIm]
  simp [leftNorm, rightNorm, packProductCoordinates, Complex.normSq_apply, pow_two]

end Vienna15
