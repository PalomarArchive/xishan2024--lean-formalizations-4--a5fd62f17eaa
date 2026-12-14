module

public import Vienna15.Variations
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

/-! Probability spectra, absolute separability and the polynomial sign criterion. -/

noncomputable section

open scoped BigOperators Matrix
open Polynomial

namespace Vienna15

abbrev LocalPair (m n : ℕ) := Fin m × Fin n

abbrev PairOperator (m n : ℕ) := Matrix (LocalPair m n) (LocalPair m n) ℂ

/-- All nonnegative multisets of eigenvalues of trace one are allowed, including zeros. -/
def ProbabilitySpectrum {m n : ℕ} (spectrum : LocalPair m n → ℝ) : Prop :=
  (∀ i, 0 ≤ spectrum i) ∧ ∑ i, spectrum i = 1

/-- Unit vectors are represented by their coefficients in the standard local bases. -/
def IsUnitVector {k : ℕ} (a : Fin k → ℂ) : Prop := ∑ i, Complex.normSq (a i) = 1

def pureProductProjector {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    PairOperator m n :=
  fun i j => (a i.1 * b i.2) * star (a j.1 * b j.2)

def separableStates (m n : ℕ) : Set (PairOperator m n) :=
  convexHull ℝ {X | ∃ (a : Fin m → ℂ) (b : Fin n → ℂ),
    IsUnitVector a ∧ IsUnitVector b ∧ X = pureProductProjector a b}

/-- The full global-unitary orbit, with no restrictions on the spectrum's multiplicities. -/
def AbsolutelySeparable {m n : ℕ} (spectrum : LocalPair m n → ℝ) : Prop :=
  ∀ U : Matrix.unitaryGroup (LocalPair m n) ℂ,
    let u : PairOperator m n := U
    u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ ∈ separableStates m n

/-- Order of the formal variables: t outermost, then ε, then η, then the spectrum. -/
abbrev SpectrumPolynomial (m n : ℕ) :=
  Polynomial (Polynomial (Polynomial (MvPolynomial (LocalPair m n) ℚ)))

def spectrumCoefficient {m n : ℕ} (χ : SpectrumPolynomial m n) (i a b : ℕ) :
    MvPolynomial (LocalPair m n) ℚ :=
  ((χ.coeff i).coeff a).coeff b

def SymmetricSpectrumCoefficients {m n : ℕ} (χ : SpectrumPolynomial m n) : Prop :=
  ∀ (i a b : ℕ) (σ : Equiv.Perm (LocalPair m n)),
    MvPolynomial.rename σ (spectrumCoefficient χ i a b) = spectrumCoefficient χ i a b

/-- Specialize the spectrum only; the positive infinitesimals remain formal. -/
def specializeTCoefficient {m n : ℕ} (χ : SpectrumPolynomial m n)
    (spectrum : LocalPair m n → ℝ) (i : ℕ) : Polynomial ℝ[X] :=
  let e := MvPolynomial.eval₂Hom (Rat.castHom ℝ) spectrum
  (χ.coeff i).map (Polynomial.mapRingHom e)

abbrev LambdaRing (m n : ℕ) := MvPolynomial (LocalPair m n) ℚ

def evalLambda {m n : ℕ} (s : LocalPair m n → ℝ) : LambdaRing m n →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) s

def spectralSigns {m n : ℕ} (χ : SpectrumPolynomial m n) (spectrum : LocalPair m n → ℝ) :
    List (ℕ × Bool) :=
  signedEntries (List.range (χ.natDegree + 1)).reverse
    (fun i => lexCoeffSign (specializeTCoefficient χ spectrum i))

def spectralSignCriterion {m n : ℕ} (χ : SpectrumPolynomial m n)
    (spectrum : LocalPair m n → ℝ) : Prop :=
  let l := spectralSigns χ spectrum
  variations l = variations (l.map parityFlip)

/-- Existential consequence of Theorem 1. The explicit polynomial is
`spectralPolynomial` in `theorem1`. -/
def SpectrumTheoremStatement : Prop :=
  ∀ (m n : ℕ), 2 ≤ m → 2 ≤ n →
    ∃ χ : SpectrumPolynomial m n, χ.Monic ∧ SymmetricSpectrumCoefficients χ ∧
      ∀ spectrum : LocalPair m n → ℝ, ProbabilitySpectrum spectrum →
        (AbsolutelySeparable spectrum ↔ spectralSignCriterion χ spectrum)

end Vienna15
