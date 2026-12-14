module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fintype.Perm
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Data.Int.Interval
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Optimal CGLMP measurements among general POVMs

The shared state is maximally entangled in finite local dimension n. Each
party has two measurements with d outcomes. The cyclic representation
uses the transpose of the two measurements of Alice.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix BigOperators ComplexOrder

namespace Vienna27B

abbrev Op (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A measurement with d effects, including possible zero effects. -/
structure POVM (n d : ℕ) where
  effect : Fin d → Op n
  positive : ∀ a, (effect a).PosSemidef
  complete : ∑ a, effect a = 1

/-- The four measurements are ordered A₀, B₀, A₁, B₁, after
transposing Alice's effects in the Schmidt basis. -/
abbrev Strategy (n d : ℕ) := Fin 4 → POVM n d

/-- For the last edge the subsequent effect has outcome b − 1. -/
def nextOutcome {d : ℕ} (t : Fin 4) (b : Fin d) : Fin d :=
  if t.val = 3 then ⟨(b.val + d - 1) % d, Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩
  else b

/-- End of edge t in the cyclic order. -/
def nextSetting (t : Fin 4) : Fin 4 := ⟨(t.val + 1) % 4, Nat.mod_lt _ (by decide)⟩

/-- Least nonnegative residue [a − b] mod d. -/
def residue {d : ℕ} (a b : Fin d) : ℕ := (a.val + d - b.val) % d

/-- CGLMP with local bound 2, on a maximally entangled state of dimension n. -/
def bellValue {n d : ℕ} (P : Strategy n d) : ℝ :=
  4 - 2 / ((n : ℝ) * ((d : ℝ) - 1)) *
    ∑ t : Fin 4, ∑ a : Fin d, ∑ b : Fin d,
      (residue a b : ℝ) *
      (trace ((P t).effect a * (P (nextSetting t)).effect (nextOutcome t b))).re

/-- Total trace defect of the effects from being projections. -/
def nonprojectivity {n d : ℕ} (P : Strategy n d) : ℝ :=
  ∑ t : Fin 4, ∑ a : Fin d,
    let X := (P t).effect a
    (trace (X - X * X)).re

/-- The Fourier-phase value in the normalization of bellValue. -/
def fourierValue (d : ℕ) : ℝ :=
  4 / ((d : ℝ) * ((d : ℝ) - 1)) *
    ∑ m ∈ Finset.Ico 1 d,
      (((d : ℝ) - m) / Real.cos (Real.pi * m / (2 * d)))

/-- The base Fourier vector after transposing Alice's effects. -/
def phaseVector (d : ℕ) (t : Fin 4) (a : Fin d) (r : Fin d) : ℂ :=
  ((Real.sqrt d)⁻¹ : ℝ) *
    Complex.exp (Complex.I *
      (-(2 * Real.pi * (r.val : ℝ) * ((a.val : ℝ) - (t.val : ℝ) / 4) / d) : ℝ))

/-- Rank-one Fourier-phase projector tensored with the multiplicity identity. -/
def phaseBlock {d : ℕ} (h : ℕ) (t : Fin 4) (a : Fin d) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  fun i j => if i.2 = j.2 then phaseVector d t a i.1 * star (phaseVector d t a j.1)
    else 0

end Vienna27B

open Vienna27B Matrix

namespace Vienna27BPalomar

/-- Theorem 1. The CGLMP deficit and the common Fourier-phase decomposition. -/
theorem theoremOne (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (P : Strategy n d) :
    ((0 : ℝ) ≤ (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ∧
      (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ≤
        fourierValue d - bellValue P) ∧
    (bellValue P = fourierValue d ↔
      ∃ h : ℕ, n = d * h ∧
        ∃ W : Matrix (Fin n) (Fin d × Fin h) ℂ,
          Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ t a,
            (P t).effect a = W * phaseBlock h t a * Wᴴ) := by
  sorry

end Vienna27BPalomar

end
end

@[expose] public section

attribute [-instance] NormedSpace.toModule

noncomputable section
open Filter Polynomial Set
open scoped Topology
namespace Vienna15

def coeffSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

def lexCoeffSign (p : Polynomial ℝ[X]) : ℤ :=
  coeffSign p.trailingCoeff.trailingCoeff

end Vienna15
end

noncomputable section
open Filter Polynomial
open scoped Topology
namespace Vienna15

def signedEntries (indices : List ℕ) (sign : ℕ → ℤ) : List (ℕ × Bool) :=
  indices.filterMap fun i => if sign i = 0 then none else some (i, 0 < sign i)

def signChange (a b : ℕ × Bool) : ℕ := if a.2 = b.2 then 0 else 1

def variationsFrom (first : ℕ × Bool) (rest : List (ℕ × Bool)) : ℕ :=
  match rest with
  | [] => 0
  | x :: xs => signChange first x + variationsFrom x xs

def variations (xs : List (ℕ × Bool)) : ℕ :=
  match xs with
  | [] => 0
  | x :: ys => variationsFrom x ys

def parityFlip (a : ℕ × Bool) : ℕ × Bool :=
  (a.1, if a.1 % 2 = 0 then a.2 else !a.2)

end Vienna15
end

noncomputable section
open scoped BigOperators Matrix
open Polynomial
namespace Vienna15

abbrev LocalPair (m n : ℕ) := Fin m × Fin n

abbrev PairOperator (m n : ℕ) := Matrix (LocalPair m n) (LocalPair m n) ℂ

def ProbabilitySpectrum {m n : ℕ} (spectrum : LocalPair m n → ℝ) : Prop :=
  (∀ i, 0 ≤ spectrum i) ∧ ∑ i, spectrum i = 1

def IsUnitVector {k : ℕ} (a : Fin k → ℂ) : Prop := ∑ i, Complex.normSq (a i) = 1

def pureProductProjector {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    PairOperator m n :=
  fun i j => (a i.1 * b i.2) * star (a j.1 * b j.2)

def separableStates (m n : ℕ) : Set (PairOperator m n) :=
  convexHull ℝ {X | ∃ (a : Fin m → ℂ) (b : Fin n → ℂ),
    IsUnitVector a ∧ IsUnitVector b ∧ X = pureProductProjector a b}

def AbsolutelySeparable {m n : ℕ} (spectrum : LocalPair m n → ℝ) : Prop :=
  ∀ U : Matrix.unitaryGroup (LocalPair m n) ℂ,
    let u : PairOperator m n := U
    u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ ∈ separableStates m n

abbrev SpectrumPolynomial (m n : ℕ) :=
  Polynomial (Polynomial (Polynomial (MvPolynomial (LocalPair m n) ℚ)))

def spectrumCoefficient {m n : ℕ} (χ : SpectrumPolynomial m n) (i a b : ℕ) :
    MvPolynomial (LocalPair m n) ℚ :=
  ((χ.coeff i).coeff a).coeff b

def SymmetricSpectrumCoefficients {m n : ℕ} (χ : SpectrumPolynomial m n) : Prop :=
  ∀ (i a b : ℕ) (σ : Equiv.Perm (LocalPair m n)),
    MvPolynomial.rename σ (spectrumCoefficient χ i a b) = spectrumCoefficient χ i a b

def specializeTCoefficient {m n : ℕ} (χ : SpectrumPolynomial m n)
    (spectrum : LocalPair m n → ℝ) (i : ℕ) : Polynomial ℝ[X] :=
  let e := MvPolynomial.eval₂Hom (Rat.castHom ℝ) spectrum
  (χ.coeff i).map (Polynomial.mapRingHom e)

def spectralSigns {m n : ℕ} (χ : SpectrumPolynomial m n) (spectrum : LocalPair m n → ℝ) :
    List (ℕ × Bool) :=
  signedEntries (List.range (χ.natDegree + 1)).reverse
    (fun i => lexCoeffSign (specializeTCoefficient χ spectrum i))

def spectralSignCriterion {m n : ℕ} (χ : SpectrumPolynomial m n)
    (spectrum : LocalPair m n → ℝ) : Prop :=
  let l := spectralSigns χ spectrum
  variations l = variations (l.map parityFlip)

end Vienna15
end

noncomputable section
open scoped Matrix
open Matrix
namespace Vienna15

attribute [-instance] NormedAlgebra.toAlgebra

def witnessMulLeft {m n : ℕ} (H : PairOperator m n) :
    PairOperator m n →ₗ[ℝ] PairOperator m n where
  toFun := fun X => H * X
  map_add' := fun X Y => Matrix.mul_add H X Y
  map_smul' := by
    intro c X
    change H * (c • X) = c • (H * X)
    exact Matrix.mul_smul H c X

def traceFunctional {m n : ℕ} (H : PairOperator m n) : PairOperator m n →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := LocalPair m n)).comp
    (witnessMulLeft H))

end Vienna15
end
namespace Vienna15

abbrev ProductCoordinate (m n : ℕ) := (Fin m ⊕ Fin n) × Bool

end Vienna15

namespace Vienna15

abbrev WitnessCoordinate (m n : ℕ) := LocalPair m n × LocalPair m n × Bool

end Vienna15
noncomputable section
open MvPolynomial
namespace Vienna15

variable {σ R : Type*} [Fintype σ] [CommRing R]

def boxExponent {q : ℕ} (a : σ → Fin q) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

end Vienna15
end

noncomputable section
open MvPolynomial Matrix
namespace Vienna15

variable {σ R : Type*} [Fintype σ] [CommRing R]

open Classical in
def clearedMonomial (q : ℕ) (tail : σ → MvPolynomial σ R) (t : R)
    (a : σ → Fin q) : ℕ → (σ →₀ ℕ) → R
  | 0, u => if u = boxExponent a then 1 else 0
  | k + 1, u =>
    if h : ∃ i, q ≤ u i then
      ∑ w ∈ (tail h.choose).support, (tail h.choose).coeff w *
        clearedMonomial q tail t a k (u - Finsupp.single h.choose q + w)
    else t ^ (k+1) * (if u = boxExponent a then 1 else 0)

end Vienna15
end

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

end Vienna15
end

noncomputable section
open Matrix MvPolynomial Filter QuadraticMap
open scoped Topology
namespace Vienna15

abbrev InnerIndex (m n : ℕ) := (ProductCoordinate m n → Fin 5) × Fin 2

def innerL (m n : ℕ) := 6 * Fintype.card (ProductCoordinate m n) + 3

def innerT (m n : ℕ) := Fintype.card (InnerIndex m n)

def innerD (m n : ℕ) := innerT m n * (innerL m n + 1)

end Vienna15
end

noncomputable section
open Matrix MvPolynomial
namespace Vienna15

abbrev LambdaRing (m n : ℕ) := MvPolynomial (LocalPair m n) ℚ

abbrev WitnessRing (m n : ℕ) := MvPolynomial (WitnessCoordinate m n) (LambdaRing m n)

abbrev ProductRing (m n : ℕ) := MvPolynomial (ProductCoordinate m n) (WitnessRing m n)

variable {m n : ℕ}

def rationalBall (m n : ℕ) : WitnessRing m n :=
  1 - ∑ i, X i ^ 2

def rationalScore (m n : ℕ) : WitnessRing m n :=
  ∑ j, C (X j) * ∑ i, (X (i,j,false) ^ 2 + X (i,j,true) ^ 2)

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

def rationalObjective (m n : ℕ) : ProductRing m n :=
  (leftNorm m n - 1)^2 + (rightNorm m n - 1)^2 +
    C (rationalScore m n) * leftNorm m n * rightNorm m n -
    ∑ j, (contractionRe j ^ 2 + contractionIm j ^ 2)

end Vienna15
end

noncomputable section
open Matrix MvPolynomial
namespace Vienna15

abbrev EpsilonRing (m n : ℕ) := Polynomial (WitnessRing m n)

abbrev InnerRing (m n : ℕ) := MvPolynomial (ProductCoordinate m n) (EpsilonRing m n)

variable {m n : ℕ}

def formalTail (m n : ℕ) (i : ProductCoordinate m n) : InnerRing m n :=
  MvPolynomial.map Polynomial.C (-(pderiv i (rationalObjective m n)))

def formalSextic (m n : ℕ) : InnerRing m n :=
  MvPolynomial.map Polynomial.C (rationalObjective m n) +
    C (Polynomial.X * Polynomial.C (C (C (1/6 : ℚ)))) * ∑ i, X i ^ 6

def twoWeights {σ R : Type*} [CommRing R] (t : R) (p : MvPolynomial σ R) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial σ R) :=
  diagonal ![1, C t - p]

def formalWeights (m n : ℕ) : Matrix (Fin 2) (Fin 2) (InnerRing m n) :=
  twoWeights (R := EpsilonRing m n) Polynomial.X (formalSextic m n)

def formalH (m n : ℕ) : Matrix (InnerIndex m n) (InnerIndex m n) (EpsilonRing m n) :=
  clearedHermite 5 (formalTail m n) Polynomial.X (innerL m n) (formalWeights m n)

def coefficientG (m n i j : ℕ) : WitnessRing m n :=
  ((formalH m n).charpoly.coeff i).coeff j

end Vienna15
end

noncomputable section
open Matrix
open scoped Kronecker
namespace Vienna15

def weightIndex (ι : Type) : ℕ → Type _
  | 0 => Fin 2
  | k+1 => weightIndex ι k × (Fin (k+1) ⊕ ι)

instance weightIndexFintype {ι : Type} [Fintype ι] : ∀ k, Fintype (weightIndex ι k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k+1 =>
    letI := weightIndexFintype (ι := ι) k
    inferInstanceAs (Fintype (weightIndex ι k × (Fin (k+1) ⊕ ι)))

instance weightIndexDecidableEq {ι : Type} [DecidableEq ι] :
    ∀ k, DecidableEq (weightIndex ι k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k+1 =>
    letI := weightIndexDecidableEq (ι := ι) k
    inferInstanceAs (DecidableEq (weightIndex ι k × (Fin (k+1) ⊕ ι)))

variable {ι : Type} {R : Type*} [CommRing R]

def shiftBlock (H : Matrix ι ι R) (j : ℕ) : Matrix (Fin j ⊕ ι) (Fin j ⊕ ι) R :=
  Matrix.fromBlocks 1 0 0 (-H)

def tensorWeight (W : R) (H : Matrix ι ι R) :
    ∀ k, Matrix (weightIndex ι k) (weightIndex ι k) R
  | 0 => (diagonal ![W, W^2] : Matrix (Fin 2) (Fin 2) R)
  | k+1 => tensorWeight W H k ⊗ₖ shiftBlock H (k+1)

end Vienna15
end

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

abbrev GIndex (m n : ℕ) := Fin (innerT m n + 1) × Fin (innerD m n + 1)

def outerQ (m n : ℕ) := 4 * innerD m n + 3

def outerB (m n : ℕ) :=
  3 * ((outerQ m n - 1) * Fintype.card (WitnessCoordinate m n)) + 4 + 2 * innerD m n

abbrev OuterWeightIndex (m n : ℕ) := weightIndex (InnerIndex m n) (innerT m n)

abbrev OuterBlockIndex (m n : ℕ) :=
  (WitnessCoordinate m n → Fin (outerQ m n)) × OuterWeightIndex m n

end Vienna15
end

noncomputable section
open Matrix Filter
open scoped Classical Topology
namespace Vienna15

abbrev OuterIndex (m n : ℕ) := OuterBlockIndex m n × GIndex m n

end Vienna15
end

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

abbrev ParameterRing (m n : ℕ) := Polynomial (Polynomial (LambdaRing m n))

abbrev OuterRing (m n : ℕ) (R : Type) [CommRing R] := MvPolynomial (WitnessCoordinate m n) R

variable {m n : ℕ}

def includeSpectrum (m n : ℕ) : LambdaRing m n →+* ParameterRing m n :=
  Polynomial.C.comp Polynomial.C

def etaParameter (m n : ℕ) : ParameterRing m n := Polynomial.C Polynomial.X

section OverRing

variable {R : Type} [CommRing R] (f : LambdaRing m n →+* R) (e t : R)

def formalWitnessMap : EpsilonRing m n →+* OuterRing m n R :=
  Polynomial.eval₂RingHom (MvPolynomial.map f) (C e)

def formalW : OuterRing m n R :=
  MvPolynomial.map f (rationalBall m n)

def formalP :
    Matrix (OuterWeightIndex m n) (OuterWeightIndex m n) (OuterRing m n R) :=
  tensorWeight (formalW f) ((formalH m n).map (formalWitnessMap f e)) (innerT m n)

def formalD (g : GIndex m n) : OuterRing m n R :=
  formalW f * (MvPolynomial.map f (coefficientG m n g.1 g.2))^2

def formalOuterTail (g : GIndex m n) (i : WitnessCoordinate m n) : OuterRing m n R :=
  pderiv i (formalD f g)

def formalOuterBlock (g : GIndex m n) :
    Matrix (OuterBlockIndex m n) (OuterBlockIndex m n) R :=
  clearedHermite (outerQ m n) (formalOuterTail f g) t (outerB m n) (formalP f e)

def formalA :
    Matrix (OuterIndex m n) (OuterIndex m n) R :=
  blockDiagonal (fun g => formalOuterBlock f e t g)

end OverRing

end Vienna15
end

noncomputable section
open Matrix Polynomial
open scoped Classical
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ) (π σ : Equiv.Perm (LocalPair m n))

def renameParameters : ParameterRing m n →+* ParameterRing m n :=
  mapRingHom (mapRingHom (MvPolynomial.rename (R := ℚ) π).toRingHom)

section Orbit

variable {G R : Type} [Group G] [Fintype G] [CommRing R]
  (ρ : G → R →+* R) (p : Polynomial R)

def orbitProduct : Polynomial R := ∏ τ, p.map (ρ τ)

end Orbit

def spectrumProduct (p : SpectrumPolynomial m n) : SpectrumPolynomial m n :=
  orbitProduct (R := ParameterRing m n) renameParameters p

end Vienna15
end

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

def rationalA (m n : ℕ) : Matrix (OuterIndex m n) (OuterIndex m n) (ParameterRing m n) :=
  formalA (R := ParameterRing m n) (includeSpectrum m n) Polynomial.X (etaParameter m n)

end Vienna15
end

noncomputable section
open Matrix Polynomial Filter
open scoped Topology Classical
namespace Vienna15

def spectralPolynomial (m n : ℕ) : SpectrumPolynomial m n :=
  spectrumProduct (rationalA m n).charpoly

end Vienna15
end

noncomputable section
open scoped Classical
namespace Vienna15

abbrev Shape (d k : ℕ) :=
  {r : Fin d → Fin (k+1) // Antitone r ∧ ∑ i, (r i).val = k}

namespace Shape

variable {d k : ℕ} (μ : Shape d k)

abbrev Box := Σ i : Fin d, Fin (μ.val i).val

def hook (b : μ.Box) : ℕ :=
  1 + (Finset.univ.filter (fun c : μ.Box =>
    (b.1 = c.1 ∧ b.2.val < c.2.val) ∨ (b.2.val = c.2.val ∧ b.1 < c.1))).card

def hooks := ∏ b, μ.hook b

def hookDimension : ℚ := (k.factorial : ℚ) / μ.hooks

abbrev RowPerm := {π : Equiv.Perm μ.Box // ∀ b, (π b).1 = b.1}

abbrev ColumnPerm := {π : Equiv.Perm μ.Box // ∀ b, (π b).2.val = b.2.val}

def normalization : ℚ :=
  (μ.hooks : ℚ) * Fintype.card μ.RowPerm * Fintype.card μ.ColumnPerm

variable {α : Type}

def youngEntry (v w : μ.Box → α) : ℤ :=
  ∑ r : μ.RowPerm, ∑ c : μ.ColumnPerm,
    if w = v ∘ r.val ∘ c.val then (Equiv.Perm.sign c.val : ℤ) else 0

def youngWeight [Fintype α] (v : μ.Box → α) : ℚ :=
  (∑ w : μ.Box → α, (μ.youngEntry v w : ℚ)^2) / μ.normalization

end Shape

end Vienna15
end

noncomputable section
open MvPolynomial
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) (α : Type) [Fintype α]

def schur : MvPolynomial α ℚ :=
  ∑ v : μ.Box → α, C (μ.youngWeight v) * ∏ b, X (v b)

variable {α} {β : Type} [Fintype β]

def youngAmplitude (Z : α → β → GaussianInt) (v : μ.Box → α) (u : μ.Box → β) :
    GaussianInt :=
  ∑ w : μ.Box → α, (μ.youngEntry v w : GaussianInt) * ∏ b, Z (w b) (u b)

def schurGram (Z : α → β → GaussianInt) : ℚ :=
  (∑ v : μ.Box → α, ∑ u : μ.Box → β, ((μ.youngAmplitude Z v u).norm : ℚ)) /
    μ.normalization

end Vienna15.Shape
end

noncomputable section
open scoped Classical
namespace Vienna15

def gridRadius (d k : ℕ) := 4 * d^2 * k

def gridSize (d k : ℕ) := (8 * d^2 * k + 1) ^ (2*d*(d+1)) - 1

abbrev GridAxis (d k : ℕ) :=
  ↥(Finset.Icc (-(gridRadius d k : ℤ)) (gridRadius d k : ℤ))

abbrev GridEntry (d k : ℕ) := GridAxis d k × GridAxis d k

def gridZero (d k : ℕ) : GridEntry d k :=
  let a : GridAxis d k := ⟨0,Finset.mem_Icc.mpr
    ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩⟩
  (a,a)

abbrev GridArray (α : Type) [Fintype α] (k : ℕ) :=
  α → Option α → GridEntry (Fintype.card α) k

abbrev GaussianGrid (α : Type) [Fintype α] (k : ℕ) :=
  {Z : GridArray α k // Z ≠ fun _ _ => gridZero (Fintype.card α) k}

variable {α : Type} [Fintype α] {k : ℕ}

def gridMatrix (Z : GaussianGrid α k) (i : α) (j : Option α) : GaussianInt :=
  ⟨(Z.val i j).1.val,(Z.val i j).2.val⟩

end Vienna15
end

noncomputable section
open scoped Classical
namespace Vienna15

variable {m n k : ℕ} {β : Type} [Fintype β]

def productAmplitude (Z : LocalPair m n → β → GaussianInt)
    (v : Fin k → LocalPair m n) (w : Fin k → β) : GaussianInt :=
  ∑ π : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
    ∏ l : Fin k, Z ((v (π l)).1,(v (τ l)).2) (w l)

def productMoment (k : ℕ) (Z : LocalPair m n → β → GaussianInt) : ℚ :=
  (∑ v : Fin k → LocalPair m n, ∑ w : Fin k → β,
    ((productAmplitude Z v w).norm : ℚ)) / (k.factorial : ℚ)^4

abbrev MomentGrid (m n k : ℕ) := GaussianGrid (LocalPair m n) k

abbrev MomentShape (m n k : ℕ) := Shape (m*n) k

def gridSchurTerm (Z : MomentGrid m n k) (μ : MomentShape m n k) : ℚ :=
  μ.hookDimension * μ.schurGram (gridMatrix Z) /
    MvPolynomial.eval (fun _ => (1 : ℚ)) (μ.schur (LocalPair m n))

def schurCoefficient (m n k : ℕ) (μ : MomentShape m n k) : ℚ :=
  (∑ Z : MomentGrid m n k, gridSchurTerm Z μ / productMoment k (gridMatrix Z)) /
    gridSize (m*n) k

end Vienna15
end

noncomputable section
open MvPolynomial
open scoped Classical
namespace Vienna15

variable {m n k : ℕ}

def momentPolynomial (m n k : ℕ) : MvPolynomial (LocalPair m n) ℚ :=
  ∑ μ : MomentShape m n k, C (schurCoefficient m n k μ) * μ.schur (LocalPair m n)

end Vienna15
end

noncomputable section
open Matrix Set
open scoped ComplexOrder Pointwise Matrix.Norms.Elementwise
namespace Vienna15

variable {m n : ℕ}

def ProductBound (X : PairOperator m n) (c : ℝ) : Prop :=
  ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
    traceFunctional X (pureProductProjector a b) ≤ c

end Vienna15
end

noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Vienna15

variable {m n : ℕ}

abbrev GlobalUnitary (m n : ℕ) := Matrix.unitaryGroup (LocalPair m n) ℂ

def orbitState (s : LocalPair m n → ℝ) (U : GlobalUnitary m n) : PairOperator m n :=
  U.val * Matrix.diagonal (fun i => (s i : ℂ)) * U.valᴴ

end Vienna15
end

noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Vienna15

variable {m n : ℕ}

def noiseAmounts (ρ : PairOperator m n) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ τ : PairOperator m n, τ.PosSemidef ∧ τ.trace = 1 ∧
    ∃ σ ∈ separableStates m n, ρ + r • τ = (1 + r) • σ}

def generalizedRobustness (ρ : PairOperator m n) := sInf (noiseAmounts ρ)

variable (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) (U : GlobalUnitary m n)

def robustnessFactor :=
  1 + sSup (Set.range fun V : GlobalUnitary m n => generalizedRobustness (orbitState s V))

end Vienna15
end

noncomputable section
open Matrix Set Metric
open scoped ComplexOrder
namespace Vienna15

variable {m n : ℕ}

def dualWitnesses (m n : ℕ) : Set (PairOperator m n) :=
  {X | X.PosSemidef ∧ ProductBound X 1}

end Vienna15
end

noncomputable section
open scoped Classical
namespace Vienna15

def symmetricDimension (a k : ℕ) := (a + k - 1).choose k
def momentB (m n k : ℕ) := symmetricDimension ((m*n)^2) k
def momentC (m n k : ℕ) := symmetricDimension m k * symmetricDimension n k
def momentFactor (m n k : ℕ) := 4 * gridSize (m*n) k * momentB m n k * momentC m n k

def growthConstant (m n : ℕ) :=
  let d := m*n
  4 * (8*d^2 + 1)^(2*d*(d+1)) * (d^2)^(d^2-1) * (m^(m-1) * n^(n-1))

def growthExponent (m n : ℕ) :=
  let d := m*n
  2*d*(d+1) + (d^2-1) + ((m-1) + (n-1))

def margin (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

variable {m n k : ℕ}

def evalLambda (s : LocalPair m n → ℝ) : LambdaRing m n →+* ℝ :=
  MvPolynomial.eval₂Hom (Rat.castHom ℝ) s

def gridGram (A : MomentGrid m n k) : PairOperator m n :=
  fun i j => ∑ u : Option (LocalPair m n), GaussianInt.toComplex (gridMatrix A i u) *
    star (GaussianInt.toComplex (gridMatrix A j u))

def productSupport (X : PairOperator m n) : ℝ :=
  sSup {c | ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a ∧ IsUnitVector b ∧
    traceFunctional X (pureProductProjector a b) = c}

variable (s : LocalPair m n → ℝ)

def stoppingTest (k : ℕ) : Prop :=
  1 ≤ k ∧ (spectralSignCriterion (spectralPolynomial m n) s ∨
    ∃ j ≤ k, ¬ spectralSignCriterion (spectralPolynomial m n) ((1 + margin j)⁻¹ • s) ∧
      momentFactor m n k * (j+1)^k < (j+2)^k)

theorem spectralCriterion (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (spectralPolynomial m n).Monic ∧ SymmetricSpectrumCoefficients (spectralPolynomial m n) ∧
      ∀ s : LocalPair m n → ℝ, ProbabilitySpectrum s →
        (AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s) := by
  sorry

theorem schurExpansion (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).IsHomogeneous k ∧ (momentPolynomial m n k).totalDegree = k ∧
      (∀ π : Equiv.Perm (LocalPair m n),
        MvPolynomial.rename π (momentPolynomial m n k) = momentPolynomial m n k) ∧
      (∀ μ : MomentShape m n k, 0 < schurCoefficient m n k μ) ∧
      momentPolynomial m n k =
        ∑ μ : MomentShape m n k, MvPolynomial.C (schurCoefficient m n k μ) *
          μ.schur (LocalPair m n) := by
  sorry

theorem robustnessCriterion {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    (∃ (X : PairOperator m n) (U : GlobalUnitary m n),
      X ∈ dualWitnesses m n ∧ traceFunctional X (orbitState s U) = robustnessFactor s ∧
      1 + generalizedRobustness (orbitState s U) = robustnessFactor s) ∧
    (robustnessFactor s = 1 ↔ AbsolutelySeparable s) := by
  sorry

theorem robustnessThreshold {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
    (r : ℝ) (hr : 0 < r) :
    spectralSignCriterion (spectralPolynomial m n) (r • s) ↔ r * robustnessFactor s ≤ 1 := by
  sorry

theorem productMomentBounds {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (A : MomentGrid m n k) :
    productSupport (gridGram A) ^ k ≤ (productMoment k (gridMatrix A) : ℝ) ∧
    (productMoment k (gridMatrix A) : ℝ) ≤ momentC m n k * productSupport (gridGram A) ^ k := by
  sorry

theorem finiteSignSearch {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    ∃ k : ℕ, stoppingTest s k ∧ (∀ j < k, ¬ stoppingTest s j) ∧
      (robustnessFactor s = 1 ∨ (momentFactor m n k : ℝ) < robustnessFactor s ^ k) := by
  sorry

theorem momentBounds (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).IsHomogeneous k ∧ (momentPolynomial m n k).totalDegree = k ∧
      (∀ π : Equiv.Perm (LocalPair m n),
        MvPolynomial.rename π (momentPolynomial m n k) = momentPolynomial m n k) ∧
      (∀ μ : MomentShape m n k, 0 < schurCoefficient m n k μ) ∧
      momentPolynomial m n k =
        ∑ μ : MomentShape m n k, MvPolynomial.C (schurCoefficient m n k μ) *
          μ.schur (LocalPair m n) ∧
      momentFactor m n k ≤ growthConstant m n * k ^ growthExponent m n ∧
      ∀ s : LocalPair m n → ℝ, ProbabilitySpectrum s →
        (robustnessFactor s ^ k / momentFactor m n k ≤ evalLambda s (momentPolynomial m n k) ∧
         evalLambda s (momentPolynomial m n k) ≤ robustnessFactor s ^ k) := by
  sorry

theorem schurUniqueness {m n k : ℕ} (a : MomentShape m n k → ℚ)
    (ha : momentPolynomial m n k = ∑ μ : MomentShape m n k,
      MvPolynomial.C (a μ) * μ.schur (LocalPair m n)) :
    a = schurCoefficient m n k := by
  sorry

theorem momentCriteria {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    (AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s) ∧
    (AbsolutelySeparable s ↔ ∀ k : ℕ, 1 ≤ k → evalLambda s (momentPolynomial m n k) ≤ 1) ∧
    (∃ K : ℕ, 1 ≤ K ∧ stoppingTest s K ∧ (∀ j < K, ¬ stoppingTest s j) ∧
      (AbsolutelySeparable s ↔ evalLambda s (momentPolynomial m n K) ≤ 1)) := by
  sorry

theorem localDimensionOne {m n : ℕ} (s : LocalPair m n → ℝ)
    (hs : ProbabilitySpectrum s) (h : m = 1 ∨ n = 1) : AbsolutelySeparable s := by
  sorry

theorem uniformLogError {m n k : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
    (hk : 1 ≤ k) :
    |Real.log (evalLambda s (momentPolynomial m n k)) / k - Real.log (robustnessFactor s)| ≤
      Real.log (momentFactor m n k) / k := by
  sorry

end Vienna15
