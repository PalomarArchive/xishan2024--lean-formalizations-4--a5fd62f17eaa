module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

theorem residue_lt {d : ℕ} (a b : Fin d) : residue a b < d :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)

theorem residue_self {d : ℕ} (a : Fin d) : residue a a = 0 := by
  unfold residue
  rw [Nat.add_comm a.val d, Nat.add_sub_cancel, Nat.mod_self]

theorem nonprojectivity_eq_zero_of_projective {n d : ℕ} (P : Strategy n d)
    (h : ∀ t a, (P t).effect a * (P t).effect a = (P t).effect a) :
    nonprojectivity P = 0 := by
  unfold nonprojectivity
  simp only [h, sub_self, trace_zero, Complex.zero_re, Finset.sum_const_zero]

end Vienna27B
