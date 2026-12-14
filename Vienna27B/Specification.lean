module

public import Vienna27B.Model
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix BigOperators

namespace Vienna27B

/-- All four measurements have the same unitary change of coordinates. -/
def FourierPhaseForm {n d : ℕ} (P : Strategy n d) : Prop :=
  ∃ h : ℕ, n = d * h ∧
    ∃ W : Matrix (Fin n) (Fin d × Fin h) ℂ,
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ t a,
        (P t).effect a = W * phaseBlock h t a * Wᴴ

end Vienna27B
