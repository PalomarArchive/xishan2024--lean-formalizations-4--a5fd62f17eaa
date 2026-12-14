module

public import Vienna27B.Specification

@[expose] public section

namespace Vienna27B

/-- The two assertions of Theorem 1 of the note. -/
def TheoremOne : Prop :=
  ∀ (n d : ℕ), 1 ≤ n → 2 ≤ d → ∀ P : Strategy n d,
    ((0 : ℝ) ≤ (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ∧
      (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ≤
        fourierValue d - bellValue P) ∧
    (bellValue P = fourierValue d ↔ FourierPhaseForm P)

end Vienna27B
