module

public import Vienna27B.Main

@[expose] public section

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
  exact Vienna27B.theoremOne n d hn hd P

end Vienna27BPalomar
