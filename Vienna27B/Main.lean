module

public import Vienna27B.PlanarFormula

@[expose] public section

open Matrix MeasureTheory

namespace Vienna27B

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Both inequalities of Eq. (8), including multiplicities. -/
theorem spectralPinching {A B Y : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : Y.IsHermitian)
    (hab : A*B = B*A) (hs : A*A = B*B) (hq : B*B*(B*B) = B*B) :
    spectralU (B + Complex.I • spectralCompression hb Y) ≤ spectralU (B + Complex.I • Y) ∧
    ((Fintype.card ι : ℝ) - (B*B).trace.re) * stripConstant + (A*Y).trace.re ≤
      spectralU (B + Complex.I • spectralCompression hb Y) :=
  ⟨spectral_comparison_of_diagonal (fun _ h _ h' => strip_pinching h h') hb hy hq,
    spectralCompression_bound ha hb hy hab hs hq⟩

/-- Eq. (7) for the fourth-root lift. -/
theorem negativeEnergy_lower {F : ℝ → Matrix ι ι ℂ} {R : ℝ}
    (hf : ArcL2 F) (hr : (∫ t, frobeniusSq (F t) ∂unitArcMeasure) = R)
    (hq : ∀ᵐ t ∂unitArcMeasure, ∀ k, ∃ Q, PartialFourth Q (quarterLift k t (F t)) ∧ Q.trace.re = R) :
    R*negativeRate ≤ negativeEnergy F :=
  negativeEnergy_of_strip (fun _ h _ h' => strip_pinching h h')
    (fun _ hx hb => quarter_spectral_mean hx hb) hf hr hq

end

/-- Theorem 1. The quantitative deficit and the single-unitary equality
criterion hold for all four general POVMs. -/
theorem theoremOne (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (P : Strategy n d) :
    ((0 : ℝ) ≤ (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ∧
      (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ≤
        fourierValue d - bellValue P) ∧
    (bellValue P = fourierValue d ↔ FourierPhaseForm P) :=
  theoremOne_of_pinching (fun _ h _ h' => strip_pinching h h') n d hn hd P

/-- Eq. (3). -/
theorem bellDeficit (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (P : Strategy n d) :
    (0 : ℝ) ≤ (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ∧
    (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ≤
      fourierValue d - bellValue P :=
  (theoremOne n d hn hd P).1

/-- Eq. (4) is necessary and sufficient for equality. -/
theorem bellEquality_iff (n d : ℕ) (hn : 1 ≤ n) (hd : 2 ≤ d) (P : Strategy n d) :
    bellValue P = fourierValue d ↔
      ∃ h : ℕ, n = d * h ∧
        ∃ W : Matrix (Fin n) (Fin d × Fin h) ℂ,
          Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ ∀ t a,
            (P t).effect a = W * phaseBlock h t a * Wᴴ :=
  (theoremOne n d hn hd P).2

end Vienna27B
