module

public import Vienna27B.FourthLift

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter

namespace Vienna27B

variable {ι : Type*} {F G : ℝ → Matrix ι ι ℂ}

theorem ArcL2.add (hf : ArcL2 F) (hg : ArcL2 G) : ArcL2 (F+G) :=
  fun i j => (hf i j).add (hg i j)

theorem ArcL2.coeff_add (hf : ArcL2 F) (hg : ArcL2 G) (m : ℤ) :
    arcFourierMatrix (F+G) m = arcFourierMatrix F m + arcFourierMatrix G m := by
  ext i j : 1
  simp only [arcFourierMatrix, arcFourierCoeff, Pi.add_apply, Matrix.add_apply, mul_add]
  exact integral_add (arcFourier_integrable (hf i j) _) (arcFourier_integrable (hg i j) _)

/-- In the four coordinates s = iᵏ exp(πit/2), the first term has frequencies
4m+1 with m ≥ 0, and the adjoint term has frequencies −(4m+1) with m < 0. -/
def PositiveQuarterSpectrum (X : Fin 4 → ℝ → Matrix ι ι ℂ) : Prop :=
  ∃ L M : ℝ → Matrix ι ι ℂ, ArcL2 L ∧ ArcL2 M ∧
    (∀ m : ℤ, m < 0 → arcFourierMatrix L m = 0) ∧
    (∀ m : ℤ, 0 ≤ m → arcFourierMatrix M m = 0) ∧
    ∀ k t, X k t = slopeB • quarterLift k t (L t) + slopeA • (quarterLift k t (M t))ᴴ

def stripField (F G : ℝ → Matrix ι ι ℂ) (k : Fin 4) (t : ℝ) :=
  stripB (quarterLift k t (F t)) + Complex.I • stripA (quarterLift k t (G t))

theorem stripField_eq (k : Fin 4) (t : ℝ) :
    stripField F G k t = slopeB • quarterLift k t ((F+G) t) +
      slopeA • (quarterLift k t ((F-G) t))ᴴ := by
  unfold stripField stripB stripA
  rw [smul_add, smul_smul, smul_smul, mul_comm Complex.I, slopeA_I, mul_comm Complex.I,
    slopeB_I, neg_smul]
  simp only [quarterLift, Pi.add_apply, Pi.sub_apply, smul_add, smul_sub, conjTranspose_sub]
  abel

theorem SignedSpectrum.positive (h : SignedSpectrum F G) :
    PositiveQuarterSpectrum (stripField F G) := by
  refine ⟨F+G, F-G, h.source.add h.target, h.source.sub h.target, ?_, ?_, stripField_eq⟩
  · intro m hm
    rw [h.source.coeff_add h.target, h.coeff, liftSign, ite_eq_left hm, neg_smul, one_smul,
      add_neg_cancel]
  · intro m hm
    rw [h.source.coeff_sub h.target, h.coeff, liftSign, ite_eq_right (not_lt.mpr hm), one_smul,
      sub_self]

variable [Fintype ι]

def quarterPairing (F G : ℝ → Matrix ι ι ℂ) (t : ℝ) :=
  (∑ k : Fin 4, (stripA (quarterLift k t (F t)) * stripA (quarterLift k t (G t))).trace.re)/4

theorem SignedSpectrum.pairing_integrable (h : SignedSpectrum F G) :
    Integrable (quarterPairing F G) unitArcMeasure := by
  have hi := ((h.source.integrable_sq.add h.target.integrable_sq).sub
    (h.source.sub h.target).integrable_sq).div_const (2 : ℝ)
  exact hi.congr (Eventually.of_forall fun t =>
    ((quarter_pair t (F t) (G t)).trans (frobeniusSq_pair _ _)).symm)

theorem SignedSpectrum.integral_quarterPairing (h : SignedSpectrum F G) :
    (∫ t, quarterPairing F G t ∂unitArcMeasure) =
      (∫ t, frobeniusSq (F t) ∂unitArcMeasure) - 2 * negativeEnergy F := by
  simp only [quarterPairing, quarter_pair]
  exact h.integral_pair

theorem SignedSpectrum.transport_pairing {n d : ℕ} {P : Strategy n d} {A : OrderedArcs d}
    {H : ℝ → Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ}
    (h : SignedSpectrum (steppedTransportField A P) H) :
    (∫ t, quarterPairing (steppedTransportField A P) H t ∂unitArcMeasure) =
      4*n - 2 * negativeEnergy (steppedTransportField A P) := by
  rw [h.integral_quarterPairing, (arcFourierMatrix_parseval _ h.source).unique
    (actualTransport_parseval A P)]

end Vienna27B
