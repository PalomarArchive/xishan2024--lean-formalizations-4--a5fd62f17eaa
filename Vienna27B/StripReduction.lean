module

public import Vienna27B.PinchedSpectrum
public import Vienna27B.PartitionAverage

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter Finset

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_comparison_of_diagonal
    (hp : ∀ (b : ι → ℝ) (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
      (Y : Matrix ι ι ℂ), Y.IsHermitian →
        spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y))
    {B Y : Matrix ι ι ℂ} (hb : B.IsHermitian) (hy : Y.IsHermitian) (hq : B*B*(B*B) = B*B) :
    spectralU (B + Complex.I • spectralCompression hb Y) ≤ spectralU (B + Complex.I • Y) := by
  let W : Matrix ι ι ℂ := hb.eigenvectorUnitary
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hw' : Wᴴ * W = 1 := Unitary.coe_star_mul_self hb.eigenvectorUnitary
  have he (Z : Matrix ι ι ℂ) : inBasis W (W * Z * Wᴴ) = Z := by
    rw [inBasis, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw', Matrix.one_mul, Matrix.mul_assoc,
      hw', Matrix.mul_one]
  have hd : inBasis W B = realDiag hb.eigenvalues := by
    have h : B = W * realDiag hb.eigenvalues * Wᴴ := hb.spectral_theorem
    conv_lhs => rw [h]
    exact he _
  have hq' := congrArg (inBasis W) hq
  simp only [inBasis_mul hw, hd] at hq'
  have hc : inBasis W (spectralCompression hb Y) = pinch hb.eigenvalues (inBasis W Y) := he _
  have hu (X : Matrix ι ι ℂ) : spectralU (B + Complex.I • X) =
      spectralU (realDiag hb.eigenvalues + Complex.I • inBasis W X) := by
    rw [← hd, ← inBasis_complex, inBasis, spectralU_conj hw]
  rw [hu, hu Y, hc]
  exact hp _ (basis_signs hq') _ (inBasis_hermitian hy W)

def quarterSpectralSum (X : Fin 4 → ℝ → Matrix ι ι ℂ) (t : ℝ) :=
  (∑ k, spectralU (X k t))/4

/-- The Hermitian real part of a point of the boundary curve squares to a projection. -/
def stripBoundary (Z : Matrix ι ι ℂ) : Prop :=
  ∃ B Y : Matrix ι ι ℂ, B.IsHermitian ∧ Y.IsHermitian ∧
    B*B*(B*B) = B*B ∧ Z = B + Complex.I • Y

variable {F G : ℝ → Matrix ι ι ℂ} {R : ℝ}

theorem quarter_bound
    (hp : ∀ (b : ι → ℝ) (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
      (Y : Matrix ι ι ℂ), Y.IsHermitian →
        spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y))
    (G : ℝ → Matrix ι ι ℂ) {t : ℝ}
    (h : ∀ k, ∃ Q, PartialFourth Q (quarterLift k t (F t)) ∧ Q.trace.re = R) :
    ((Fintype.card ι : ℝ)-R)*stripConstant + quarterPairing F G t ≤
      quarterSpectralSum (stripField F G) t := by
  have he (k : Fin 4) : ((Fintype.card ι : ℝ)-R)*stripConstant +
      (stripA (quarterLift k t (F t)) * stripA (quarterLift k t (G t))).trace.re ≤
      spectralU (stripField F G k t) := by
    obtain ⟨Q,hq,hr⟩ := h k
    have hs := hq.strip_square
    have hi : stripB (quarterLift k t (F t)) * stripB (quarterLift k t (F t)) *
        (stripB (quarterLift k t (F t)) * stripB (quarterLift k t (F t))) =
        stripB (quarterLift k t (F t)) * stripB (quarterLift k t (F t)) := by rw [hs.2, hq.idem]
    have hh := (spectralCompression_bound (stripA_hermitian _) (stripB_hermitian _)
      (stripA_hermitian (quarterLift k t (G t))) hq.strip_commute (hs.1.trans hs.2.symm) hi).trans
      (spectral_comparison_of_diagonal hp (stripB_hermitian _) (stripA_hermitian _) hi)
    rw [hs.2, hr] at hh
    exact hh
  have ht := sum_le_sum (s := univ) (fun k _ => he k)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  unfold quarterPairing quarterSpectralSum
  push_cast at ht
  linarith

theorem negativeEnergy_of_strip
    (hp : ∀ (b : ι → ℝ) (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
      (Y : Matrix ι ι ℂ), Y.IsHermitian →
        spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y))
    (hm : ∀ X : Fin 4 → ℝ → Matrix ι ι ℂ, PositiveQuarterSpectrum X →
      (∀ᵐ t ∂unitArcMeasure, ∀ k, stripBoundary (X k t)) →
      Integrable (quarterSpectralSum X) unitArcMeasure ∧
      (∫ t, quarterSpectralSum X t ∂unitArcMeasure) = Fintype.card ι * stripConstant)
    (hf : ArcL2 F) (hr : (∫ t, frobeniusSq (F t) ∂unitArcMeasure) = R)
    (hq : ∀ᵐ t ∂unitArcMeasure, ∀ k, ∃ Q, PartialFourth Q (quarterLift k t (F t)) ∧ Q.trace.re = R) :
    R*negativeRate ≤ negativeEnergy F := by
  obtain ⟨G,hg⟩ := hf.signed
  have hb : ∀ᵐ t ∂unitArcMeasure, ∀ k, stripBoundary (stripField F G k t) := by
    filter_upwards [hq] with t ht
    intro k
    obtain ⟨Q,h,_⟩ := ht k
    exact ⟨_, _, stripB_hermitian _, stripA_hermitian _, by rw [h.strip_square.2, h.idem], rfl⟩
  obtain ⟨hi,he⟩ := hm _ hg.positive hb
  let c := ((Fintype.card ι : ℝ)-R)*stripConstant
  have hu : (∫ t, c + quarterPairing F G t ∂unitArcMeasure) ≤
      ∫ t, quarterSpectralSum (stripField F G) t ∂unitArcMeasure :=
    integral_mono_ae ((integrable_const c).add hg.pairing_integrable) hi
      (hq.mono fun _ ht => quarter_bound hp G ht)
  have hc : (∫ _t : ℝ, c ∂unitArcMeasure) = c := by simp [unitArcMeasure]
  rw [integral_add (integrable_const _) hg.pairing_integrable, hc, hg.integral_quarterPairing, hr,
    he] at hu
  unfold c at hu
  unfold negativeRate
  linarith

/-- The trace comparison in (8) and the strip mean identity imply Theorem 1. -/
theorem theoremOne_of_strip
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (b : I → ℝ)
      (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (Y : Matrix I I ℂ), Y.IsHermitian →
        spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y))
    (hm : ∀ {I : Type} [Fintype I] [DecidableEq I] (X : Fin 4 → ℝ → Matrix I I ℂ),
      PositiveQuarterSpectrum X → (∀ᵐ t ∂unitArcMeasure, ∀ k, stripBoundary (X k t)) →
      Integrable (quarterSpectralSum X) unitArcMeasure ∧
      (∫ t, quarterSpectralSum X t ∂unitArcMeasure) = Fintype.card I * stripConstant) :
    TheoremOne := by
  apply theoremOne_of_negativeFrequencies
  intro n d _ _ _ P A
  have hf : ArcL2 (steppedTransportField A P) := fun i j =>
    steppedTransportField_entry_memLp A P i j 2
  refine negativeEnergy_of_strip hp hm hf
    ((arcFourierMatrix_parseval _ hf).unique (actualTransport_parseval A P)) ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
    with t ht
  intro k
  obtain ⟨Q,hq,htr⟩ := quarterLift_partialFourth A P ht k
  exact ⟨Q,hq,by rw [htr]; norm_num [Complex.mul_re]⟩

end Vienna27B
