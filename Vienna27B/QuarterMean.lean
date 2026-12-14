module

public import Vienna27B.QuarterWave

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Set

namespace Vienna27B

theorem arcCoeff_scale_add {f g : ℝ → ℂ} (hf : MemLp f 2 unitArcMeasure)
    (hg : MemLp g 2 unitArcMeasure) (a b : ℂ) (m : ℤ) :
    arcFourierCoeff (fun s => a * f s + b * g s) m =
      a * arcFourierCoeff f m + b * arcFourierCoeff g m := by
  simp only [arcFourierCoeff, mul_add, mul_left_comm (arcCircleMode (-m) _) a,
    mul_left_comm (arcCircleMode (-m) _) b]
  rw [integral_add ((arcFourier_integrable hf _).const_mul a)
    ((arcFourier_integrable hg _).const_mul b), integral_const_mul, integral_const_mul]

variable {ι : Type*} {X : Fin 4 → ℝ → Matrix ι ι ℂ}

theorem PositiveQuarterSpectrum.unwrap (hx : PositiveQuarterSpectrum X) :
    ∃ A : ℝ → Matrix ι ι ℂ, ArcL2 A ∧ (∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0) ∧
      ∀ k, ∀ᵐ t ∂unitArcMeasure, A (quarterParam k t) = X k t := by
  obtain ⟨L,M,hl,hm,hl',hm',he⟩ := hx
  let A := fun (s : ℝ) (i j : ι) => slopeB * quarterWave (fun t => L t i j) s +
    slopeA * star (quarterWave (fun t => M t j i) s)
  refine ⟨A, ?_, ?_, ?_⟩
  · exact fun i j => ((quarterWave_memLp (hl i j)).const_mul _).add
      ((quarterWave_memLp (hm j i)).star.const_mul _)
  · intro m h
    ext i j : 1
    have hl0 : arcFourierCoeff (quarterWave (fun t => L t i j)) m = 0 := by
      apply quarterWave_coeff (hl i j) m
      intro r hr
      exact congrArg (fun Y : Matrix ι ι ℂ => Y i j) (hl' r (by omega))
    have hm0 : arcFourierCoeff (quarterWave (fun t => M t j i)) (-m) = 0 := by
      apply quarterWave_coeff (hm j i) (-m)
      intro r hr
      exact congrArg (fun Y : Matrix ι ι ℂ => Y j i) (hm' r (by omega))
    exact (arcCoeff_scale_add (quarterWave_memLp (hl i j)) (quarterWave_memLp (hm j i)).star
      slopeB slopeA m).trans (by simp only [hl0, arcCoeff_star, hm0, star_zero, mul_zero, zero_add, Matrix.zero_apply])
  · intro k
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    ext i j : 1
    simp only [he, A, quarterWave_eval _ k ht, mode_quarter, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, conjTranspose_apply, quarterLift, mul_assoc]

variable [Fintype ι] [DecidableEq ι]

theorem stripBoundary.range {Z : Matrix ι ι ℂ} (hz : stripBoundary Z) : StripRange Z 1 := by
  obtain ⟨B,Y,hb,hy,hq,rfl⟩ := hz
  apply StripRange.add_imaginary _ hy
  let W : Matrix ι ι ℂ := hb.eigenvectorUnitary
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hw' : Wᴴ * W = 1 := Unitary.coe_star_mul_self hb.eigenvectorUnitary
  have he : B = W * realDiag hb.eigenvalues * Wᴴ := hb.spectral_theorem
  have hd : inBasis W B = realDiag hb.eigenvalues := by
    conv_lhs => rw [he]
    rw [inBasis, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw', Matrix.one_mul, Matrix.mul_assoc,
      hw', Matrix.mul_one]
  have hq' := congrArg (inBasis W) hq
  simp only [inBasis_mul hw, hd] at hq'
  intro v
  have hn : ∑ i, ‖(Wᴴ *ᵥ v) i‖^2 = ∑ i, ‖v i‖^2 := by
    apply Complex.ofReal_injective
    rw [← norm_form, ← norm_form, star_mulVec, conjTranspose_conjTranspose,
      ← dotProduct_mulVec, mulVec_mulVec, hw, one_mulVec]
  have hh := realDiag_range (basis_signs hq') (Wᴴ *ᵥ v)
  rw [hn, star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec, ← he] at hh
  exact hh

theorem quarter_spectral_mean (hx : PositiveQuarterSpectrum X)
    (hb : ∀ᵐ t ∂unitArcMeasure, ∀ k, stripBoundary (X k t)) :
    Integrable (quarterSpectralSum X) unitArcMeasure ∧
    (∫ t, quarterSpectralSum X t ∂unitArcMeasure) = Fintype.card ι * stripConstant := by
  obtain ⟨A,ha,hp,he⟩ := hx.unwrap
  have hr : ∀ᵐ s ∂unitArcMeasure, StripRange (A s) 1 := by
    apply ae_of_quarters
    intro k
    filter_upwards [hb, he k] with t ht he'
    rw [he']
    exact (ht k).range
  obtain ⟨hi,hh⟩ := spectral_mean_of_positive ha hp hr
  have he' (k : Fin 4) : (fun t => spectralU (A (quarterParam k t))) =ᵐ[unitArcMeasure]
      (fun t => spectralU (X k t)) := by
    filter_upwards [he k] with t ht using congrArg spectralU ht
  have hj (k : Fin 4) : Integrable (fun t => spectralU (X k t)) unitArcMeasure :=
    (integrable_quarters_iff.mp hi k).congr (he' k)
  refine ⟨(integrable_finsetSum _ fun k _ => hj k).div_const 4, ?_⟩
  rw [integral_quarters hi] at hh
  simp_rw [fun k => integral_congr_ae (he' k)] at hh
  unfold quarterSpectralSum
  rw [integral_div, integral_finsetSum _ (fun k _ => hj k), ← hh, smul_eq_mul]
  ring

theorem theoremOne_of_pinching
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (b : I → ℝ)
      (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (Y : Matrix I I ℂ), Y.IsHermitian →
        spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y)) :
    TheoremOne :=
  theoremOne_of_strip hp (fun _ hx hb => quarter_spectral_mean hx hb)

theorem theoremOne_of_planar
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (b : I → ℝ)
      (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (Y : Matrix I I ℂ), Y.IsHermitian →
      ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ (μ : Measure ℂ) (M : ℝ),
        IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ stripCompact ρ M) ∧
        PlanarIdentity ((ρ : ℂ) • realDiag b + Complex.I • Y)
          ((ρ : ℂ) • realDiag b + Complex.I • pinch b Y) μ) :
    TheoremOne :=
  theoremOne_of_pinching fun b hb Y hy => strip_comparison_of_planar hb hy (hp b hb Y hy)

end Vienna27B
