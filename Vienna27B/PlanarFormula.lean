module

public import Vienna27B.AbsoluteKernel

@[expose] public section

noncomputable section

open Matrix Complex Polynomial MeasureTheory Set

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {M : ℝ}

theorem line_trace (x : ι → ℝ) (H : Matrix ι ι ℂ) (t : ℝ) :
    (lineMatrix x H t).trace = (lineMatrix x (pinch x H) t).trace := by
  simp [Matrix.trace, Matrix.diag, lineMatrix, pinch]

theorem planar_polynomial_formula (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian)
    (p : ℂ[X]) (t : ℝ) :
    (aeval (lineMatrix x H t) p).trace - (aeval (lineMatrix x (pinch x H) t) p).trace =
      (t:ℂ)^2 * ∫ z, p.derivative.derivative.eval (planarArgument t z) ∂planeMeasure x H := by
  by_cases ht : t = 0
  · simp [ht, lineMatrix]
  let A := lineMatrix x H t
  let B := lineMatrix x (pinch x H) t
  let L := max (M + |t| * (M + entrySum H)) (max (entrySum A) (entrySum B))
  have ha : entrySum A ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hb : entrySum B ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  have hl : 0 ≤ L := (entrySum_nonneg A).trans ha
  let f := fun r : ℝ => p.derivative.derivative.eval (r:ℂ)
  have hf : Continuous f := p.derivative.derivative.continuous.comp Complex.continuous_ofReal
  have he (z : ℂ) : p.derivative.derivative.eval (planarArgument t z) = f (planeProjection t z) := by
    simp [planarArgument, f, planeProjection]
  simp_rw [he]
  rw [integral_projection hx h ht (L := L) (le_max_left _ _) hl hf]
  have hj (r : ℝ) : (projectedGap x H t r:ℂ) * f r =
      (2*(t:ℂ)^2)⁻¹ * (((realMass (A - scalar ι (r:ℂ)):ℂ) -
        realMass (B - scalar ι (r:ℂ))) * p.derivative.derivative.eval (r:ℂ)) := by
    unfold projectedGap A B f
    push_cast
    ring
  simp_rw [hj]
  rw [intervalIntegral.integral_const_mul, realMass_difference_integral
    (line_hermitian x h t) (line_hermitian x (pinch_hermitian x h) t) (line_trace x H t) ha hb]
  have ht' := Complex.ofReal_ne_zero.mpr ht
  field_simp

/-- The same positive finite measure represents the differences of all
moments of the two Hermitian pencils. -/
theorem planar_moments (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) :
    RealPlanarMoments (realDiag x) H (pinch x H) (planeMeasure x H) := by
  intro n t
  simpa only [lineMatrix, map_pow, aeval_X] using planar_polynomial_formula hx h (X^n) t

theorem diagonal_planar_measure {b : ι → ℝ} (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (h : H.IsHermitian) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ (μ : Measure ℂ) (L : ℝ), IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ stripCompact ρ L) ∧
      RealPlanarMoments ((ρ:ℂ) • realDiag b) H (pinch b H) μ := by
  let y := fun i => ρ * b i
  have hy (i) : |y i| ≤ ρ := by
    rcases hb i with hi|hi|hi <;> simp [y, hi, abs_of_pos hr, hr.le]
  have he : realDiag y = (ρ:ℂ) • realDiag b := by
    ext i j : 1
    by_cases h' : i = j <;> simp [realDiag, y, h']
  have hf : pinch y H = pinch b H := by
    ext i j : 1
    simp [pinch, y, mul_right_inj' hr.ne']
  refine ⟨planeMeasure y H, ρ + entrySum H, planeMeasure_finite hy h, planeMeasure_supported hy h, ?_⟩
  rw [← he, ← hf]
  exact planar_moments hy h

theorem strip_pinching {b : ι → ℝ} (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (h : H.IsHermitian) :
    spectralU (realDiag b + I • pinch b H) ≤ spectralU (realDiag b + I • H) := by
  apply strip_comparison_of_planar hb h
  intro ρ hρ
  obtain ⟨μ,L,hμ,hs,hp⟩ := diagonal_planar_measure hb h hρ.1
  exact ⟨μ,L,hμ,hs,hp.at_I hs⟩

end Vienna27B
