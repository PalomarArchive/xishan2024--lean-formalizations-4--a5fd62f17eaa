module

public import Vienna27B.QuarterMean

@[expose] public section

noncomputable section

open Matrix Polynomial Complex Set MeasureTheory Filter
open scoped Matrix.Norms.Operator Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ M : ℝ} {μ : Measure ℂ}

def planarArgument (t z : ℂ) : ℂ := z.re + t * z.im

/-- The real-parameter formula on monomials. The same measure is used for
every degree and every parameter. -/
def RealPlanarMoments (A Y D : Matrix ι ι ℂ) (μ : Measure ℂ) : Prop :=
  ∀ (n : ℕ) (t : ℝ),
    ((A + (t : ℂ) • Y)^n).trace - ((A + (t : ℂ) • D)^n).trace =
      (t : ℂ)^2 * ∫ z, ((X^n : ℂ[X]).derivative.derivative).eval (planarArgument t z) ∂μ

theorem complex_eq_of_real {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ t : ℝ, f t = g t) : f = g := by
  have h₁ : AnalyticOnNhd ℂ f univ := fun z _ => hf.analyticAt z
  have h₂ : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  have he : ∃ᶠ t in 𝓝[≠] (0:ℂ), f t = g t := by
    rw [frequently_nhdsWithin_iff, frequently_iff_seq_forall]
    refine ⟨fun n => ((1/((n:ℝ)+1):ℝ) : ℂ), ?_, fun n => ⟨h _, ?_⟩⟩
    · simpa only [Function.comp_def, ofReal_zero] using
        (continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact ofReal_ne_zero.mpr (by positivity)
  exact funext fun _ => h₁.eqOn_of_preconnected_of_frequently_eq h₂ isPreconnected_univ
    (mem_univ _) he (mem_univ _)

theorem trace_pencil_diff (A B : Matrix ι ι ℂ) (n : ℕ) :
    Differentiable ℂ (fun t : ℂ => ((A + t • B)^n).trace) := by
  have hd : Differentiable ℂ (fun t : ℂ => A + t • B) := by fun_prop
  exact (Matrix.traceLinearMap ι ℂ ℂ).toContinuousLinearMap.differentiable.comp (hd.pow n)

variable [IsFiniteMeasure μ]

theorem planar_integrable (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) {g : ℂ → ℂ}
    (hg : Continuous g) : Integrable g μ := by
  rw [← Measure.restrict_eq_self_of_ae_mem hs]
  exact hg.continuousOn.integrableOn_compact (stripCompact_isCompact _ _)

theorem planar_power_diff (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) (n : ℕ)
    {g : ℂ → ℂ} (hg : Continuous g) :
    Differentiable ℂ (fun t => ∫ z, g z * planarArgument t z ^ n ∂μ) := by
  induction n generalizing g with
  | zero =>
    simp only [pow_zero, mul_one]
    exact differentiable_const _
  | succ n ih =>
    have he (t : ℂ) : (∫ z, g z * planarArgument t z ^ (n+1) ∂μ) =
        (∫ z, (g z * z.re) * planarArgument t z ^ n ∂μ) +
        t * (∫ z, (g z * z.im) * planarArgument t z ^ n ∂μ) := by
      rw [← integral_const_mul, ← integral_add (planar_integrable hs (by unfold planarArgument; fun_prop))
        (planar_integrable hs (by unfold planarArgument; fun_prop))]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      unfold planarArgument
      ring
    simp_rw [he]
    exact (ih (g := fun z => g z * z.re) (by fun_prop)).add
      (differentiable_id.mul (ih (g := fun z => g z * z.im) (by fun_prop)))

theorem planar_integral_diff (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) (p : ℂ[X]) :
    Differentiable ℂ (fun t => ∫ z, p.eval (planarArgument t z) ∂μ) := by
  have hi (q : ℂ[X]) (t) : Integrable (fun z => q.eval (planarArgument t z)) μ :=
    planar_integrable hs (q.continuous.comp (by unfold planarArgument; fun_prop))
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp_rw [eval_add, integral_add (hi p _) (hi q _)]
    exact hp.add hq
  | monomial n a =>
    simp only [eval_monomial]
    exact planar_power_diff hs n (continuous_const (y := a))

variable {A Y D : Matrix ι ι ℂ}

theorem RealPlanarMoments.complex (h : RealPlanarMoments A Y D μ)
    (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) (n : ℕ) (t : ℂ) :
    ((A + t • Y)^n).trace - ((A + t • D)^n).trace =
      t^2 * ∫ z, ((X^n : ℂ[X]).derivative.derivative).eval (planarArgument t z) ∂μ := by
  have hd := (trace_pencil_diff A Y n).sub (trace_pencil_diff A D n)
  exact congrFun (complex_eq_of_real hd ((differentiable_id.pow 2).mul
    (planar_integral_diff hs _)) (h n)) t

theorem RealPlanarMoments.at_I (h : RealPlanarMoments A Y D μ)
    (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) :
    PlanarIdentity (A + I • Y) (A + I • D) μ := by
  have hi (q : ℂ[X]) : Integrable (fun z => q.derivative.derivative.eval z) μ :=
    planar_integrable hs q.derivative.derivative.continuous
  have he (z : ℂ) : planarArgument I z = z := by
    rw [planarArgument, mul_comm I, Complex.re_add_im]
  intro p
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, trace_add, eval_add]
    rw [integral_add (hi p) (hi q)]
    linear_combination hp + hq
  | monomial n a =>
    have hn := h.complex hs n I
    simp only [I_sq, he, neg_one_mul] at hn
    simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
      derivative_C_mul, eval_mul, eval_C]
    rw [integral_const_mul, ← mul_sub, hn, mul_neg]

omit [Fintype ι] [DecidableEq ι] [IsFiniteMeasure μ] in
theorem theoremOne_of_real_planar
    (hp : ∀ {J : Type} [Fintype J] [DecidableEq J] (b : J → ℝ)
      (_ : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (Y : Matrix J J ℂ), Y.IsHermitian →
      ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ (μ : Measure ℂ) (M : ℝ),
        IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ stripCompact ρ M) ∧
        RealPlanarMoments ((ρ : ℂ) • realDiag b) Y (pinch b Y) μ) :
    TheoremOne := by
  apply theoremOne_of_planar
  intro J _ _ b hb Y hy r hr
  obtain ⟨μ,M,hμ,hs,h⟩ := hp b hb Y hy r hr
  exact ⟨μ,M,hμ,hs,h.at_I hs⟩

end Vienna27B
