module

public import Vienna27B.StripRoots
public import Vienna27B.StripReduction

@[expose] public section

noncomputable section

open Matrix Polynomial Complex MeasureTheory Set Filter
open scoped Matrix.Norms.Operator Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A D : Matrix ι ι ℂ} {ρ M : ℝ} {μ : Measure ℂ}

/-- The polynomial identity at the imaginary parameter, with the two real
coordinates of the planar measure identified with one complex number. -/
def PlanarIdentity (A D : Matrix ι ι ℂ) (μ : Measure ℂ) : Prop :=
  ∀ p : ℂ[X], (aeval A p).trace - (aeval D p).trace =
    -(∫ z, p.derivative.derivative.eval z ∂μ)

theorem spectralU_polynomial_limit {p : ℕ → ℂ[X]} {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, ∀ z ∈ stripCompact ρ M,
      |stripU z.re z.im - ((p n).eval z).re| ≤ M^2 * ε n)
    (hn : ‖A‖ ≤ M) (hr : ∀ z ∈ A.charpoly.roots, |z.re| ≤ ρ) :
    Tendsto (fun n => (aeval A (p n)).trace.re) atTop (𝓝 (spectralU A)) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n => (Fintype.card ι : ℝ) * (M^2 * ε n))
      (fun _ => norm_nonneg _) (fun n => ?_) ?_)
  · rw [norm_sub_rev, Real.norm_eq_abs]
    exact spectralU_approximation_on (hp n) hn hr
  · simpa only [mul_zero] using (he.const_mul (M^2)).const_mul (Fintype.card ι : ℝ)

theorem planar_polynomial_limit [IsFiniteMeasure μ] {p : ℕ → ℂ[X]} {ε : ℕ → ℝ}
    (he : Tendsto ε atTop (𝓝 0)) (h₁ : ρ < 1)
    (hp : ∀ n, ∀ z ∈ stripCompact ρ M, ‖-stripSec z - (p n).derivative.derivative.eval z‖ ≤ ε n)
    (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M) :
    Tendsto (fun n => ∫ z, (p n).derivative.derivative.eval z ∂μ) atTop
      (𝓝 (∫ z, -stripSec z ∂μ)) := by
  have hc : ContinuousOn stripSec (stripCompact ρ M) :=
    continuousOn_of_forall_continuousAt fun _ hz =>
      stripSec_continuous ((stripCompact_mem.mp hz).2.trans_lt h₁)
  have hi : Integrable stripSec μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact hc.integrableOn_compact (stripCompact_isCompact _ _)
  have hj (n : ℕ) : Integrable (fun z => (p n).derivative.derivative.eval z) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact (p n).derivative.derivative.continuous.continuousOn.integrableOn_compact
      (stripCompact_isCompact _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _)
      (g := fun n => ε n * μ.real univ) (fun n => ?_) ?_)
  · rw [norm_sub_rev, ← integral_sub (show Integrable (fun z => -stripSec z) μ from hi.neg) (hj n)]
    refine norm_integral_le_of_norm_le_const ?_
    exact hs.mono (fun z hz => hp n z hz)
  · simpa using he.mul_const (μ.real univ)

theorem PlanarIdentity.extend [IsFiniteMeasure μ] (h : PlanarIdentity A D μ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M)
    (hA : ‖A‖ ≤ M) (hD : ‖D‖ ≤ M) (hrA : ∀ z ∈ A.charpoly.roots, |z.re| ≤ ρ)
    (hrD : ∀ z ∈ D.charpoly.roots, |z.re| ≤ ρ) :
    spectralU A - spectralU D = (∫ z, stripSec z ∂μ).re := by
  let ε := fun n : ℕ => 1/((n : ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p _ hp hd using fun n => strip_polynomial_approximation h₁ h₀
    ((norm_nonneg _).trans hA) (show 0 < ε n by unfold ε; positivity)
  have hf := (spectralU_polynomial_limit he hd hA hrA).sub (spectralU_polynomial_limit he hd hD hrD)
  have hg := (planar_polynomial_limit he h₁ hp hs).neg
  rw [integral_neg, neg_neg] at hg
  refine tendsto_nhds_unique hf (((continuous_re.tendsto _).comp hg).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, ← h (p n), sub_re]

theorem PlanarIdentity.compare [IsFiniteMeasure μ] (h : PlanarIdentity A D μ)
    (h₀ : 0 ≤ ρ) (h₁ : ρ < 1) (hs : ∀ᵐ z ∂μ, z ∈ stripCompact ρ M)
    (hrA : ∀ z ∈ A.charpoly.roots, |z.re| ≤ ρ)
    (hrD : ∀ z ∈ D.charpoly.roots, |z.re| ≤ ρ) :
    spectralU D ≤ spectralU A := by
  let L := max M (max ‖A‖ ‖D‖)
  have hl : ∀ᵐ z ∂μ, z ∈ stripCompact ρ L := by
    filter_upwards [hs] with z hz
    obtain ⟨hn,hz'⟩ := stripCompact_mem.mp hz
    exact stripCompact_mem.mpr ⟨hn.trans (le_max_left _ _),hz'⟩
  rw [← sub_nonneg, h.extend h₀ h₁ hl ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _)) hrA hrD]
  have hi : Integrable stripSec μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hs]
    exact ContinuousOn.integrableOn_compact (stripCompact_isCompact _ _)
      (continuousOn_of_forall_continuousAt fun _ hz =>
        stripSec_continuous ((stripCompact_mem.mp hz).2.trans_lt h₁))
  have hr : (∫ z, stripSec z ∂μ).re = ∫ z, (stripSec z).re ∂μ := (integral_re hi).symm
  rw [hr]
  apply integral_nonneg_of_ae
  filter_upwards [hs] with z hz
  exact (strip_secant_real_pos z ((stripCompact_mem.mp hz).2.trans_lt h₁)).le

theorem strip_comparison_of_planar {b : ι → ℝ} {Y : Matrix ι ι ℂ}
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (hy : Y.IsHermitian)
    (hp : ∀ ρ ∈ Ioo (0 : ℝ) 1, ∃ (μ : Measure ℂ) (M : ℝ),
      IsFiniteMeasure μ ∧ (∀ᵐ z ∂μ, z ∈ stripCompact ρ M) ∧
      PlanarIdentity ((ρ : ℂ) • realDiag b + I • Y)
        ((ρ : ℂ) • realDiag b + I • pinch b Y) μ) :
    spectralU (realDiag b + I • pinch b Y) ≤ spectralU (realDiag b + I • Y) := by
  apply spectralU_boundary_comparison
  intro ρ hρ
  obtain ⟨μ,M,hμ,hs,h⟩ := hp ρ hρ
  exact h.compare hρ.1.le hρ.2 hs (diagonal_strip_roots hb hy hρ.1.le)
    (diagonal_strip_roots hb (pinch_hermitian b hy) hρ.1.le)

end Vienna27B
