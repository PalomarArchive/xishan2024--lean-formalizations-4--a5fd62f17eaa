module

public import Vienna27B.SecantApproximation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

noncomputable section

open Complex Set Filter Polynomial MeasureTheory

namespace Vienna27B

theorem primitive_at_zero (p : ℂ[X]) :
    ∃ q : ℂ[X], q.derivative = p ∧ q.eval 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha,ha'⟩ := hp
    obtain ⟨b,hb,hb'⟩ := hq
    exact ⟨a+b, by rw [map_add, ha, hb], by rw [eval_add, ha', hb', add_zero]⟩
  | monomial n a =>
    have hn : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    refine ⟨monomial (n+1) (a/(n+1)), ?_, ?_⟩
    · rw [derivative_monomial_succ, div_mul_cancel₀ _ hn]
    · simp

theorem double_primitive (p : ℂ[X]) :
    ∃ q : ℂ[X], q.derivative.derivative = p ∧ q.derivative.eval 0 = 0 ∧
      q.eval 0 = stripConstant := by
  obtain ⟨a,ha,ha'⟩ := primitive_at_zero p
  obtain ⟨b,hb,hb'⟩ := primitive_at_zero a
  exact ⟨b + C (stripConstant : ℂ), by simp [hb,ha], by simp [hb,ha'], by simp [hb']⟩

def polyIntegrand (p : ℂ[X]) (z : ℂ) (t : ℝ) :=
  (1-(t : ℂ))*z^2*p.derivative.derivative.eval (t*z)

theorem polyIntegrand_continuous (p : ℂ[X]) (z : ℂ) :
    Continuous (polyIntegrand p z) := by
  unfold polyIntegrand
  exact Continuous.mul (by fun_prop)
    (p.derivative.derivative.continuous.comp (by fun_prop : Continuous (fun t : ℝ => (t : ℂ)*z)))

theorem polynomial_integral {p : ℂ[X]} (hp : p.derivative.eval 0 = 0)
    (hp' : p.eval 0 = stripConstant) (z : ℂ) :
    (∫ t in (0 : ℝ)..1, polyIntegrand p z t) = p.eval z - stripConstant := by
  let f := fun t : ℝ => p.eval (t*z) + (1-(t : ℂ))*z*p.derivative.eval (t*z)
  have hd (t : ℝ) : HasDerivAt f (polyIntegrand p z t) t := by
    have h := (hasDerivAt_id' (t : ℂ)).mul_const z
    have h₁ := ((p.hasDerivAt _).comp (t : ℂ) h).comp_ofReal
    have h₂ := ((p.derivative.hasDerivAt _).comp (t : ℂ) h).comp_ofReal
    have h₃ := (((hasDerivAt_id' (t : ℂ)).const_sub 1).mul_const z).comp_ofReal
    convert h₁.fun_add (h₃.fun_mul h₂) using 1
    · rfl
    · simp only [polyIntegrand, Function.comp_apply]
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((polyIntegrand_continuous p z).intervalIntegrable _ _)]
  simp [f, hp, hp']

def stripCompact (ρ M : ℝ) := Metric.closedBall (0 : ℂ) M ∩ {z : ℂ | |z.re| ≤ ρ}

theorem stripCompact_mem {ρ M : ℝ} {z : ℂ} :
    z ∈ stripCompact ρ M ↔ ‖z‖ ≤ M ∧ |z.re| ≤ ρ := by
  simp [stripCompact, Metric.mem_closedBall]

theorem stripCompact_scale {ρ M : ℝ} {z : ℂ} (hz : z ∈ stripCompact ρ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (t : ℂ)*z ∈ stripCompact ρ M := by
  obtain ⟨h₁,h₂⟩ := stripCompact_mem.mp hz
  rw [stripCompact_mem, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1,
    mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg ht.1]
  exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ht.2).trans h₁,
    (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans h₂⟩

theorem stripCompact_isCompact (ρ M : ℝ) : IsCompact (stripCompact ρ M) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_re.abs continuous_const)

theorem strip_poly_error {p : ℂ[X]} {ρ M ε : ℝ} (hr : ρ < 1)
    (hp : p.derivative.eval 0 = 0) (hp' : p.eval 0 = stripConstant)
    (he : ∀ z ∈ stripCompact ρ M, ‖-stripSec z - p.derivative.derivative.eval z‖ ≤ ε)
    {z : ℂ} (hz : z ∈ stripCompact ρ M) :
    |stripU z.re z.im - (p.eval z).re| ≤ M^2 * ε := by
  obtain ⟨hn,hx⟩ := stripCompact_mem.mp hz
  have hs := hx.trans_lt hr
  have hi := (stripIntegrand_continuous hs).intervalIntegrable_of_Icc
    (μ := volume) zero_le_one
  have hj := (polyIntegrand_continuous p z).intervalIntegrable (μ := volume) 0 1
  have ht : ‖∫ t in (0 : ℝ)..1, stripIntegrand z t - polyIntegrand p z t‖ ≤ M^2*ε := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans_eq
      (show M^2*ε*|1-(0 : ℝ)| = M^2*ε by simp)
    rw [uIoc_of_le zero_le_one]
    intro t ht
    rw [stripIntegrand, polyIntegrand, ← mul_sub, norm_mul, norm_mul, norm_pow,
      ← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (sub_nonneg.mpr ht.2)]
    exact mul_le_mul ((mul_le_of_le_one_left (sq_nonneg _) (by linarith [ht.1] : 1-t ≤ 1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (he _ (stripCompact_scale hz ⟨ht.1.le, ht.2⟩))
      (norm_nonneg _) (sq_nonneg _)
  rw [intervalIntegral.integral_sub hi hj, polynomial_integral hp hp'] at ht
  have ht' := (Complex.abs_re_le_norm _).trans ht
  rw [sub_re, sub_re, ofReal_re] at ht'
  rw [stripIntegral_eq hs]
  convert ht' using 2
  ring

theorem strip_polynomial_approximation {ρ M ε : ℝ} (hr : ρ < 1) (hr₀ : 0 ≤ ρ)
    (hm : 0 ≤ M) (hε : 0 < ε) :
    ∃ p : ℂ[X], p.eval 0 = stripConstant ∧
      (∀ z ∈ stripCompact ρ M, ‖-stripSec z - p.derivative.derivative.eval z‖ ≤ ε) ∧
      ∀ z ∈ stripCompact ρ M, |stripU z.re z.im - (p.eval z).re| ≤ M^2 * ε := by
  have : CompactSpace (stripCompact ρ M) :=
    isCompact_iff_compactSpace.mp (stripCompact_isCompact _ _)
  have hn : (stripCompact ρ M).Nonempty := ⟨0, by simp [stripCompact_mem,hm,hr₀]⟩
  obtain ⟨q,hq⟩ := secant_polynomial_approximation hn
    (fun z hz => (stripCompact_mem.mp hz).2.trans_lt hr) hε
  obtain ⟨p,hp,h₀,h₁⟩ := double_primitive (-q)
  have he (z : ℂ) (hz : z ∈ stripCompact ρ M) :
      ‖-stripSec z - p.derivative.derivative.eval z‖ ≤ ε := by
    rw [hp, eval_neg, neg_sub_neg, norm_sub_rev]
    exact (hq z hz).le
  exact ⟨p,h₁,he,fun _ hz => strip_poly_error hr h₀ h₁ he hz⟩

end Vienna27B
