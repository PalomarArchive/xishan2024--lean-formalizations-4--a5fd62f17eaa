module

public import Vienna27B.CoefficientSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

def bernsteinKernel (d k : ℕ) (x : ℝ) : ℝ :=
  (d.choose k : ℝ) * x^k * (1-x)^(d-k)

def bernsteinMean (d k : ℕ) (f : ℝ → ℝ) : ℝ :=
  (d : ℝ) * ∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * f x

theorem beta_polynomial (m n : ℕ) :
    (∫ x in Ioo (0 : ℝ) 1, x^m * (1-x)^n) =
      (m.factorial : ℝ) * n.factorial / (m+n+1).factorial := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have h := Complex.betaIntegral_eq_Gamma_mul_div (m+1) (n+1) (by simp; positivity)
    (by simp; positivity)
  rw [show (m : ℂ)+1+(n+1) = ((m+n+1 : ℕ) : ℂ)+1 by push_cast; ring,
    Complex.Gamma_nat_eq_factorial, Complex.Gamma_nat_eq_factorial,
    Complex.Gamma_nat_eq_factorial, Complex.betaIntegral] at h
  simpa using h

theorem bernstein_moment (hk : k ≤ d) (p : ℕ) :
    bernsteinMean d k (fun x => (1-x)^p) = moment d k p := by
  have he (x : ℝ) : bernsteinKernel d k x * (1-x)^p =
      (d.choose k : ℝ) * (x^k * (1-x)^(d-k+p)) := by
    rw [bernsteinKernel, pow_add]; ring
  unfold bernsteinMean
  simp_rw [he]
  rw [integral_const_mul, beta_polynomial, Nat.cast_choose _ hk,
    show k + (d-k+p)+1 = d+1+p by omega, ← Nat.factorial_mul_ascFactorial,
    ← Nat.factorial_mul_ascFactorial (d+1) p, Nat.factorial_succ, moment,
    rise_factorial, rise_factorial]
  have h₁ : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0 : ℝ) < (d-k).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₃ : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₄ : (0 : ℝ) < (d+2).ascFactorial p := by exact_mod_cast Nat.ascFactorial_pos _ _
  push_cast
  field_simp

theorem bernstein_pole (hk : k < d) :
    bernsteinMean d k (fun x => 1/(1-x)) = (d : ℝ)/((d : ℝ)-k) := by
  have he : (∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * (1/(1-x))) =
      ∫ x in Ioo (0 : ℝ) 1, (d.choose k : ℝ) * (x^k * (1-x)^(d-k-1)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hp := sub_pos.mpr hx.2
    rw [bernsteinKernel, show d-k = d-k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
    field_simp
  have hf : (d-k).factorial = (d-k)*(d-k-1).factorial := by
    conv_lhs => rw [show d-k = (d-k-1)+1 by omega, Nat.factorial_succ]
    rw [show d-k-1+1 = d-k by omega]
  have h₁ : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₂ : (0 : ℝ) < (d-k-1).factorial := by exact_mod_cast Nat.factorial_pos _
  have h₃ : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos _
  have h₄ : (0 : ℝ) < (d : ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  rw [bernsteinMean, he, integral_const_mul, beta_polynomial, Nat.cast_choose _ hk.le,
    show k+(d-k-1)+1 = d by omega, hf, Nat.cast_mul, Nat.cast_sub hk.le]
  field_simp

end Vienna27B.RationalCertificate
