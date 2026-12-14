module

public import Vienna27B.GapFunctional
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Vienna27B

private theorem phase_cos_sin' (x : ℝ) :
    phase x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
  simpa [phase] using Complex.exp_mul_I (x : ℂ)

/-- Positivity of the real part of the strip secant, used in spectral pinching. -/
theorem strip_secant_real_pos (z : ℂ) (hz : |z.re| < 1) :
    0 < (Complex.cos ((Real.pi : ℂ) * z / 2))⁻¹.re := by
  let w : ℂ := (Real.pi : ℂ) * z / 2
  change 0 < (Complex.cos w)⁻¹.re
  have hw : w.re = Real.pi * z.re / 2 := by
    dsimp [w]
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, div_eq_mul_inv, ← Complex.ofReal_inv]
    simp [Complex.mul_re, div_eq_mul_inv, mul_assoc]
  have hc : 0 < Real.cos w.re := by
    rw [hw]
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · have h := mul_lt_mul_of_pos_left (abs_lt.mp hz).1 Real.pi_pos
      linarith
    · have h := mul_lt_mul_of_pos_left (abs_lt.mp hz).2 Real.pi_pos
      linarith
  have hr : (Complex.cos w).re = Real.cos w.re * Real.cosh w.im := by
    rw [Complex.cos_eq w, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, mul_one]
  have hr' : 0 < (Complex.cos w).re := hr ▸ mul_pos hc (Real.cosh_pos _)
  rw [Complex.inv_re]
  exact div_pos hr' (Complex.normSq_pos.mpr fun h => by simp [h] at hr')

private theorem cot_factor (y : ℝ) (h₀ : 0 < y) (h₁ : y < Real.pi) :
    (1 + Complex.I * (Real.cot y : ℂ)) * (1 - phase (2 * y)) = 2 := by
  have hs₀ := Real.sin_pos_of_pos_of_lt_pi h₀ h₁
  have hs : (Real.sin y : ℂ) ≠ 0 := by exact_mod_cast hs₀.ne'
  have hf : 1 - phase (2 * y) = phase y * (-2 * Complex.I * (Real.sin y : ℂ)) := by
    rw [two_mul, phase_add]
    have h1 : 1 = phase y * phase (-y) := by rw [← phase_add, add_neg_cancel, phase_zero]
    rw [h1, ← mul_sub]
    congr 1
    rw [phase_cos_sin' (-y), phase_cos_sin' y, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hf, phase_cos_sin', Real.cot_eq_cos_div_sin, Complex.ofReal_div]
  field_simp
  have hsc : (Real.cos y : ℂ)^2 + (Real.sin y : ℂ)^2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq y
  linear_combination (-Complex.I * (Real.cos y : ℂ) * (Real.sin y : ℂ) -
    (Real.cos y : ℂ)^2 - (Real.sin y : ℂ)^2) * Complex.I_sq + hsc

/-- The ordinary (nonregularized) cotangent kernel used after taking the Abel
boundary limit, split into two real secant weights. -/
theorem circularPartition_kernel (x : ℝ) (h₀ : 0 < x) (h₁ : x < 1) :
    2 * phase (Real.pi * x / 2) * (1 + Complex.I * (Real.cot (Real.pi * x) : ℂ)) =
      (Real.cos (Real.pi * x / 2) : ℂ)⁻¹ +
        Complex.I * (Real.cos (Real.pi * (1 - x) / 2) : ℂ)⁻¹ := by
  let y := Real.pi * x
  let a := y / 2
  have hy₀ : 0 < y := mul_pos Real.pi_pos h₀
  have hy₁ : y < Real.pi := by
    simpa [y] using mul_lt_mul_of_pos_left h₁ Real.pi_pos
  have ha₀ : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < Real.pi / 2 := by dsimp [a]; linarith
  have hc := cot_factor y hy₀ hy₁
  have hy4 : 2 * y = 4 * a := by dsimp [a]; ring
  rw [hy4] at hc
  have hne : 1 - phase (4 * a) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hc
    norm_num at hc
  have hsec := phase_secant_kernel a ha₀ ha₁
  have hsin : Real.cos (Real.pi * (1 - x) / 2) = Real.sin a := by
    rw [show Real.pi * (1 - x) / 2 = Real.pi / 2 - a by dsimp [a,y]; ring,
      Real.cos_pi_div_two_sub]
  rw [hsin, ← hsec]
  apply (eq_div_iff hne).mpr
  change 2 * phase a * (1 + Complex.I * (Real.cot y : ℂ)) * (1 - phase (4 * a)) = _
  rw [mul_assoc, hc]
  ring

def scalarReferenceAngle (m : ℤ) : ℝ := -Real.pi * (4 * (m : ℝ) + 1) / 2

/-- Fourier coefficient of the twisted scalar reference field. -/
def scalarReferenceCoefficient (m : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, phase (scalarReferenceAngle m * t)

private theorem oddFrequency_ne_zero (m : ℤ) : (4 * (m : ℝ) + 1) ≠ 0 := by
  exact_mod_cast (show (4 * m + 1 : ℤ) ≠ 0 by omega)

private theorem scalarReferenceAngle_ne_zero (m : ℤ) : scalarReferenceAngle m ≠ 0 := by
  unfold scalarReferenceAngle
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr Real.pi_ne_zero) (oddFrequency_ne_zero _))
    (by norm_num)

private theorem scalarReferenceAngle_phase (m : ℤ) : phase (scalarReferenceAngle m) = -Complex.I := by
  rw [show scalarReferenceAngle m = -(Real.pi / 2) + 2 * Real.pi * ((-m : ℤ) : ℝ) by
    unfold scalarReferenceAngle
    push_cast
    ring, phase_add_integer_turn, phase_cos_sin' (-(Real.pi / 2))]
  simp

theorem scalarReferenceCoefficient_exact (m : ℤ) :
    scalarReferenceCoefficient m = (-Complex.I - 1) / ((scalarReferenceAngle m : ℂ) * Complex.I) := by
  have hangle : (scalarReferenceAngle m : ℂ) ≠ 0 := by exact_mod_cast scalarReferenceAngle_ne_zero m
  have hne := mul_ne_zero hangle Complex.I_ne_zero
  unfold scalarReferenceCoefficient
  conv_lhs =>
    arg 1
    ext t
    change Complex.exp (((scalarReferenceAngle m * t : ℝ) : ℂ) * Complex.I)
    rw [Complex.ofReal_mul, mul_right_comm]
  rw [integral_exp_mul_complex hne, Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero,
    Complex.exp_zero]
  change (phase (scalarReferenceAngle m) - 1) / _ = _
  rw [scalarReferenceAngle_phase]

/-- Squared modulus of the scalar reference coefficient indexed by `m`. -/
theorem scalarReferenceCoefficient_energy (m : ℤ) :
    Complex.normSq (scalarReferenceCoefficient m) =
      8 / (Real.pi ^ 2 * (4 * (m : ℝ) + 1) ^ 2) := by
  rw [scalarReferenceCoefficient_exact, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_I, mul_one, Complex.normSq_ofReal]
  have hnorm : Complex.normSq (-Complex.I - 1) = 2 := by
    norm_num [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  rw [hnorm]
  unfold scalarReferenceAngle
  have hp := Real.pi_ne_zero
  have ho := oddFrequency_ne_zero m
  field_simp
  ring

end Vienna27B
