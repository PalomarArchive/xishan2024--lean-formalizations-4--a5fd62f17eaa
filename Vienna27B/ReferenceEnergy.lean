module

public import Vienna27B.PartitionEnergy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace Vienna27B

def negativeReferenceRate (m : ℕ) : ℝ := Real.pi * (4 * (m+1 : ℕ) - 1) / 2

private theorem negativeReferenceRate_pos (m : ℕ) : 0 < negativeReferenceRate m := by
  unfold negativeReferenceRate
  have hm : (1 : ℝ) ≤ (m+1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  exact div_pos (mul_pos Real.pi_pos (by linarith)) (by norm_num)

theorem phase_negativeReferenceRate (m : ℕ) : phase (negativeReferenceRate m) = -Complex.I := by
  have he : negativeReferenceRate m = 2*Real.pi*(m+1 : ℕ) - Real.pi/2 := by
    unfold negativeReferenceRate
    ring
  rw [he, sub_eq_add_neg, phase_add, phase_nat_mul]
  have hp : phase (2*Real.pi) = 1 := by
    unfold phase
    push_cast
    rw [show 2 * (Real.pi : ℂ) * Complex.I = 2 * Real.pi * Complex.I by rfl,
      Complex.exp_two_pi_mul_I]
  rw [hp, one_pow, one_mul, ← phase_star]
  have hh : phase (Real.pi/2) = Complex.I := by
    unfold phase
    push_cast
    rw [show (Real.pi : ℂ) / 2 * Complex.I = Real.pi / 2 * Complex.I by rfl,
      Complex.exp_pi_div_two_mul_I]
  rw [hh]
  simp

theorem negativeFourierCoefficient_reference (m : ℕ) :
    negativeFourierCoefficient unitArcMeasure (fun t => phase (-(Real.pi*t/2))) m =
      (-Complex.I - 1) / ((negativeReferenceRate m : ℂ)*Complex.I) := by
  let a := negativeReferenceRate m
  have ha : ((a : ℂ)*Complex.I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (negativeReferenceRate_pos m).ne') Complex.I_ne_zero
  unfold negativeFourierCoefficient unitArcMeasure
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
  have he (t : ℝ) : phase (2*Real.pi*(m+1 : ℕ)*t)*phase (-(Real.pi*t/2)) =
      Complex.exp (((a : ℂ)*Complex.I)*(t : ℂ)) := by
    rw [← phase_add, show 2*Real.pi*(m+1 : ℕ)*t + -(Real.pi*t/2) = a*t by unfold a negativeReferenceRate; ring]
    unfold phase
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_exp_mul_complex ha]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  change (phase a - 1) / _ = _
  rw [phase_negativeReferenceRate]


/-- The exact negative-mode weight of the fixed support's scalar phase. -/
theorem negativeFourierCoefficient_reference_norm_sq (m : ℕ) :
    ‖negativeFourierCoefficient unitArcMeasure (fun t => phase (-(Real.pi*t/2))) m‖^2 =
      8 / (Real.pi^2 * (4 * (m+1 : ℕ) - 1)^2) := by
  have hnum : ‖-Complex.I - 1‖^2 = 2 := by
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  rw [negativeFourierCoefficient_reference, norm_div, div_pow, hnum, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (negativeReferenceRate_pos m)]
  unfold negativeReferenceRate
  rw [div_pow, mul_pow, div_div_eq_mul_div]
  norm_num


theorem negativeFourierCoefficient_steppedReference {n d : ℕ} (P : Strategy n d)
    (j : Fin d) (i k : Fin 4 × (Fin d × Fin n)) (m : ℕ) :
    negativeFourierCoefficient unitArcMeasure (fun x => steppedReferenceField P j x i k) m =
      negativeFourierCoefficient unitArcMeasure (fun t => phase (-(Real.pi*t/2))) m *
        FourierSupport P j i k := by
  simp only [negativeFourierCoefficient, steppedReferenceField, Matrix.smul_apply, smul_eq_mul,
    ← mul_assoc, integral_mul_const]

theorem negativeFrobeniusCoefficient_steppedReference {n d : ℕ} (P : Strategy n d)
    (j : Fin d) (m : ℕ) :
    (∑ i, ∑ k, star (negativeFourierCoefficient unitArcMeasure
      (fun x => steppedReferenceField P j x i k) m) *
      negativeFourierCoefficient unitArcMeasure (fun x => steppedReferenceField P j x i k) m) =
      (4*n) * ((8 / (Real.pi^2 * (4 * (m+1 : ℕ) - 1)^2) : ℝ) : ℂ) := by
  let c := negativeFourierCoefficient unitArcMeasure (fun t => phase (-(Real.pi*t/2))) m
  let Q := FourierSupport P j
  simp only [negativeFourierCoefficient_steppedReference]
  change (∑ i, ∑ k, star (c * Q i k) * (c * Q i k)) = _
  have he (i k : Fin 4 × (Fin d × Fin n)) :
      star (c * Q i k) * (c * Q i k) = (star c*c)*(star (Q i k)*Q i k) := by
    rw [star_mul']
    ring
  simp only [he, ← Finset.mul_sum]
  rw [← trace_pair_entries, (FourierSupport_positive P j).isHermitian.eq,
    FourierSupport_sq, FourierSupport_trace]
  have hc : star c * c = ((‖c‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.sq_norm]
  dsimp only [c] at hc
  rw [hc, negativeFourierCoefficient_reference_norm_sq, mul_comm]

end Vienna27B
