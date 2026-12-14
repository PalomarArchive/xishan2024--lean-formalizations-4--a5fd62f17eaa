module

public import Vienna27B.BoundaryDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace Vienna27B

/-- The twisted geometric kernel used in the negative-frequency summation. -/
def abelPartitionKernel (r x : ℝ) : ℂ :=
  4 * phase (Real.pi * x / 2) / (1 - (r : ℂ) * phase (2 * Real.pi * x))

theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

/-- Exact geometric expansion of the Abel kernel. -/
theorem hasSum_abelPartitionKernel {r x : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ => 4 * phase (Real.pi * x / 2) * (r : ℂ)^j *
      phase (2 * Real.pi * x * j)) (abelPartitionKernel r x) := by
  have h : ‖(r : ℂ) * phase (2 * Real.pi * x)‖ < 1 := by
    simpa [norm_mul, norm_phase] using hr
  have hg := (hasSum_geometric_of_norm_lt_one h).mul_left (4 * phase (Real.pi * x / 2))
  have he (j : ℕ) : 4 * phase (Real.pi * x / 2) * (r : ℂ)^j *
      phase (2 * Real.pi * x * j) = 4 * phase (Real.pi * x / 2) *
        ((r : ℂ) * phase (2 * Real.pi * x))^j := by
    rw [phase_nat_mul, mul_pow, mul_assoc]
  rw [show (fun j : ℕ => 4 * phase (Real.pi * x / 2) * (r : ℂ)^j *
    phase (2 * Real.pi * x * j)) = fun j => 4 * phase (Real.pi * x / 2) *
      ((r : ℂ) * phase (2 * Real.pi * x))^j from funext he]
  change HasSum _ (4 * phase (Real.pi*x/2) / (1 - (r : ℂ) * phase (2 * Real.pi*x)))
  rw [div_eq_mul_inv (4 * phase (Real.pi*x/2))]
  exact hg

private theorem abel_den_at_one_ne_zero {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    1 - phase (2 * Real.pi * x) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (phase_eq_one_iff _).mp (sub_eq_zero.mp h).symm
  have h' : x = (m : ℝ) := mul_left_cancel₀ (by positivity : (2 * Real.pi) ≠ 0) hm
  have h₀ : (0 : ℤ) < m := by exact_mod_cast h' ▸ hx₀
  have h₁ : (m : ℤ) < 1 := by exact_mod_cast h' ▸ hx₁
  omega

/-- The Abel kernel tends to the claimed real/imaginary secant boundary
kernel at every point strictly between the endpoints. -/
theorem tendsto_abelPartitionKernel {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1) :
    Tendsto (fun r : ℝ => abelPartitionKernel r x) (𝓝[Set.Iio 1] 1)
      (𝓝 ((Real.cos (Real.pi * x / 2) : ℂ)⁻¹ +
        Complex.I * (Real.cos (Real.pi * (1 - x) / 2) : ℂ)⁻¹)) := by
  have hcont : ContinuousAt (fun r : ℝ => abelPartitionKernel r x) 1 := by
    unfold abelPartitionKernel
    apply continuousAt_const.div
    · fun_prop
    · simpa using abel_den_at_one_ne_zero hx₀ hx₁
  have hlim : abelPartitionKernel 1 x =
      (Real.cos (Real.pi * x / 2) : ℂ)⁻¹ +
        Complex.I * (Real.cos (Real.pi * (1 - x) / 2) : ℂ)⁻¹ := by
    have h := phase_secant_kernel (Real.pi * x / 2) (by positivity)
      (by nlinarith [mul_lt_mul_of_pos_left hx₁ Real.pi_pos])
    unfold abelPartitionKernel
    rw [Complex.ofReal_one, one_mul,
      show 2 * Real.pi * x = 4*(Real.pi*x/2) by ring, h,
      show Real.pi * (1-x) / 2 = Real.pi/2 - Real.pi*x/2 by ring,
      Real.cos_pi_div_two_sub]
  rw [← hlim]
  exact hcont.continuousWithinAt

private theorem phase_re (x : ℝ) : (phase x).re = Real.cos x := by
  unfold phase
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_self, add_zero]

theorem abel_den_normSq (r x : ℝ) :
    Complex.normSq (1 - (r : ℂ) * phase (2 * Real.pi * x)) =
      (1-r)^2 + 4*r*(Real.sin (Real.pi*x))^2 := by
  rw [Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul, Complex.normSq_ofReal,
    Complex.normSq_eq_norm_sq, norm_phase, one_pow, mul_one, one_mul,
    Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, phase_re,
    show 2 * Real.pi * x = 2 * (Real.pi*x) by ring, Real.cos_two_mul]
  have h := Real.sin_sq_add_cos_sq (Real.pi*x)
  nlinarith

/-- The distance from the nearer endpoint controls the simple pole uniformly
in Abel radii at least one half. -/
theorem distance_to_endpoint_le_sin {x : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    2 * min x (1-x) ≤ Real.sin (Real.pi*x) := by
  by_cases hx : x ≤ 1/2
  · rw [min_eq_left (by linarith)]
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*x)
      (by nlinarith [mul_le_mul_of_nonneg_left hx Real.pi_pos.le])
    simpa only [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] using h
  · rw [min_eq_right (by linarith)]
    have hy : 0 ≤ 1 - x := by linarith
    have h := Real.mul_le_sin (by positivity : 0 ≤ Real.pi*(1-x))
      (by nlinarith [mul_le_mul_of_nonneg_left (show 1-x ≤ 1/2 by linarith) Real.pi_pos.le])
    have hh : Real.sin (Real.pi * (1-x)) = Real.sin (Real.pi*x) := by
      rw [show Real.pi*(1-x) = Real.pi-Real.pi*x by ring, Real.sin_pi_sub]
    rw [hh] at h
    simpa only [← mul_assoc, div_mul_cancel₀ _ Real.pi_ne_zero] using h

/-- Uniform pointwise majorant for the cross-interval Abel kernel after
multiplying by the available section length. -/
theorem abelPartitionKernel_section_bound {r x : ℝ} (hr : 1/2 ≤ r)
    (hx₀ : 0 < x) (hx₁ : x < 1) :
    min x (1-x) * ‖abelPartitionKernel r x‖ ≤ 2 := by
  let z : ℂ := 1 - (r : ℂ) * phase (2 * Real.pi * x)
  have hs : 0 ≤ Real.sin (Real.pi*x) := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by
    simpa using mul_lt_mul_of_pos_left hx₁ Real.pi_pos)).le
  have hsq : (Real.sin (Real.pi*x))^2 ≤ ‖z‖^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    change _ ≤ Complex.normSq (1 - (r : ℂ) * phase (2 * Real.pi * x))
    rw [abel_den_normSq]
    nlinarith [sq_nonneg (1-r), mul_nonneg (show 0 ≤ 4*r-1 by linarith)
      (sq_nonneg (Real.sin (Real.pi*x)))]
  have hs' : Real.sin (Real.pi*x) ≤ ‖z‖ := by
    nlinarith [norm_nonneg z]
  have hmin : 2 * min x (1-x) ≤ ‖z‖ := (distance_to_endpoint_le_sin hx₀.le hx₁.le).trans hs'
  have hz : 0 < ‖z‖ := by
    have hp : 0 < min x (1-x) := lt_min hx₀ (sub_pos.mpr hx₁)
    linarith
  unfold abelPartitionKernel
  change min x (1-x) * ‖4 * phase (Real.pi * x / 2) / z‖ ≤ 2
  rw [norm_div, norm_mul, norm_phase, mul_one]
  norm_num
  rw [← mul_div_assoc]
  apply (div_le_iff₀ hz).2
  linarith

end Vienna27B
