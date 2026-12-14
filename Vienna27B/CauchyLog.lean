module

public import Vienna27B.PlanarParameter
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Real

namespace Vienna27B

def cauchyWeight (R a : ℝ) := R / (R^2 + a^2)

variable {R : ℝ}

theorem cauchyWeight_pos (hr : 0 < R) (a : ℝ) : 0 < cauchyWeight R a := by
  unfold cauchyWeight
  positivity

theorem cauchy_change (hr : 0 < R) (f : ℝ → ℝ) :
    (Integrable (fun a => cauchyWeight R a * f a) ↔
      IntervalIntegrable (fun t => f (R*tan t)) volume (-(π/2)) (π/2)) ∧
    (∫ a, cauchyWeight R a * f a) = ∫ t in -(π/2)..π/2, f (R*tan t) := by
  let s := Ioo (-(π/2)) (π/2)
  let g := fun t => R * tan t
  have hg : InjOn g s := fun _ hx _ hy he =>
    strictMonoOn_tan.injOn hx hy (mul_left_cancel₀ hr.ne' he)
  have hi : g '' s = univ := by
    refine eq_univ_of_forall fun a => ⟨arctan (a/R), arctan_mem_Ioo _, ?_⟩
    simp [g, mul_div_cancel₀ _ hr.ne']
  have hd : ∀ t ∈ s, HasDerivWithinAt g (R*(1/cos t ^2)) s t :=
    fun t ht => ((hasDerivAt_tan (cos_pos_of_mem_Ioo ht).ne').const_mul R).hasDerivWithinAt
  let h := fun a => cauchyWeight R a * f a
  have he : (fun t => |R*(1/cos t ^2)| • h (g t)) =ᵐ[volume.restrict s]
      (fun t => f (R*tan t)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (show MeasurableSet s from measurableSet_Ioo)]
      with t ht
    have hc := cos_pos_of_mem_Ioo ht
    have hw : R*(1/cos t ^2) * cauchyWeight R (g t) = 1 := by
      unfold cauchyWeight g
      rw [tan_eq_sin_div_cos]
      field_simp
      nlinarith [sin_sq_add_cos_sq t]
    rw [smul_eq_mul, abs_of_pos (by positivity)]
    unfold h
    rw [← mul_assoc, hw, one_mul]
  have hs : volume.restrict s = volume.restrict (Ioc (-(π/2)) (π/2)) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hl : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have h₁ := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hd hg h
  have h₂ := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hg h
  rw [hi, integrableOn_univ, IntegrableOn, integrable_congr he, hs] at h₁
  rw [hi, setIntegral_univ, integral_congr_ae he, hs] at h₂
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl, intervalIntegral.integral_of_le hl]
  exact ⟨h₁,h₂⟩

theorem cauchyWeight_integrable (hr : 0 < R) : Integrable (cauchyWeight R) := by
  simpa using (cauchy_change hr (fun _ => 1)).1.mpr intervalIntegrable_const

theorem cauchyWeight_integral (hr : 0 < R) : (∫ a, cauchyWeight R a) = π := by
  simpa [intervalIntegral.integral_const, show π/2 - -(π/2) = π by ring] using
    (cauchy_change hr (fun _ => 1)).2

theorem log_sin_translate (b : ℝ) :
    (∫ t in -(π/2)..π/2, log (sin (t-b))) = ∫ t in -(π/2)..π/2, log (cos t) := by
  have hp : Function.Periodic (log ∘ sin) π := fun t => by simp [sin_add_pi]
  have he := hp.intervalIntegral_add_eq (-(π/2)-b) (-(π/2)+π/2)
  rw [show -(π/2)-b+π = π/2-b by ring, show -(π/2)+π/2+π = π/2+π/2 by ring,
    ← intervalIntegral.integral_comp_sub_right, ← intervalIntegral.integral_comp_add_right] at he
  simpa only [Function.comp_apply, sin_add_pi_div_two] using he

theorem cauchy_log (hr : 0 < R) (u : ℝ) :
    Integrable (fun a => cauchyWeight R a * log (a-u)) ∧
    (∫ a, cauchyWeight R a * log (a-u)) = π * log ‖(u:ℂ) + R*Complex.I‖ := by
  let b := arctan (u/R)
  let D := ‖(u:ℂ) + R*Complex.I‖
  have hD : D = R / cos b := by
    simp [D, b, Complex.norm_eq_sqrt_sq_add_sq, cos_arctan]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hc : 0 < cos b := cos_arctan_pos _
  have hp : 0 < D := by rw [hD]; positivity
  have he : (fun t => log (R*tan t-u)) =ᵐ[volume.restrict (Ioc (-(π/2)) (π/2))]
      (fun t => log D + log (sin (t-b)) - log (cos t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hb : ∀ᵐ t : ℝ, t ≠ b := by simp [ae_iff]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo, ae_restrict_of_ae hb]
      with t ht ht'
    have ht0 := cos_pos_of_mem_Ioo ht
    have hne : R*tan t-u ≠ 0 := by
      intro h
      apply ht'
      apply strictMonoOn_tan.injOn ht (arctan_mem_Ioo (u/R))
      rw [tan_arctan, eq_div_iff hr.ne', mul_comm]
      exact sub_eq_zero.mp h
    have he' : R*tan t-u = D * sin (t-b) / cos t := by
      have hu : u = R * (sin b / cos b) := by
        rw [← tan_eq_sin_div_cos]
        simp [b, mul_div_cancel₀ _ hr.ne']
      rw [hD, sin_sub, tan_eq_sin_div_cos, hu]
      field_simp
    have hn : sin (t-b) ≠ 0 := by intro h; simp [he', h] at hne
    rw [he', log_div (mul_ne_zero hp.ne' hn) ht0.ne', log_mul hp.ne' hn]
  have hl : -(π/2) ≤ π/2 := by linarith [pi_pos]
  have hi : IntervalIntegrable (fun t => log (sin (t-b))) volume (-(π/2)) (π/2) := by
    simpa using (intervalIntegrable_log_sin (a := -(π/2)-b) (b := π/2-b)).comp_sub_right b
  have hj : IntervalIntegrable (fun t => log (cos t)) volume (-(π/2)) (π/2) :=
    intervalIntegrable_log_cos
  rw [(cauchy_change hr (fun a => log (a-u))).1, (cauchy_change hr (fun a => log (a-u))).2]
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hl, IntegrableOn, integrable_congr he]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hl).mp
      ((intervalIntegrable_const.add hi).sub hj)
  · rw [intervalIntegral.integral_of_le hl, integral_congr_ae he,
      ← intervalIntegral.integral_of_le hl, intervalIntegral.integral_sub
        (intervalIntegrable_const.add hi) hj, intervalIntegral.integral_add intervalIntegrable_const hi,
      intervalIntegral.integral_const, log_sin_translate, add_sub_cancel_right, smul_eq_mul,
      show π/2 - -(π/2) = π by ring]

end Vienna27B
