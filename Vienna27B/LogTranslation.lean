module

public import Vienna27B.PencilCauchy

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Real Topology

namespace Vienna27B

def pencilDecay (s : ℝ) :=
  if |s| ≤ 1 then |s| ^ (-(3/4:ℝ)) else |s| ^ (-(3/2:ℝ))

theorem pencilDecay_nonneg (s : ℝ) : 0 ≤ pencilDecay s := by
  unfold pencilDecay
  split <;> positivity

theorem pencilDecay_integrable : Integrable pencilDecay := by
  let f := fun s : ℝ => (Ioc (0:ℝ) 1).indicator (fun t => t ^ (-(3/4:ℝ))) s +
    (Ioi (1:ℝ)).indicator (fun t => t ^ (-(3/2:ℝ))) s
  have hf : Integrable f := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(3/4:ℝ))) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    exact (hi.integrable_indicator measurableSet_Ioc).add
      ((integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi)
  have he (s : ℝ) (hs : 0 < s) : f s = pencilDecay s ∧ f (-s) = 0 := by
    rcases le_or_gt s 1 with h|h
    · simp [f, pencilDecay, abs_of_pos hs, hs, h, not_lt.mpr h, not_lt.mpr (neg_nonpos.mpr hs.le),
        show ¬ 1 < -s by linarith]
    · simp [f, pencilDecay, abs_of_pos hs, hs, h, not_le.mpr h, not_lt.mpr (neg_nonpos.mpr hs.le),
        show ¬ 1 < -s by linarith]
  apply (hf.add hf.comp_neg).congr
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs
  simp only [Pi.add_apply]
  rcases hs.lt_or_gt with h|h
  · have hh := he (-s) (neg_pos.mpr h)
    rw [neg_neg] at hh
    simp [hh.1, hh.2, pencilDecay]
  · simp [(he s h).1, (he s h).2]

theorem log_add_one_bound {u : ℝ} (hu : 0 ≤ u) :
    log (1+u) ≤ 4 * u ^ (3/4:ℝ) := by
  rcases eq_or_lt_of_le hu with he|hu'
  · simp [← he]
  rcases le_or_gt u 1 with h|h
  · have hh := Real.rpow_le_rpow_of_exponent_ge hu' h (show (3/4:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at hh
    linarith [log_le_sub_one_of_pos (show 0 < 1+u by positivity)]
  · have hh := Real.rpow_le_rpow (show 0 ≤ 1+u by positivity)
      (show 1+u ≤ 2*u by linarith) (show (0:ℝ) ≤ 3/4 by norm_num)
    rw [Real.mul_rpow (by norm_num) hu] at hh
    have h₂ := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num)
      (show (3/4:ℝ) ≤ 1 by norm_num)
    rw [Real.rpow_one] at h₂
    linarith [Real.rpow_nonneg hu (3/4:ℝ), log_le_rpow_div (show 0 ≤ 1+u by positivity) (show (0:ℝ) < 3/4 by norm_num),
      mul_le_mul_of_nonneg_right h₂ (Real.rpow_nonneg hu (3/4))]

theorem log_distance_bound {a u v : ℝ} (ha : a ≠ u) (hb : a ≠ v) :
    log (a-u) - log (a-v) ≤ 4 * |u-v| ^ (3/4:ℝ) * |a-v| ^ (-(3/4:ℝ)) := by
  have hv := abs_pos.mpr (sub_ne_zero.mpr hb)
  have hu := abs_pos.mpr (sub_ne_zero.mpr ha)
  rw [← log_abs (a-u), ← log_abs (a-v), ← log_div hu.ne' hv.ne']
  have ht : |a-u| / |a-v| ≤ 1 + |u-v| / |a-v| := by
    rw [← div_self hv.ne', ← add_div, abs_sub_comm u v]
    exact div_le_div_of_nonneg_right (abs_sub_le _ _ _) hv.le
  refine (Real.log_le_log (by positivity) ht).trans ((log_add_one_bound (by positivity)).trans_eq ?_)
  rw [Real.div_rpow (abs_nonneg _) hv.le, Real.rpow_neg hv.le]
  ring

variable {R : ℝ}

def logEnvelope (R x a : ℝ) := cauchyWeight R a + R⁻¹ * pencilDecay (a-x)

theorem logEnvelope_integrable (hr : 0 < R) (x : ℝ) : Integrable (logEnvelope R x) :=
  (cauchyWeight_integrable hr).add ((pencilDecay_integrable.comp_sub_right x).const_mul _)

theorem logEnvelope_integral (hr : 0 < R) (x : ℝ) :
    (∫ a, logEnvelope R x a) = π + R⁻¹ * ∫ t, pencilDecay t := by
  unfold logEnvelope
  rw [integral_add (cauchyWeight_integrable hr)
    ((pencilDecay_integrable.comp_sub_right x).const_mul R⁻¹), cauchyWeight_integral hr,
    integral_const_mul, integral_sub_right_eq_self]

theorem logEnvelope_bound (hr : 0 < R) (a x : ℝ) :
    cauchyWeight R a * |a-x| ^ (-(3/4:ℝ)) ≤ logEnvelope R x a := by
  unfold logEnvelope
  by_cases h : |a-x| ≤ 1
  · rw [pencilDecay, ite_eq_left h]
    refine le_add_of_nonneg_of_le (cauchyWeight_pos hr _).le
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [cauchyWeight, div_le_iff₀ (by positivity)]
    field_simp
    nlinarith [sq_nonneg a]
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (pencilDecay_nonneg _))
    apply mul_le_of_le_one_right (cauchyWeight_pos hr _).le
    exact Real.rpow_le_one_of_one_le_of_nonpos (le_of_not_ge h) (by norm_num)

def translationBound (R : ℝ) := 8 * (π + R⁻¹ * ∫ t, pencilDecay t)

theorem translationBound_nonneg (hr : 0 < R) : 0 ≤ translationBound R := by
  have hh : 0 ≤ ∫ s, pencilDecay s := integral_nonneg (fun s => pencilDecay_nonneg s)
  unfold translationBound
  positivity

theorem log_translation (hr : 0 < R) (u v : ℝ) :
    (∫ a, ‖cauchyWeight R a * (log (a-u) - log (a-v))‖) ≤
      translationBound R * |u-v| ^ (3/4:ℝ) := by
  let L := 4 * |u-v| ^ (3/4:ℝ)
  have hL : 0 ≤ L := by unfold L; positivity
  have hi : Integrable (fun a => cauchyWeight R a * (log (a-u) - log (a-v))) := by
    simp_rw [mul_sub]
    exact (cauchy_log hr u).1.sub (cauchy_log hr v).1
  have he := (logEnvelope_integrable hr u).add (logEnvelope_integrable hr v)
  refine (integral_mono_ae hi.norm (he.const_mul L) ?_).trans_eq ?_
  · filter_upwards [show ∀ᵐ a : ℝ, a ≠ u by simp [ae_iff],
      show ∀ᵐ a : ℝ, a ≠ v by simp [ae_iff]] with a hu hv
    have hh (x : ℝ) : 0 ≤ logEnvelope R x a := (mul_nonneg (cauchyWeight_pos hr _).le
      (by positivity)).trans (logEnvelope_bound hr a x)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_le]
    have h₁ := mul_le_mul_of_nonneg_left (log_distance_bound hu hv) (cauchyWeight_pos hr a).le
    have h₂ := mul_le_mul_of_nonneg_left (log_distance_bound hv hu) (cauchyWeight_pos hr a).le
    rw [abs_sub_comm v u] at h₂
    change _ ≤ _ * (L * _) at h₁ h₂
    constructor
    · linarith [mul_le_mul_of_nonneg_left (logEnvelope_bound hr a u) hL, mul_nonneg hL (hh v)]
    · linarith [mul_le_mul_of_nonneg_left (logEnvelope_bound hr a v) hL, mul_nonneg hL (hh u)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add (logEnvelope_integrable hr u) (logEnvelope_integrable hr v),
      logEnvelope_integral hr, logEnvelope_integral hr]
    unfold L translationBound
    ring

end Vienna27B
