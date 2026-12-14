module

public import Vienna27B.Parseval

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Vienna27B

private theorem phase_ne_zero (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

private theorem phase_cos_sin (x : ℝ) :
    phase x = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I :=
  by simpa [phase] using Complex.exp_mul_I (x : ℂ)

private theorem phase_mul_neg (x : ℝ) : phase x * phase (-x) = 1 := by
  rw [← phase_add, add_neg_cancel, phase_zero]

/-- The complex inverse-geometric weight is the sum of the two secant weights
which multiply the real and imaginary transport correlations. -/
theorem phase_secant_kernel (x : ℝ) (hx : 0 < x) (hx' : x < Real.pi / 2) :
    4 * phase x / (1 - phase (4 * x)) =
      (Real.cos x : ℂ)⁻¹ + Complex.I * (Real.sin x : ℂ)⁻¹ := by
  have hco : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx'⟩
  have hsi : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have hc : (Real.cos x : ℂ) ≠ 0 := by exact_mod_cast hco.ne'
  have hs : (Real.sin x : ℂ) ≠ 0 := by exact_mod_cast hsi.ne'
  have hdouble : phase (2 * x) = phase x * phase x := by rw [two_mul, phase_add]
  have hfactor : 1 - phase (4 * x) =
      phase x * phase x * (-4 * Complex.I * (Real.sin x : ℂ) * (Real.cos x : ℂ)) := by
    have hh : phase (2 * x) * phase (2 * x) = phase (4 * x) := by
      rw [← phase_add]
      congr 1
      ring
    rw [← hh, ← phase_mul_neg (2 * x)]
    rw [← mul_sub, ← hdouble]
    congr 1
    rw [phase_cos_sin (-(2 * x)), phase_cos_sin (2 * x), Real.cos_neg, Real.sin_neg,
      Real.sin_two_mul]
    push_cast
    ring
  have hi := Complex.I_ne_zero
  have hden : 1 - phase (4 * x) ≠ 0 := by
    rw [hfactor]
    exact mul_ne_zero (mul_ne_zero (phase_ne_zero _) (phase_ne_zero _))
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hi) hs) hc)
  apply (div_eq_iff hden).mpr
  rw [hfactor]
  have hf : phase x * ((Real.cos x : ℂ)⁻¹ + Complex.I * (Real.sin x : ℂ)⁻¹) *
        (-4 * Complex.I * (Real.sin x : ℂ) * (Real.cos x : ℂ)) = 4 := by
    rw [phase_cos_sin]
    field_simp
    have hsc : (Real.cos x : ℂ)^2 + (Real.sin x : ℂ)^2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq x
    linear_combination (-Complex.I * (Real.cos x : ℂ) * (Real.sin x : ℂ) -
      (Real.cos x : ℂ)^2 - (Real.sin x : ℂ)^2) * Complex.I_sq + hsc
  calc
    _ = phase x * 4 := mul_comm _ _
    _ = phase x * (phase x * ((Real.cos x : ℂ)⁻¹ + Complex.I * (Real.sin x : ℂ)⁻¹) *
        (-4 * Complex.I * (Real.sin x : ℂ) * (Real.cos x : ℂ))) :=
      congrArg (phase x * ·) hf.symm
    _ = _ := by ring


/-- Transport correlations normalized by the common support rank. -/
def normalizedCorrelation {n d : ℕ} (P : Strategy n d) (j k : Fin d) : ℂ :=
  ((FourierTransport P j)ᴴ * FourierTransport P k).trace / (4 * n)

def frequencyAngle {d : ℕ} (j : Fin d) : ℝ := Real.pi * j.val / (2 * d)

def secantScore {d : ℕ} [NeZero d] (j : Fin d) (z : ℂ) : ℝ :=
  if j = 0 then 0 else (Real.cos (frequencyAngle j))⁻¹ * z.re -
    (Real.sin (frequencyAngle j))⁻¹ * z.im

private theorem frequencyAngle_bounds {d : ℕ} [NeZero d] {j : Fin d} (h : j ≠ 0) :
    0 < frequencyAngle j ∧ frequencyAngle j < Real.pi / 2 := by
  have hj : 0 < j.val := Nat.pos_of_ne_zero (fun hz => h (Fin.ext (by simpa using hz)))
  have hj' : (0 : ℝ) < j.val := by exact_mod_cast hj
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hlt : (j.val : ℝ) < d := by exact_mod_cast j.isLt
  refine ⟨by unfold frequencyAngle; positivity, ?_⟩
  apply (div_lt_iff₀ (by positivity : 0 < (2 * d : ℝ))).mpr
  calc
    Real.pi * (j.val : ℝ) < Real.pi * d :=
      mul_lt_mul_of_pos_left hlt Real.pi_pos
    _ = _ := by ring

private theorem geometric_weight_zero {d : ℕ} [NeZero d] :
    (∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * (0 : Fin d).val / d)) =
      (d : ℂ) * ((d : ℂ) - 1) / 2 := by
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, phase_zero, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (a : ℂ))]
  have h := Finset.sum_range_id_mul_two d
  have hc : (∑ a ∈ Finset.range d, (a : ℂ)) * 2 = (d : ℂ) * ((d - 1 : ℕ) : ℂ) := by
    simpa only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat] using
      congrArg (fun a : ℕ => (a : ℂ)) h
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)), Nat.cast_one] at hc
  exact (eq_div_iff (by norm_num)).2 hc

theorem bellValue_secantScore {n d : ℕ} [NeZero d] (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d) :
    bellValue P = 2 / ((d : ℝ) - 1) *
      ∑ j : Fin d, secantScore j (normalizedCorrelation P 0 j) := by
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hzero : phase (frequencyAngle (0 : Fin d)) * normalizedCorrelation P 0 0 = 1 := by
    unfold frequencyAngle normalizedCorrelation
    rw [normalizedTransport_fourier hd]
    simp only [finiteFourier, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, phase_zero, mul_one,
      ← Complex.ofReal_sum, residueProbability_total hn hd, Complex.ofReal_one]
  have hterm (j : Fin d) :
      ((phase (frequencyAngle j) * normalizedCorrelation P 0 j) *
        ∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * j.val / d)).re =
      (if j = 0 then (d : ℝ) * ((d : ℝ) - 1) / 2 else 0) -
        (d : ℝ) / 4 * secantScore j (normalizedCorrelation P 0 j) := by
    by_cases hj : j = 0
    · subst j
      rw [hzero, one_mul, geometric_weight_zero]
      simp [secantScore]
    · simp only [secantScore, hj, ite_false, zero_sub]
      rw [phase_weight_nonzero j hj]
      have hf : 2 * Real.pi * j.val / d = 4 * frequencyAngle j := by
        unfold frequencyAngle
        ring
      rw [hf]
      obtain ⟨hx, hy⟩ := frequencyAngle_bounds hj
      have hk := phase_secant_kernel (frequencyAngle j) hx hy
      have he :
          (phase (frequencyAngle j) * normalizedCorrelation P 0 j) *
              (-(d : ℂ) / (1 - phase (4 * frequencyAngle j))) =
          -(d : ℂ) / 4 *
            ((4 * phase (frequencyAngle j)) / (1 - phase (4 * frequencyAngle j))) *
              normalizedCorrelation P 0 j := by ring
      have hh : -(d : ℂ) / 4 = ((-(d : ℝ) / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [he, hk, ← Complex.ofReal_inv, ← Complex.ofReal_inv, hh]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      ring
  rw [bellValue_probability hn hd]
  have he : (d : ℝ) * (∑ a : Fin d, residueProbability P a * a.val) =
      (d : ℝ) * ((d : ℝ) - 1) / 2 -
      (d : ℝ) / 4 * (∑ j : Fin d, secantScore j (normalizedCorrelation P 0 j)) := by
    have hh := congrArg Complex.re (transport_firstMoment hd P)
    change _ = (∑ j : Fin d, (phase (frequencyAngle j) * normalizedCorrelation P 0 j) *
        ∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * j.val / d)).re at hh
    simp only [Complex.re_sum, hterm] at hh
    simpa [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_sum, Finset.sum_sub_distrib, ← Finset.mul_sum] using hh
  have hf := (eq_div_iff hd₀).2 (mul_comm (∑ a : Fin d, residueProbability P a * a.val) (d : ℝ) |>.trans he)
  rw [hf]
  field_simp
  ring

end Vienna27B
