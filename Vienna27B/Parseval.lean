module

public import Vienna27B.DiscreteFourier

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace Vienna27B

private theorem phase_orthogonality_translate {d : ℕ} (a b j : Fin d) :
    ∑ k : Fin d, phase
      (2 * Real.pi * ((b.val : ℝ) - a.val) * ((k.val : ℝ) - j.val) / d) =
      if a = b then (d : ℂ) else 0 := by
  rw [show (∑ k : Fin d, phase
          (2 * Real.pi * ((b.val : ℝ) - a.val) * ((k.val : ℝ) - j.val) / d)) =
      phase (-(2 * Real.pi * ((b.val : ℝ) - a.val) * j.val / d)) *
        ∑ k : Fin d, phase (2 * Real.pi * ((b.val : ℝ) - a.val) * k.val / d) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [← phase_add]
    congr 1
    ring]
  rw [phase_orthogonality]
  by_cases h : a = b
  · subst b
    simp [phase_zero]
  · simp [h, Ne.symm h]

private theorem outcomeTransform_mul_star_expanded {d n : ℕ} (M : POVM n d) (m : ℝ) :
    (outcomeTransform M m * (outcomeTransform M m)ᴴ).trace =
      ∑ a : Fin d, ∑ b : Fin d,
        phase (2 * Real.pi * ((b.val : ℝ) - a.val) * m / d) *
          (M.effect a * M.effect b).trace := by
  unfold outcomeTransform
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    fun b => (M.positive b).isHermitian.eq, phase_star]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← mul_assoc, ← phase_add]
  congr 2
  ring

theorem outcomeTransform_parseval {d n : ℕ} (M : POVM n d) (j : Fin d) :
    ∑ k : Fin d,
      (outcomeTransform M ((k.val : ℝ) - j.val) *
        (outcomeTransform M ((k.val : ℝ) - j.val))ᴴ).trace =
      (d : ℂ) * ∑ a : Fin d, (M.effect a * M.effect a).trace := by
  simp_rw [outcomeTransform_mul_star_expanded]
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, phase_orthogonality_translate, ite_mul, zero_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The sum over all ordered Fourier frequency pairs with one frequency fixed. -/
theorem FourierSupport_parseval {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    ∑ k : Fin d, (FourierSupport P j * FourierSupport P k).trace =
      (d : ℂ) * ∑ t : Fin 4, ∑ a : Fin d, ((P t).effect a * (P t).effect a).trace := by
  simp_rw [FourierSupport_overlap]
  rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => outcomeTransform_parseval (P t) j


private theorem sum_effect_trace {n d : ℕ} (M : POVM n d) :
    ∑ a, (M.effect a).trace.re = (n : ℝ) := by
  rw [← Complex.re_sum, ← trace_sum, M.complete, trace_one]
  simp

theorem nonprojectivity_trace {n d : ℕ} (P : Strategy n d) :
    nonprojectivity P = (4 * n : ℝ) -
      ∑ t : Fin 4, ∑ a : Fin d, ((P t).effect a * (P t).effect a).trace.re := by
  unfold nonprojectivity
  simp only [trace_sub, Complex.sub_re, Finset.sum_sub_distrib, sum_effect_trace]
  simp [Finset.sum_const, nsmul_eq_mul]

/-- The unnormalized support trace deficits recover the POVM projection defect. -/
theorem FourierSupport_defect {n d : ℕ} (P : Strategy n d) :
    (∑ j : Fin d, ∑ k : Fin d,
      ((4 * n : ℝ) - (FourierSupport P j * FourierSupport P k).trace.re)) =
      (d : ℝ) ^ 2 * nonprojectivity P := by
  have he (j : Fin d) :
        (∑ k : Fin d, (FourierSupport P j * FourierSupport P k).trace.re) =
        (d : ℝ) * ∑ t : Fin 4, ∑ a : Fin d, ((P t).effect a * (P t).effect a).trace.re := by
    rw [← Complex.re_sum, FourierSupport_parseval]
    simp
  simp_rw [Finset.sum_sub_distrib, he]
  simp only [nonprojectivity_trace, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  ring


def normalizedSupportDefect {n d : ℕ} (P : Strategy n d) (j k : Fin d) : ℝ :=
  1 - (FourierSupport P j * FourierSupport P k).trace.re / (4 * n)

theorem normalizedSupportDefect_symm {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    normalizedSupportDefect P j k = normalizedSupportDefect P k j := by
  unfold normalizedSupportDefect
  rw [trace_mul_comm]

theorem normalizedSupportDefect_diagonal {n d : ℕ} (hn : 0 < n) (P : Strategy n d)
    (j : Fin d) : normalizedSupportDefect P j j = 0 := by
  have h : FourierSupport P j * FourierSupport P j = FourierSupport P j := by
    unfold FourierSupport cycleSupport
    rw [band_mul]
    change band id _ = band id _
    congr 1
    funext t
    exact rangeProjection_sq (P t) (fun a => phase (-2 * Real.pi * j.val * a.val / d))
      (fun _ => phase_unit _)
  rw [normalizedSupportDefect, h, FourierSupport_trace]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [hn', Complex.mul_re]

theorem sum_pair_split {d : ℕ} (f : Fin d → Fin d → ℝ)
    (hs : ∀ j k, f j k = f k j) (hz : ∀ j, f j j = 0) :
    (∑ j : Fin d, ∑ k : Fin d, f j k) =
      2 * ∑ j : Fin d, ∑ k : Fin d, if j < k then f j k else 0 := by
  calc
    _ = ∑ j : Fin d, ∑ k : Fin d,
        ((if j < k then f j k else 0) + (if k < j then f j k else 0)) := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rcases lt_trichotomy j k with h | rfl | h
      · simp [h, not_lt_of_gt h]
      · simp [hz]
      · simp [h, not_lt_of_gt h]
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      have h : (∑ j : Fin d, ∑ k : Fin d, if k < j then f j k else 0) =
          ∑ j : Fin d, ∑ k : Fin d, if j < k then f j k else 0 := by
        rw [Finset.sum_comm]
        simp_rw [hs]
      rw [h, two_mul]

/-- The exact unordered pair identity used in the defect estimate. -/
theorem normalizedSupportDefect_pair_sum {n d : ℕ} (hn : 0 < n) (P : Strategy n d) :
    (∑ j : Fin d, ∑ k : Fin d, if j < k then normalizedSupportDefect P j k else 0) =
      (d : ℝ) ^ 2 * nonprojectivity P / (8 * n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have he (j k : Fin d) : normalizedSupportDefect P j k =
      ((4 * n : ℝ) - (FourierSupport P j * FourierSupport P k).trace.re) / (4 * n) := by
    unfold normalizedSupportDefect
    rw [sub_div, div_self (by positivity : (4 * n : ℝ) ≠ 0)]
  have h := sum_pair_split (normalizedSupportDefect P) (normalizedSupportDefect_symm P)
    (normalizedSupportDefect_diagonal hn P)
  simp_rw [he, ← Finset.sum_div] at h
  rw [FourierSupport_defect] at h
  have h' :
      (∑ j : Fin d, ∑ k : Fin d, if j < k then normalizedSupportDefect P j k else 0) =
        ((d : ℝ) ^ 2 * nonprojectivity P / (4 * n)) / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    rw [mul_comm]
    simpa only [he] using h.symm
  rw [h']
  ring

end Vienna27B
