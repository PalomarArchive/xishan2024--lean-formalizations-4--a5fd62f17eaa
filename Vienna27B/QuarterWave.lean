module

public import Vienna27B.QuarterMeasure

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Real

namespace Vienna27B

def quarterWave (f : ℝ → ℂ) (s : ℝ) : ℂ :=
  arcCircleMode 1 s * ∑ k : Fin 4, (quarterInterval k).indicator (fun t => f (4*t-k.val)) s

theorem quarterWave_eval (f : ℝ → ℂ) (k : Fin 4) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    quarterWave f (quarterParam k t) = arcCircleMode 1 (quarterParam k t) * f t := by
  have hk : quarterParam k t ∈ quarterInterval k := by
    change t ∈ quarterParam k ⁻¹' quarterInterval k
    rwa [quarter_preimage]
  unfold quarterWave
  rw [Finset.sum_eq_single k, indicator_of_mem hk, show 4*quarterParam k t - k.val = t by
    unfold quarterParam; ring]
  · intro l _ hl
    apply indicator_of_notMem
    intro h
    simp only [quarterInterval, mem_Ioc] at hk h
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · have hh : (l.val : ℝ)+1 ≤ k.val := by exact_mod_cast (show l.val+1 ≤ k.val from hlt)
      linarith
    · have hh : (k.val : ℝ)+1 ≤ l.val := by exact_mod_cast (show k.val+1 ≤ l.val from hgt)
      linarith
  · simp

theorem mode_quarter (k : Fin 4) (t : ℝ) :
    arcCircleMode 1 (quarterParam k t) = Complex.I ^ k.val * phase (π*t/2) := by
  have hi : phase (π/2) = Complex.I := by simp [phase]
  rw [← hi, ← phase_nat_mul, ← phase_add, arcCircleMode, quarterParam]
  push_cast
  ring_nf

variable {f : ℝ → ℂ}

theorem quarterWave_memLp (hf : MemLp f 2 unitArcMeasure) :
    MemLp (quarterWave f) 2 unitArcMeasure := by
  apply memLp_of_quarters
  intro k
  have he : (quarterWave f ∘ quarterParam k) =ᵐ[unitArcMeasure]
      (fun t => arcCircleMode 1 (quarterParam k t) * f t) := by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht using quarterWave_eval f k ht
  have hm : Continuous (fun t => arcCircleMode 1 (quarterParam k t)) := by
    unfold arcCircleMode quarterParam phase
    fun_prop
  apply hf.of_le ((hm.aestronglyMeasurable.mul hf.aestronglyMeasurable).congr he.symm)
  filter_upwards [he] with t ht
  rw [ht, norm_mul, arcCircleMode_norm, one_mul]

theorem quarterWave_coeff (hf : MemLp f 2 unitArcMeasure) (m : ℤ)
    (hz : ∀ j : ℤ, m = 4*j+1 → arcFourierCoeff f j = 0) :
    arcFourierCoeff (quarterWave f) m = 0 := by
  let a := π/2 * ((1-m:ℤ) : ℝ)
  let q := phase a
  let J := ∫ t, phase (a*t) * f t ∂unitArcMeasure
  have he (k : Fin 4) :
      (∫ t, arcCircleMode (-m) (quarterParam k t) * quarterWave f (quarterParam k t)
        ∂unitArcMeasure) = q ^ k.val * J := by
    unfold J
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0:ℝ)) (b := 1))]
      with t ht
    rw [quarterWave_eval f k ht, ← mul_assoc, ← arcCircleMode_add, ← mul_assoc, arcCircleMode,
      show q = phase a from rfl, ← phase_nat_mul, ← phase_add]
    unfold a quarterParam
    push_cast
    ring_nf
  unfold arcFourierCoeff
  rw [integral_quarters (arcFourier_integrable (quarterWave_memLp hf) _)]
  simp_rw [he]
  rw [← Finset.sum_mul]
  by_cases hq : q = 1
  · obtain ⟨l,hl⟩ := (phase_eq_one_iff a).mp hq
    have hh : (1:ℝ)-m = 4*l := by
      apply mul_left_cancel₀ Real.pi_pos.ne'
      unfold a at hl
      push_cast at hl
      linarith
    have h' : (1:ℤ)-m = 4*l := by exact_mod_cast hh
    have hJ : J = 0 := by
      simpa only [J, hl, arcFourierCoeff, arcCircleMode, neg_neg] using hz (-l) (by omega)
    rw [hJ, mul_zero, smul_zero]
  · have hq4 : q ^ 4 = 1 := by
      rw [show q = phase a from rfl, ← phase_nat_mul, show a*(↑(4:ℕ) : ℝ) = 2*π*((1-m:ℤ) : ℝ) by
        unfold a; push_cast; ring, phase_integer_turn]
    have hs : ∑ k : Fin 4, q ^ k.val = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => q ^ i) 4]
      apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr hq)
      rw [geom_sum_mul, hq4, sub_self]
    rw [hs, zero_mul, smul_zero]

theorem arcCoeff_star (f : ℝ → ℂ) (m : ℤ) :
    arcFourierCoeff (star f) m = star (arcFourierCoeff f (-m)) := by
  unfold arcFourierCoeff
  simp only [neg_neg, Pi.star_apply, Complex.star_def]
  rw [← integral_conj]
  simp only [map_mul, ← Complex.star_def, arcCircleMode_star]

end Vienna27B
