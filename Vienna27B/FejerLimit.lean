module

public import Vienna27B.FejerRange

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter
open scoped Topology

namespace Vienna27B

variable {f : ℝ → ℂ}

theorem fejerScalar_coeff (hp : ∀ m : ℤ, m ≤ 0 → arcFourierCoeff f m = 0) (N : ℕ) (k : ℤ) :
    arcFourierCoeff (fejerScalar N f) k = fejerWeightCoeff N k.toNat * arcFourierCoeff f k := by
  let a := fun m : ℕ => fejerWeightCoeff N m * arcFourierCoeff f m
  have he (t : ℝ) : arcCircleMode (-k) t * fejerScalar N f t =
      ∑ m ∈ Finset.Ico 1 N, arcCircleMode (-k+m) t * a m := by
    simp only [fejerScalar, Finset.mul_sum, arcCircleMode_add, a, mul_assoc]
  have hi (m : ℕ) : Integrable (fun t => arcCircleMode (-k+m) t * a m) unitArcMeasure :=
    arc_integrable_of_continuous (by unfold arcCircleMode phase; fun_prop)
  unfold arcFourierCoeff
  simp_rw [he]
  rw [integral_finsetSum _ (fun m _ => hi m)]
  simp_rw [integral_mul_const, arcCircleMode_integral]
  by_cases hk : k.toNat ∈ Finset.Ico 1 N
  · have h := Finset.mem_Ico.mp hk
    rw [Finset.sum_eq_single_of_mem k.toNat hk]
    · rw [ite_eq_left (by omega), one_mul]
      unfold a
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ k)]
      rfl
    · intro m _ hm
      rw [ite_eq_right (by omega), zero_mul]
  · rw [Finset.sum_eq_zero]
    · by_cases h : k ≤ 0
      · change 0 = _ * arcFourierCoeff f k
        rw [hp k h, mul_zero]
      · simp only [Finset.mem_Ico] at hk
        rw [fejerWeightCoeff, Nat.sub_eq_zero_of_le (show N ≤ k.toNat by omega),
          Nat.cast_zero, zero_div, zero_mul]
    · intro m hm
      rw [ite_eq_right (show -k + (m : ℤ) ≠ 0 by
        intro h
        exact hk ((show m = k.toNat by omega) ▸ hm)), zero_mul]

theorem fejerScalar_memLp (N : ℕ) (f : ℝ → ℂ) : MemLp (fejerScalar N f) 2 unitArcMeasure := by
  have hc := (fejerScalar_poly N f).continuous
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image hc.norm.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
    with t ht
  exact hC (mem_image_of_mem _ (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le,ht.2⟩))

theorem fejerWeightCoeff_limit (m : ℕ) :
    Tendsto (fun N => 1 - fejerWeightCoeff N m) atTop (𝓝 (0 : ℂ)) := by
  have h := (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := h.const_mul ((m : ℂ)+1)
  rw [Complex.ofReal_zero, mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop m] with N hn
  simp only [Function.comp_apply, fejerWeightCoeff, Nat.cast_sub hn, Complex.ofReal_div,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one]
  have hN : (N : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  field_simp
  ring

theorem fejerWeightCoeff_bound (N m : ℕ) : ‖1 - fejerWeightCoeff N m‖ ≤ 1 := by
  have he : 1 - fejerWeightCoeff N m = (((1-((N-m : ℕ) : ℝ)/(N+1)) : ℝ) : ℂ) := by
    unfold fejerWeightCoeff
    push_cast; rfl
  have hh : ((N-m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N m
  have hl : ((N-m : ℕ) : ℝ)/(N+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
  exact sub_le_self _ (by positivity)

theorem fejerScalar_limit (hf : MemLp f 2 unitArcMeasure)
    (hp : ∀ m : ℤ, m ≤ 0 → arcFourierCoeff f m = 0) :
    Tendsto (fun N => ∫ t, ‖f t - fejerScalar N f t‖^2 ∂unitArcMeasure) atTop (𝓝 0) := by
  let g := fun N (m : ℤ) => ‖(1 - fejerWeightCoeff N m.toNat) * arcFourierCoeff f m‖^2
  have he (N : ℕ) : (∫ t, ‖f t - fejerScalar N f t‖^2 ∂unitArcMeasure) = ∑' m, g N m := by
    refine Eq.symm (HasSum.tsum_eq ?_)
    apply (arcFourier_parseval _ (hf.sub (fejerScalar_memLp N f))).congr_fun
    intro m
    have hh : arcFourierCoeff (f-fejerScalar N f) m =
        arcFourierCoeff f m - arcFourierCoeff (fejerScalar N f) m := by
      simp only [arcFourierCoeff, Pi.sub_apply, mul_sub]
      exact integral_sub (arcFourier_integrable hf _) (arcFourier_integrable (fejerScalar_memLp N f) _)
    rw [hh, fejerScalar_coeff hp]
    simp only [g, sub_mul, one_mul]
  simp_rw [he]
  rw [show (0 : ℝ) = ∑' _ : ℤ, (0 : ℝ) by simp]
  apply tendsto_tsum_of_dominated_convergence (f := g) (arcFourier_parseval f hf).summable
  · intro m
    simpa [g] using (((fejerWeightCoeff_limit m.toNat).mul_const (arcFourierCoeff f m)).norm.pow 2)
  · filter_upwards with N
    intro m
    unfold g
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_left (norm_nonneg _) (fejerWeightCoeff_bound ..)) _

variable {ι : Type*} [Fintype ι] {A : ℝ → Matrix ι ι ℂ}

omit [Fintype ι] in
theorem fejerField_memLp (N : ℕ) (A : ℝ → Matrix ι ι ℂ) : ArcL2 (fejerField N A) :=
  fun _ _ => fejerScalar_memLp _ _

theorem fejerField_limit (ha : ArcL2 A) (hp : ∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0) :
    Tendsto (fun N => ∫ t, frobeniusSq (A t - fejerField N A t) ∂unitArcMeasure) atTop (𝓝 0) := by
  have hi (N : ℕ) (i j : ι) :
      Integrable (fun t => ‖A t i j - fejerField N A t i j‖^2) unitArcMeasure :=
    ((ha i j).sub (fejerField_memLp N A i j)).integrable_norm_pow (by norm_num)
  simp only [frobeniusSq, Matrix.sub_apply]
  simp_rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi _ i j),
    integral_finsetSum _ (fun j _ => hi _ _ j)]
  have hh (i j : ι) : Tendsto (fun N => ∫ t, ‖A t i j - fejerField N A t i j‖^2 ∂unitArcMeasure)
      atTop (𝓝 0) := fejerScalar_limit (ha i j) (fun m hm =>
    congrArg (fun M : Matrix ι ι ℂ => M i j) (hp m hm))
  simpa only [Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hh i j)

end Vienna27B
