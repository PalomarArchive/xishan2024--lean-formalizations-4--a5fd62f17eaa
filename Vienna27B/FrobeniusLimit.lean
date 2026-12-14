module

public import Vienna27B.FejerLimit

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter
open scoped Topology Matrix.Norms.Operator NNReal

namespace Vienna27B

theorem summable_sections {g : ℕ → ℝ → ℝ}
    (hi : ∀ n, Integrable (g n) unitArcMeasure)
    (hs : Summable fun n => ∫ t, ‖g n t‖ ∂unitArcMeasure) :
    (∀ᵐ t ∂unitArcMeasure, Summable fun n => ‖g n t‖) ∧
    Integrable (fun t => ∑' n, ‖g n t‖) unitArcMeasure := by
  let f : ℝ × ℕ → ℝ := fun x => ((hi x.2).aestronglyMeasurable.mk (g x.2)) x.1
  have hm : Measurable f := measurable_from_prod_countable_left fun n =>
    (hi n).aestronglyMeasurable.measurable_mk
  have he (n : ℕ) : (fun t => f (t,n)) =ᵐ[unitArcMeasure] g n :=
    (hi n).aestronglyMeasurable.ae_eq_mk.symm
  have hf : Integrable f (unitArcMeasure.prod (Measure.count : Measure ℕ)) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun n => (hi n).congr (he n).symm, integrable_count_iff.mpr ?_⟩
    apply hs.congr
    intro n
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    apply integral_congr_ae
    filter_upwards [he n] with t ht using congrArg norm ht.symm
  have he' : ∀ᵐ t ∂unitArcMeasure, ∀ n, f (t,n) = g n t := ae_all_iff.mpr he
  constructor
  · filter_upwards [hf.prod_right_ae, he'] with t ht h
    simpa only [h] using integrable_count_iff.mp ht
  · apply hf.norm.integral_prod_left.congr
    filter_upwards [hf.prod_right_ae, he'] with t ht h
    change (∫ n, ‖f (t,n)‖ ∂Measure.count) = _
    rw [integral_countable ht.norm]
    simp [measureReal_def, h]

variable {ι : Type*} [Fintype ι]

theorem frobenius_nonneg (Y : Matrix ι ι ℂ) : 0 ≤ frobeniusSq Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem matrix_norm_le_sq (Y : Matrix ι ι ℂ) :
    ‖Y‖ ≤ frobeniusSq Y + (Fintype.card ι : ℝ)^2 := by
  calc
    ‖Y‖ ≤ ((∑ i, ∑ j, ‖Y i j‖₊ : ℝ≥0) : ℝ) := by
      rw [Matrix.linfty_opNorm_def]
      exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi =>
        Finset.single_le_sum (f := fun i => ∑ j, ‖Y i j‖₊) (fun _ _ => bot_le) hi)
    _ = ∑ i, ∑ j, ‖Y i j‖ := by simp
    _ ≤ ∑ i, ∑ j, (‖Y i j‖^2 + 1) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      nlinarith [sq_nonneg (‖Y i j‖ - 1)]
    _ = _ := by simp [Finset.sum_add_distrib, frobeniusSq, sq]

theorem matrix_tendsto_of_sq {B : ℕ → Matrix ι ι ℂ} {Y : Matrix ι ι ℂ}
    (h : Tendsto (fun n => frobeniusSq (Y - B n)) atTop (𝓝 0)) :
    Tendsto B atTop (𝓝 Y) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hs := (Real.continuous_sqrt.tendsto _).comp h
  rw [Real.sqrt_zero] at hs
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hs
  rw [norm_sub_rev, ← Real.sqrt_sq (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  exact (Finset.single_le_sum (f := fun j => ‖(Y - B n) i j‖^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum
      (f := fun i => ∑ j, ‖(Y - B n) i j‖^2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))

variable [DecidableEq ι] {A : ℝ → Matrix ι ι ℂ}

theorem spectral_integrable (h : ArcL2 A)
    (hm : AEStronglyMeasurable (fun t => spectralU (A t)) unitArcMeasure) :
    Integrable (fun t => spectralU (A t)) unitArcMeasure := by
  refine Integrable.mono'
    ((h.integrable_sq.add (integrable_const ((Fintype.card ι : ℝ)^2 + 1))).const_mul
      (Fintype.card ι : ℝ)) hm ?_
  filter_upwards with t
  refine (spectralU_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [Pi.add_apply]
  linarith [matrix_norm_le_sq (A t)]

theorem spectral_mean_of_positive (ha : ArcL2 A)
    (hp : ∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0)
    (hs : ∀ᵐ t ∂unitArcMeasure, StripRange (A t) 1) :
    Integrable (fun t => spectralU (A t)) unitArcMeasure ∧
    (∫ t, spectralU (A t) ∂unitArcMeasure) = Fintype.card ι * stripConstant := by
  have hb (n : ℕ) := ((fejerField_limit ha hp).eventually
    (gt_mem_nhds (show 0 < (1/2:ℝ)^n by positivity))).exists
  choose φ hφ using hb
  let B := fun n => fejerField (φ n) A
  let g := fun n t => frobeniusSq (A t - B n t)
  have hg (n t) : 0 ≤ g n t := frobenius_nonneg _
  have hi (n) : Integrable (g n) unitArcMeasure :=
    (ha.sub (fejerField_memLp (φ n) A)).integrable_sq
  have hsum : Summable fun n => ∫ t, ‖g n t‖ ∂unitArcMeasure := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    simp_rw [fun t => Real.norm_of_nonneg (hg n t)]
    exact le_of_lt (hφ n)
  obtain ⟨hsum', henv⟩ := summable_sections hi hsum
  let F := fun n t => spectralU (B n t)
  have hm (n) : AEStronglyMeasurable (F n) unitArcMeasure :=
    (spectralU_continuous.comp (fejerField_poly (φ n) A).continuous).aestronglyMeasurable
  have hl : ∀ᵐ t ∂unitArcMeasure, Tendsto (fun n => F n t) atTop (𝓝 (spectralU (A t))) := by
    filter_upwards [hsum'] with t ht
    have hg0 : Tendsto (fun n => g n t) atTop (𝓝 0) := by
      simpa only [fun n => Real.norm_of_nonneg (hg n t)] using ht.tendsto_atTop_zero
    exact (spectralU_continuous.tendsto _).comp
      (matrix_tendsto_of_sq (B := fun n => B n t) (Y := A t) hg0)
  let r := (Fintype.card ι : ℝ)
  let D := fun t => r * (frobeniusSq (A t) + (∑' n, ‖g n t‖) + (2*r^2+1))
  have hd : Integrable D unitArcMeasure :=
    ((ha.integrable_sq.add henv).add (integrable_const _)).const_mul _
  have hbound (n) : ∀ᵐ t ∂unitArcMeasure, ‖F n t‖ ≤ D t := by
    filter_upwards [hsum'] with t ht
    refine (spectralU_bound _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hn := ht.le_tsum n (fun _ _ => norm_nonneg _)
    rw [Real.norm_of_nonneg (hg n t)] at hn
    have hsub := norm_sub_le (A t) (A t - B n t)
    rw [sub_sub_cancel] at hsub
    unfold g at hn
    unfold r
    linarith [matrix_norm_le_sq (A t), matrix_norm_le_sq (A t - B n t)]
  refine ⟨spectral_integrable ha (aestronglyMeasurable_of_tendsto_ae atTop hm hl), ?_⟩
  have hlim := tendsto_integral_of_dominated_convergence D hm hd hbound hl
  simp only [F, B, fejerField_mean ha hp hs] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Vienna27B
