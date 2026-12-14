module

public import Vienna27B.PartitionField
public import Vienna27B.AbelEnergy

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace Vienna27B

def unitArcMeasure : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)

instance : IsFiniteMeasure unitArcMeasure := ⟨by simp [unitArcMeasure, Real.volume_Ioc]⟩

private theorem phase_mul_const_integrable (c : ℂ) :
    Integrable (fun x : ℝ => phase (-(Real.pi*x/2))*c) unitArcMeasure := by
  refine (integrable_const ‖c‖).mono' ?_ (.of_forall ?_)
  · unfold phase
    fun_prop
  · intro x
    rw [norm_mul, norm_phase, one_mul]

theorem steppedTransportField_entry_integrable {n d : ℕ} (A : OrderedArcs d)
    (P : Strategy n d) (i j : Fin 4 × (Fin d × Fin n)) :
    Integrable (fun x => steppedTransportField A P x i j) unitArcMeasure := by
  let g (k : Fin d) (x : ℝ) := (A.interval k).indicator
    (fun y : ℝ => phase (-(Real.pi*y/2)) * (FourierTransport P k)ᴴ i j) x
  have he (x : ℝ) : steppedTransportField A P x i j = ∑ k : Fin d, g k x := by
    simp only [steppedTransportField, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    by_cases h : x ∈ A.interval k <;> simp [g, h]
  simp only [he]
  apply integrable_finsetSum
  intro k _
  exact (phase_mul_const_integrable _).indicator measurableSet_Ioc

theorem steppedReferenceField_entry_integrable {n d : ℕ} (P : Strategy n d)
    (j₀ : Fin d) (i j : Fin 4 × (Fin d × Fin n)) :
    Integrable (fun x => steppedReferenceField P j₀ x i j) unitArcMeasure := by
  simpa only [steppedReferenceField, Matrix.smul_apply, smul_eq_mul] using
    phase_mul_const_integrable (FourierSupport P j₀ i j)


private theorem integrable_rectangle {d : ℕ} (A : OrderedArcs d) (i j : Fin d)
    (z : ℂ) {r : ℝ} (hr : |r| < 1) :
    Integrable (rectangleDifferenceIntegrand (A.lower i) (A.upper i)
      (A.lower j) (A.upper j) (weightedTwisted z r)) ((volume : Measure ℝ).prod volume) := by
  let S := A.interval i ×ˢ A.interval j
  let T := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  have hS : MeasurableSet S := measurableSet_Ioc.prod measurableSet_Ioc
  have hST : S ⊆ T := Set.prod_mono (A.interval_subset i) (A.interval_subset j)
  change Integrable (S.indicator _) _
  rw [integrable_indicator_iff hS]
  apply Integrable.mono_measure (ν := unitArcMeasure.prod unitArcMeasure) _ ?_
  · refine (integrable_const (‖star z-1‖ * (|r| / (1-|r|)))).mono' ?_ (.of_forall ?_)
    · apply Measurable.aestronglyMeasurable
      unfold weightedTwisted twistedNegativeKernel
      have hm : Measurable (fun p : ℝ × ℝ => p.2-p.1) := measurable_snd.sub measurable_fst
      have hp : Measurable (fun x : ℝ => phase x) := by unfold phase; fun_prop
      exact measurable_const.mul ((hp.comp
        ((measurable_const.mul hm).div_const 2).neg).mul ((negativeAbelKernel_measurable r).comp hm))
    · intro p
      simp only [weightedTwisted, twistedNegativeKernel, norm_mul, norm_phase, one_mul]
      exact mul_le_mul_of_nonneg_left (norm_negativeAbelKernel_le hr _) (norm_nonneg _)
  · rw [unitArcMeasure, Measure.prod_restrict]
    exact Measure.restrict_mono hST le_rfl

def matrixAbelEnergy {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure ℝ) (F : ℝ → Matrix I J ℂ) (r : ℝ) : ℂ :=
  ∑' m : ℕ, (r : ℂ)^(m+1) *
    (∑ i : I, ∑ j : J, star (negativeFourierCoefficient μ (fun x => F x i j) m) *
      negativeFourierCoefficient μ (fun x => F x i j) m)

private theorem partition_sum_on {d : ℕ} (A : OrderedArcs d)
    (f : Fin d → Fin d → ℝ → ℂ) (p : ℝ × ℝ) {i j : Fin d}
    (hi : p.1 ∈ A.interval i) (hj : p.2 ∈ A.interval j) :
    (∑ k : Fin d, ∑ l : Fin d, rectangleDifferenceIntegrand
      (A.lower k) (A.upper k) (A.lower l) (A.upper l) (f k l) p) = f i j (p.2-p.1) := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · exact indicator_of_mem (show p ∈ A.interval i ×ˢ A.interval j from ⟨hi,hj⟩) _
    · intro l _ hl
      exact indicator_of_notMem (show p ∉ A.interval i ×ˢ A.interval l from
        fun h => hl (A.mem_interval_unique h.2 hj)) _
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro l _
    exact indicator_of_notMem (show p ∉ A.interval k ×ˢ A.interval l from
      fun h => hk (A.mem_interval_unique h.1 hi)) _
  · simp

/-- Exact spectral energy difference as the sum of all arc rectangle integrals. -/
theorem matrixAbelEnergy_partition {n d : ℕ} (hn : 0 < n) (A : OrderedArcs d)
    (P : Strategy n d) (j₀ : Fin d) {r : ℝ} (hr : |r| < 1) :
    (matrixAbelEnergy unitArcMeasure (steppedTransportField A P) r -
      matrixAbelEnergy unitArcMeasure (steppedReferenceField P j₀) r) / (4*n) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ p, rectangleDifferenceIntegrand
        (A.lower i) (A.upper i) (A.lower j) (A.upper j)
        (weightedTwisted (normalizedCorrelation P i j) r) p ∂(volume : Measure ℝ).prod (volume : Measure ℝ) := by
  let μ := unitArcMeasure
  let F := steppedTransportField A P
  let R := steppedReferenceField P j₀
  let V := (volume : Measure ℝ).prod (volume : Measure ℝ)
  let T := Ioc (0 : ℝ) 1 ×ˢ Ioc (0 : ℝ) 1
  let K (G : ℝ → Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ) (p : ℝ × ℝ) :=
    ((G p.1)ᴴ * G p.2).trace * negativeAbelKernel r (p.2-p.1)
  have hInt (G : ℝ → Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ)
      (hG : ∀ i j, Integrable (fun x => G x i j) μ) : Integrable (K G) (μ.prod μ) := by
    unfold K
    rw [show (fun p : ℝ × ℝ => ((G p.1)ᴴ * G p.2).trace *
      negativeAbelKernel r (p.2-p.1)) = fun p =>
      ∑ i, ∑ j, (star (G p.1 i j)*G p.2 i j)*negativeAbelKernel r (p.2-p.1) from by
        funext p; simp only [trace_pair_entries, Finset.sum_mul]]
    exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _
      (fun j _ => negativeAbelEnergy_integrable μ _ (hG i j) hr))
  have hF := hInt F (steppedTransportField_entry_integrable A P)
  have hR := hInt R (steppedReferenceField_entry_integrable P j₀)
  unfold matrixAbelEnergy
  rw [← negativeAbelEnergy_matrix_integral _ _ (steppedTransportField_entry_integrable A P) hr,
    ← negativeAbelEnergy_matrix_integral _ _ (steppedReferenceField_entry_integrable P j₀) hr]
  change ((∫ p, K F p ∂μ.prod μ) - (∫ p, K R p ∂μ.prod μ)) / (4*n) = _
  rw [← integral_sub hF hR, ← integral_div]
  have hμ : μ.prod μ = V.restrict T := by simp only [μ, V, T, unitArcMeasure, Measure.prod_restrict]
  rw [hμ, ← integral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
  let H (i j : Fin d) := rectangleDifferenceIntegrand (A.lower i) (A.upper i)
    (A.lower j) (A.upper j) (weightedTwisted (normalizedCorrelation P i j) r)
  have hH (i j : Fin d) : Integrable (H i j) V := integrable_rectangle A i j _ hr
  have hsum : (∫ p, ∑ i : Fin d, ∑ j : Fin d, H i j p ∂V) =
      ∑ i : Fin d, ∑ j : Fin d, ∫ p, H i j p ∂V := by
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hH i j))]
    exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hH i j))
  change (∫ p, T.indicator (fun p => (K F p - K R p)/(4*n)) p ∂V) =
    ∑ i : Fin d, ∑ j : Fin d, ∫ p, H i j p ∂V
  rw [← hsum]
  dsimp only [H]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  by_cases hp : p ∈ T
  · obtain ⟨i, hi, _⟩ := A.cover p.1 hp.1
    obtain ⟨j, hj, _⟩ := A.cover p.2 hp.2
    rw [indicator_of_mem hp]
    dsimp only
    rw [partition_sum_on A (fun i j => weightedTwisted (normalizedCorrelation P i j) r) p hi hj]
    dsimp [K, F, R]
    rw [← sub_mul, mul_comm _ (negativeAbelKernel r _), mul_div_assoc, steppedTransport_covariance_sub hn A P j₀ i j hi hj]
    unfold weightedTwisted twistedNegativeKernel
    ring
  · rw [indicator_of_notMem hp]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    exact indicator_of_notMem (show p ∉ A.interval i ×ˢ A.interval j from fun h =>
      hp ⟨A.interval_subset i h.1, A.interval_subset j h.2⟩) _


def arcPairIntegral {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d)
    (r : ℝ) (i j : Fin d) : ℂ :=
  ∫ p, rectangleDifferenceIntegrand (A.lower i) (A.upper i)
    (A.lower j) (A.upper j) (weightedTwisted (normalizedCorrelation P i j) r) p
    ∂(volume : Measure ℝ).prod volume

theorem arcPairIntegral_swap {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d)
    (r : ℝ) (i j : Fin d) :
    arcPairIntegral A P r j i = star (arcPairIntegral A P r i j) := by
  unfold arcPairIntegral
  rw [Complex.star_def, ← integral_conj, ← integral_prod_swap
    (μ := (volume : Measure ℝ)) (ν := volume)
    (rectangleDifferenceIntegrand (A.lower j) (A.upper j) (A.lower i) (A.upper i)
      (weightedTwisted (normalizedCorrelation P j i) r))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro p
  unfold rectangleDifferenceIntegrand
  dsimp only
  by_cases h : p ∈ A.interval i ×ˢ A.interval j
  · have hs : p.swap ∈ A.interval j ×ˢ A.interval i := ⟨h.2,h.1⟩
    change p.swap ∈ Ioc (A.lower j) (A.upper j) ×ˢ Ioc (A.lower i) (A.upper i) at hs
    change p ∈ Ioc (A.lower i) (A.upper i) ×ˢ Ioc (A.lower j) (A.upper j) at h
    rw [indicator_of_mem hs, indicator_of_mem h, normalizedCorrelation_swap P i j]
    exact weightedTwisted_swap _ r (p.2-p.1) |> fun he => by
      simpa only [neg_sub, Prod.fst_swap, Prod.snd_swap, Complex.star_def] using he
  · have hs : p.swap ∉ A.interval j ×ˢ A.interval i := fun hs => h ⟨hs.2,hs.1⟩
    change p.swap ∉ Ioc (A.lower j) (A.upper j) ×ˢ Ioc (A.lower i) (A.upper i) at hs
    change p ∉ Ioc (A.lower i) (A.upper i) ×ˢ Ioc (A.lower j) (A.upper j) at h
    rw [indicator_of_notMem hs, indicator_of_notMem h]
    simp

theorem arcPairIntegral_diag {n d : ℕ} (hn : 0 < n) (A : OrderedArcs d) (P : Strategy n d)
    (r : ℝ) (i : Fin d) :
    arcPairIntegral A P r i i = 0 := by
  have hzero : weightedTwisted (normalizedCorrelation P i i) r = 0 :=
    funext (steppedTransport_diagonal_kernel_zero hn P i r)
  simp [arcPairIntegral, rectangleDifferenceIntegrand, hzero]

theorem matrixAbelEnergy_partition_real {n d : ℕ} (hn : 0 < n) (A : OrderedArcs d)
    (P : Strategy n d) (j₀ : Fin d) {r : ℝ} (hr : |r| < 1) :
    ((matrixAbelEnergy unitArcMeasure (steppedTransportField A P) r -
      matrixAbelEnergy unitArcMeasure (steppedReferenceField P j₀) r) / (4*n)).re =
      ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, 2 * (arcPairIntegral A P r i j).re := by
  rw [matrixAbelEnergy_partition hn A P j₀ hr]
  change (∑ i : Fin d, ∑ j : Fin d, arcPairIntegral A P r i j).re = _
  simp only [Complex.re_sum]
  rw [sum_pair_split (fun i j => (arcPairIntegral A P r i j).re)
    (fun i j => by rw [arcPairIntegral_swap A P r i j]; rfl)
    (fun i => by rw [arcPairIntegral_diag hn A P r i]; rfl)]
  have h (i : Fin d) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
    ext j
    simp
  simp [Finset.mul_sum, h, Finset.sum_filter, mul_ite]


/-- Boundary value of the actual normalized Frobenius negative-mode deficit. -/
theorem tendsto_matrixAbelEnergy_partition_real {n d : ℕ} (hn : 0 < n)
    (A : OrderedArcs d) (P : Strategy n d) (j₀ : Fin d) :
    Tendsto (fun r : ℝ => ((matrixAbelEnergy unitArcMeasure (steppedTransportField A P) r -
      matrixAbelEnergy unitArcMeasure (steppedReferenceField P j₀) r) / (4*n)).re)
      (𝓝[Iio 1] 1)
      (𝓝 (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        ∫ x in Ioo (0 : ℝ) 1,
          rectangleSectionLength (A.lower i) (A.upper i) (A.lower j) (A.upper j) x *
            (((Real.cos (Real.pi*x/2))⁻¹ * (1-(normalizedCorrelation P i j).re) +
              (Real.cos (Real.pi*(1-x)/2))⁻¹ * (normalizedCorrelation P i j).im)/2))) := by
  apply (tendsto_orderedArcs_pairSum A (normalizedCorrelation P)).congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with r hr₁ hr₀
  exact (matrixAbelEnergy_partition_real hn A P j₀
    (by rw [abs_of_pos (show 0 < r from hr₀)]; exact hr₁)).symm

end Vienna27B
