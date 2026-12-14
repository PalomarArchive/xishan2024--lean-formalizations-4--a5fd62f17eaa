module

public import Vienna27B.SectionSum

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Finset

namespace Vienna27B

open RationalCertificate

variable {r n d m : ℕ}

def countPair [NeZero d] (P : Strategy n d) (m : ℕ) :=
  countCoefficient (Fin.ofNat d m) * (1-(separationCorrelation P m).re) +
    countCoefficient (-Fin.ofNat d m) * (separationCorrelation P m).im

theorem countLoss_sum [NeZero d] (hd : 2 ≤ d) (P : Strategy n d) :
    weightedFiniteLoss P countCoefficient =
      ∑ m ∈ Finset.Ico 1 d, ((d-m : ℕ) : ℝ) * countPair P m := by
  unfold weightedFiniteLoss upperPair
  rw [← sum_increasing_pairs]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [ite_eq_left h, ite_eq_left h, countPair, separationCorrelation_eq hd P h,
      ← Fin.sub_val_of_le h.le, Fin.ofNat_val_eq_self, neg_sub]
  · simp only [h, ite_false]

theorem sectionLoss_integrable (hm : 1 ≤ m) (P : Strategy n (r+1)) :
    Integrable (fun T => cutDensity T * sectionLoss T P m) (uniformBoundaries r) := by
  have h := (section_weight_integrable hm r (sectionScore_measurable (separationCorrelation P m))
    (sectionScore_bound _)).integral_prod_left
  simpa only [Function.uncurry, integral_const_mul, sectionLoss] using h

theorem sectionLoss_mean (hr : 1 ≤ r) (hm : 1 ≤ m) (hm' : m ≤ r) (P : Strategy n (r+1)) :
    (∫ T, cutDensity T * sectionLoss T P m ∂uniformBoundaries r) =
      ((r+1-m : ℕ) : ℝ) * countPair P m := by
  have hv : (Fin.ofNat (r+1) m).val = m := Nat.mod_eq_of_lt (by omega)
  have hn : Fin.ofNat (r+1) m ≠ 0 := fun h => by
    rw [h, Fin.val_zero] at hv
    omega
  unfold sectionLoss
  rw [section_weight_mean hr hm hm' (sectionScore_measurable _) (sectionScore_bound _),
    sectionScore_integral _ hm (by omega), countPair, countCoefficient, countCoefficient,
    opposite_val hn, hv, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  field_simp

/-- Averaging over the remaining d−1 boundaries after choosing the cut. -/
theorem partition_average (hr : 1 ≤ r) (P : Strategy n (r+1)) :
    (∫ T, cutDensity T * (∑ m ∈ Finset.Ico 1 (r+1), sectionLoss T P m)
      ∂uniformBoundaries r) = weightedFiniteLoss P countCoefficient := by
  rw [countLoss_sum (by omega)]
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun m hm => sectionLoss_integrable (Finset.mem_Ico.mp hm).1 P)]
  refine sum_congr rfl fun m hm => ?_
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hm
  exact sectionLoss_mean hr h₁ (by omega) P

theorem countLoss_nonneg_of_partitions [NeZero d] (hd : 2 ≤ d) (P : Strategy n d)
    (h : ∀ A : OrderedArcs d, 0 ≤ partitionLoss A P) :
    0 ≤ weightedFiniteLoss P countCoefficient := by
  cases d with
  | zero => omega
  | succ r =>
    have hr : 1 ≤ r := by omega
    rw [← partition_average hr]
    apply integral_nonneg_of_ae
    filter_upwards [uniformBoundaries_mem r] with T hT
    rw [sectionLoss_sum hr hT]
    exact mul_nonneg (cutDensity_nonneg hT) (h _)

/-- The negative-frequency inequality (7) on the transport fields gives both
the quantitative bound (3) and the equality characterization (4). -/
theorem theoremOne_of_negativeFrequencies
    (h : ∀ {n d : ℕ} [NeZero d], 0 < n → 2 ≤ d → ∀ (P : Strategy n d) (A : OrderedArcs d),
      4*n*negativeRate ≤ negativeEnergy (steppedTransportField A P)) : TheoremOne := by
  apply theoremOne_of_countLoss
  intro n d _ hn hd P
  refine countLoss_nonneg_of_partitions hd P fun A => ?_
  exact (partitionLoss_nonneg_iff hn A P).mpr (h hn hd P A)

end Vienna27B
