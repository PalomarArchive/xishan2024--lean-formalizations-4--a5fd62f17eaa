module

public import Vienna27B.SymmetricCorrection
public import Vienna27B.PartitionEstimate
public import Vienna27B.GapFunctional

@[expose] public section

noncomputable section

open Real Finset
open scoped BigOperators

namespace Vienna27B

open RationalCertificate

variable {n d : ℕ}

/-- The averaged circular coefficient a_m after the two integrations by parts. -/
def arcCoefficient (m : Fin d) : ℝ :=
  (bernsteinMean d m.val sigma + (bernsteinMean d m.val bCorrection -
    bernsteinMean d m.val symmetricS) / d) / (2*(d : ℝ)^2)

def residualCoefficient (m : Fin d) : ℝ :=
  seriesError d m.val + symmetricMean d m.val

theorem arcCoefficient_split (m : Fin d) :
    sigma ((m.val : ℝ)/d) / (2*(d : ℝ)^2) =
      arcCoefficient m + residualCoefficient m / (2*(d : ℝ)^2) := by
  rw [arcCoefficient, residualCoefficient, ← integralError_eq_seriesError m.isLt,
    integralError, symmetricMean]
  ring

theorem sigma_at_frequency (m : Fin d) :
    sigma ((m.val : ℝ)/d) = (cos (frequencyAngle m))⁻¹ := by
  rw [sigma, frequencyAngle, one_div]
  congr 2
  ring

variable [NeZero d]

theorem sigma_at_opposite {m : Fin d} (hm : m ≠ 0) :
    sigma (((-m).val : ℝ)/d) = (sin (frequencyAngle m))⁻¹ := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [sigma_at_frequency, frequencyAngle, opposite_val hm, Nat.cast_sub m.isLt.le,
    show π*((d : ℝ)-m.val)/(2*d) = π/2 - frequencyAngle m by
      unfold frequencyAngle; field_simp, cos_pi_div_two_sub]

theorem scaledBellGap_split (hn : 0 < n) (hd : 2 ≤ d) (P : Strategy n d) :
    scaledBellGap P = weightedFiniteLoss P arcCoefficient +
      weightedFiniteLoss P residualCoefficient / (2*(d : ℝ)^2) := by
  rw [scaledBellGap_pairSecantLoss hn hd, weightedFiniteLoss, weightedFiniteLoss,
    upperPair, upperPair, one_div, inv_mul_eq_div]
  simp_rw [sum_div]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : j < k
  · have hm := sub_ne_zero.mpr h.ne.symm
    have hr := arcCoefficient_split (k-j)
    have hi := arcCoefficient_split (j-k)
    rw [sigma_at_frequency] at hr
    rw [← neg_sub k j, sigma_at_opposite hm, neg_sub] at hi
    simp only [h, ite_true, pairSecantLoss]
    linear_combination (1-(normalizedCorrelation P j k).re)*hr +
      (normalizedCorrelation P j k).im*hi
  · simp [h]

theorem partitionEstimate_of_averagedLoss (hn : 0 < n) (hd : 2 ≤ d) (P : Strategy n d)
    (h : 0 ≤ weightedFiniteLoss P arcCoefficient) : partitionEstimate P := by
  refine ⟨fun m => symmetricMean d m.val, symmetricMean_sub,
    fun m _ => symmetricMean_lower m.isLt, ?_⟩
  rw [scaledBellGap_split hn hd]
  exact le_add_of_nonneg_left h

theorem theoremOne_of_averagedLoss
    (h : ∀ {n d : ℕ} [NeZero d], 0 < n → 2 ≤ d → ∀ P : Strategy n d,
      0 ≤ weightedFiniteLoss P arcCoefficient) : TheoremOne := by
  apply theoremOne_of_partitionEstimate
  intro n d _ hn hd P
  exact partitionEstimate_of_averagedLoss hn hd P (h hn hd P)

end Vienna27B
