module

public import Vienna27B.MomentDifference
public import Vienna27B.CyclicMargin

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

def weight (i : ℕ) : ℕ := (2*i+1)*(i+1)
def majorant (i : ℕ) : ℝ := rCoeff i * weight i
def weightUpper (i : ℕ) : ℕ := (coefficients[i]!+1) * weight i

theorem majorant_head : (∑ i ∈ range 17, majorant i) ≤ 124 / 100 := by
  have hu : 100 * total weightUpper 17 ≤ 124 * unitScale := by decide +kernel
  have hc : (100 : ℝ) * total weightUpper 17 ≤ 124 * unitScale := by exact_mod_cast hu
  have h : (unitScale : ℝ) * ∑ i ∈ range 17, majorant i ≤ total weightUpper 17 := by
    rw [cast_total, mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [majorant, ← mul_assoc, weightUpper, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_right
      (sub_le_iff_le_add'.mp (abs_le.mp (rCoeff_interval (mem_range.mp hi))).2)
      (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ scale_pos
  linarith only [h, hc]

def weightEnvelope (i : ℕ) : ℝ := 3 / 4^(i+1) * weight i

private theorem weightEnvelope_step (i : ℕ) (hi : 17 ≤ i) :
    weightEnvelope (i+1) ≤ weightEnvelope i * (1/2) := by
  have hi' : (17 : ℝ) ≤ i := by exact_mod_cast hi
  unfold weightEnvelope weight
  rw [pow_succ _ (i+1)]
  push_cast
  field_simp
  nlinarith

theorem majorant_sum : Summable majorant ∧ (∑' i, majorant i) ≤ 5/4 := by
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (weightEnvelope 17)
  have hb (i : ℕ) : majorant (i+17) ≤ weightEnvelope 17 * (1/2)^i := by
    refine (show majorant (i+17) ≤ weightEnvelope (i+17) from
      mul_le_mul_of_nonneg_right (rCoeff_bound _).le (Nat.cast_nonneg _)).trans ?_
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i.succ+17 = i+17+1 by omega, pow_succ, ← mul_assoc]
      exact (weightEnvelope_step _ (by omega)).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hs : Summable (fun i : ℕ => majorant (i+17)) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (rCoeff_nonneg _) (Nat.cast_nonneg _))
      hb hgeo.summable
  have hf : Summable majorant := (summable_nat_add_iff 17).mp hs
  refine ⟨hf, ?_⟩
  rw [← hf.sum_add_tsum_nat_add 17]
  apply (add_le_add majorant_head (hs.tsum_le_tsum hb hgeo.summable)).trans
  rw [hgeo.tsum_eq]
  norm_num [weightEnvelope, weight]

theorem scaled_term (hk : k < d) (i : ℕ) :
    ‖(d : ℝ)^2 * term d k i‖ ≤ majorant i := by
  rw [Real.norm_eq_abs, term, mul_left_comm, abs_mul, abs_of_nonneg (rCoeff_nonneg i)]
  apply mul_le_mul_of_nonneg_left _ (rCoeff_nonneg i)
  refine (bracket_scaled hk _).trans ?_
  unfold weight
  push_cast
  exact le_of_eq (by ring)

theorem seriesError_scaled (hk : k < d) : |(d : ℝ)^2 * seriesError d k| ≤ 5/4 := by
  have hs : Summable (fun i : ℕ => ‖(d : ℝ)^2 * term d k i‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (scaled_term hk) majorant_sum.1
  rw [seriesError, ← tsum_mul_left, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hs).trans
    ((hs.tsum_le_tsum (scaled_term hk) majorant_sum.1).trans majorant_sum.2)

theorem largeDimension_error (hd : 96 ≤ d) (hk : k < d) :
    |seriesError d k| ≤ 45/(32*((d : ℝ)+1)*((d : ℝ)+2)) := by
  have hd' : (96 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0 : ℝ) < d := by linarith
  have h := seriesError_scaled hk
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (d : ℝ)^2)] at h
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (d : ℝ)^2)
  apply h.trans
  field_simp
  nlinarith [sq_nonneg ((d : ℝ)-96)]

theorem series_margin (hd : 2 ≤ d) (hm : 1 ≤ k) (hk : k < d) :
    1 / 8 < ((d : ℝ)+1) * coefficientMargin d (seriesError d) k := by
  rcases lt_or_ge d 96 with hu|hu
  · exact (by norm_num : (1 : ℝ)/8 < 2176119/10000000).trans
      (smallDimension_margin hd hu hm hk)
  · exact largeDimension_margin hu hm hk _ fun _ _ hk' => largeDimension_error hu hk'

end Vienna27B.RationalCertificate
