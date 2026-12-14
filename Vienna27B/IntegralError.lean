module

public import Vienna27B.BernsteinSeries

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

/-- The coefficient e_k in the circular partition estimate (9). -/
def integralError (d k : ℕ) : ℝ :=
  sigma ((k : ℝ)/d) - bernsteinMean d k sigma - bernsteinMean d k bCorrection / d

theorem cancel_pole (hk : k < d) :
    sigma ((k : ℝ)/d) - bernsteinMean d k sigma =
      regularCsc (((d : ℝ)-k)/d) - bernsteinMean d k (fun x => regularCsc (1-x)) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hq : (0 : ℝ) < (d : ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  rw [sigma_eq_regular, sigma_mean hk, one_sub_div hp.ne']
  have he : 2 / (π * (((d : ℝ)-k)/d)) = 2/π*((d : ℝ)/((d : ℝ)-k)) := by field_simp
  rw [he]
  ring

theorem integralError_hasSum (hk : k < d) :
    HasSum (term d k) (integralError d k) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hq : (0 : ℝ) < (d : ℝ)-k := sub_pos.mpr (by exact_mod_cast hk)
  have he := regularCsc_hasSum (div_pos hq hp) ((div_le_one hp).mpr (by simp))
  rw [integralError, cancel_pole hk]
  apply ((he.sub (regular_mean_series hk.le)).sub
    ((bCorrection_mean hk.le).div_const d)).congr_fun
  intro i
  rw [term, bracket, secondMean, Nat.add_sub_cancel]
  push_cast
  ring

/-- Equation (11) for the two Bernstein integrals in (9). -/
theorem integralError_eq_seriesError (hk : k < d) :
    integralError d k = seriesError d k := (integralError_hasSum hk).tsum_eq.symm

theorem integralError_enclosed (hd : 2 ≤ d) : Encloses d (integralError d) := by
  intro k hm hk
  rw [integralError_eq_seriesError hk]
  exact series_enclosed hd k hm hk

theorem integralError_small_margin (hd : 2 ≤ d) (hu : d < 96) (hm : 1 ≤ k) (hk : k < d) :
    2176119 / 10000000 < ((d : ℝ)+1) * coefficientMargin d (integralError d) k :=
  checked_margin hd hu hm hk (integralError_enclosed hd)

theorem integralError_large_bound (hd : 96 ≤ d) (hk : k < d) :
    |integralError d k| ≤ 45/(32*((d : ℝ)+1)*((d : ℝ)+2)) := by
  rw [integralError_eq_seriesError hk]
  exact largeDimension_error hd hk

theorem integralError_margin (hd : 2 ≤ d) (hm : 1 ≤ k) (hk : k < d) :
    1 / 8 < ((d : ℝ)+1) * coefficientMargin d (integralError d) k := by
  rcases lt_or_ge d 96 with hu|hu
  · exact (by norm_num : (1 : ℝ)/8 < 2176119/10000000).trans
      (integralError_small_margin hd hu hm hk)
  · exact largeDimension_margin hu hm hk _ fun _ _ hk' => integralError_large_bound hu hk'

end Vienna27B.RationalCertificate
