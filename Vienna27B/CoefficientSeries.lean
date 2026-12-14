module

public import Vienna27B.SeriesCoefficients
public import Vienna27B.IntervalMargin

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

theorem rise_factorial (a p : ℕ) : rise a p = a.ascFactorial p := by
  induction p with
  | zero => rfl
  | succ p ih => rw [rise, ih, Nat.ascFactorial_succ, mul_comm]

theorem rise_pos (a p : ℕ) : (0 : ℝ) < rise (a+1) p := by
  rw [rise_factorial]
  exact_mod_cast Nat.ascFactorial_pos _ _

private theorem rise_mono {a b : ℕ} (h : a ≤ b) (p : ℕ) : rise a p ≤ rise b p := by
  induction p with
  | zero => exact le_rfl
  | succ p ih => rw [rise, rise]; exact Nat.mul_le_mul ih (by omega)

theorem rise_add (a b c : ℕ) :
    rise a (b+c) = rise a b * rise (a+b) c := by
  induction c with
  | zero => simp [rise]
  | succ c ih => rw [← Nat.add_assoc, rise, ih, rise, mul_assoc, Nat.add_assoc]

/-- The moments m_p in (11). -/
def moment (d k p : ℕ) : ℝ :=
  (d : ℝ) / (d+1) * (rise (d-k+1) p / (rise (d+2) p : ℝ))

def bracket (d k j : ℕ) : ℝ :=
  (((d : ℝ) - k) / d)^j -
    (1 + ((j : ℝ)+1)*(j+2)/(2*d)) * moment d k j +
    (j : ℝ)*(j+1)/(2*d) * moment d k (j-1)

def term (d k i : ℕ) : ℝ := rCoeff i * bracket d k (2*i+1)

/-- Equation (11), indexed from i = 0. -/
def seriesError (d k : ℕ) : ℝ := ∑' i : ℕ, term d k i

theorem moment_bounds (d k p : ℕ) :
    0 ≤ moment d k p ∧ moment d k p ≤ (d : ℝ) / (d+1) := by
  have hp := rise_pos (d+1) p
  have hu : (rise (d-k+1) p : ℝ) ≤ rise (d+2) p := by
    exact_mod_cast rise_mono (by omega : d-k+1 ≤ d+2) p
  unfold moment
  exact ⟨by positivity, mul_le_of_le_one_right (by positivity) ((div_le_one hp).mpr hu)⟩

theorem bracket_bound (hd : 2 ≤ d) (hk : k < d) (i : ℕ) :
    |bracket d k (2*i+1)| ≤ 2 + 4*((i : ℝ)+1)^2/(d+1) := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (0 : ℝ) < d+1 := by positivity
  have hy : 0 ≤ ((d : ℝ) - k) / d :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.le)) hd0.le
  have hy' : ((d : ℝ)-k)/d ≤ 1 := (div_le_one hd0).mpr (by simp)
  have hl := pow_nonneg hy (2*i+1)
  have hu := pow_le_one₀ (n := 2*i+1) hy hy'
  have hm := moment_bounds d k (2*i+1)
  have hm' := moment_bounds d k (2*i+1-1)
  unfold bracket
  apply abs_le.mpr
  constructor
  · have h₁ := mul_le_mul_of_nonneg_left hm.2
      (show (0 : ℝ) ≤ 1+(((2*i+1 : ℕ) : ℝ)+1)*(((2*i+1 : ℕ) : ℝ)+2)/(2*d) by positivity)
    have h₂ := mul_nonneg (show (0 : ℝ) ≤ ((2*i+1 : ℕ) : ℝ)*(((2*i+1 : ℕ) : ℝ)+1)/(2*d)
      by positivity) hm'.1
    have h₃ : (1+(((2*i+1 : ℕ) : ℝ)+1)*(((2*i+1 : ℕ) : ℝ)+2)/(2*d))*((d : ℝ)/(d+1)) ≤
        2 + 4*((i : ℝ)+1)^2/(d+1) := by
      push_cast
      field_simp
      nlinarith
    linarith
  · have h₁ := mul_nonneg
      (show (0 : ℝ) ≤ 1+(((2*i+1 : ℕ) : ℝ)+1)*(((2*i+1 : ℕ) : ℝ)+2)/(2*d) by positivity) hm.1
    have h₂ := mul_le_mul_of_nonneg_left hm'.2
      (show (0 : ℝ) ≤ ((2*i+1 : ℕ) : ℝ)*(((2*i+1 : ℕ) : ℝ)+1)/(2*d) by positivity)
    have h₃ : ((2*i+1 : ℕ) : ℝ)*(((2*i+1 : ℕ) : ℝ)+1)/(2*d)*((d : ℝ)/(d+1)) ≤
        4*((i : ℝ)+1)^2/(d+1) := by
      push_cast
      field_simp
      nlinarith
    linarith

def envelope (d i : ℕ) : ℝ := 3 / 4^(i+1) * (2 + 4*((i : ℝ)+1)^2/(d+1))

theorem term_bound (hd : 2 ≤ d) (hk : k < d) (i : ℕ) : |term d k i| ≤ envelope d i := by
  rw [term, abs_mul, abs_of_nonneg (rCoeff_nonneg i)]
  exact mul_le_mul (rCoeff_bound i).le (bracket_bound hd hk i) (abs_nonneg _) (by positivity)

private theorem envelope_step (d i : ℕ) (hi : 17 ≤ i) :
    envelope d (i+1) ≤ envelope d i * (1/2) := by
  have hi' : (17 : ℝ) ≤ i := by exact_mod_cast hi
  unfold envelope
  rw [pow_succ _ (i+1), Nat.cast_add, Nat.cast_one]
  field_simp
  nlinarith

theorem tail_estimate (hd : 2 ≤ d) (hk : k < d) :
    |seriesError d k - ∑ i ∈ range 17, term d k i| ≤
      6 / 4^18 * (2 + 1296/((d : ℝ)+1)) := by
  have hgeo := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_left (envelope d 17)
  have hb (i : ℕ) : ‖term d k (i+17)‖ ≤ envelope d 17 * (1/2)^i := by
    rw [Real.norm_eq_abs]
    apply (term_bound hd hk _).trans
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show i.succ+17 = i+17+1 by omega, pow_succ, ← mul_assoc]
      exact (envelope_step d _ (by omega)).trans
        (mul_le_mul_of_nonneg_right ih (by norm_num))
  have hs : Summable (fun i : ℕ => ‖term d k (i+17)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hb hgeo.summable
  have hf : Summable (term d k) := (summable_nat_add_iff 17).mp hs.of_norm
  rw [seriesError, ← hf.sum_add_tsum_nat_add 17, add_sub_cancel_left, ← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm hs).trans
  apply (hs.tsum_le_tsum hb hgeo.summable).trans
  rw [hgeo.tsum_eq, envelope]
  norm_num
  linarith

end Vienna27B.RationalCertificate
