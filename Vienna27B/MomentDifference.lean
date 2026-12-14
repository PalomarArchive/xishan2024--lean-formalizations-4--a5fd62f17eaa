module

public import Vienna27B.SeriesMargin

@[expose] public section

noncomputable section

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

def diff (d k j : ℕ) := moment d k j - moment d k (j+1)

def second (d k j : ℕ) := diff d k j - diff d k (j+1)

theorem moment_zero (d k : ℕ) : moment d k 0 = (d : ℝ)/(d+1) := by
  simp [moment, rise]

theorem moment_le_one (d k j : ℕ) : moment d k j ≤ 1 :=
  (moment_bounds d k j).2.trans ((div_le_one (by positivity)).mpr (by linarith))

theorem moment_succ (hk : k < d) (j : ℕ) :
    ((d : ℝ) + j + 2) * moment d k (j+1) =
      ((d : ℝ) - k + j + 1) * moment d k j := by
  have hp := rise_pos (d+1) j
  unfold moment
  rw [rise, rise]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_sub hk.le]
  field_simp
  ring

theorem diff_value (hk : k < d) (j : ℕ) :
    diff d k j = moment d k j * ((k : ℝ)+1) / (d+j+2) := by
  rw [diff, eq_div_iff (by positivity)]
  linarith [moment_succ hk j]

theorem diff_nonneg (hk : k < d) (j : ℕ) : 0 ≤ diff d k j := by
  rw [diff_value hk]
  have := (moment_bounds d k j).1
  positivity

theorem second_value (hk : k < d) (j : ℕ) :
    second d k j = diff d k j * ((k : ℝ)+2) / (d+j+3) := by
  have h₁ := (eq_div_iff (by positivity)).mp (diff_value hk j)
  have h₂ := (eq_div_iff (by positivity)).mp (diff_value hk (j+1))
  rw [Nat.cast_add, Nat.cast_one] at h₂
  rw [second, eq_div_iff (by positivity)]
  unfold diff at *
  linarith

theorem second_nonneg (hk : k < d) (j : ℕ) : 0 ≤ second d k j := by
  rw [second_value hk]
  have := diff_nonneg hk j
  positivity

theorem second_anti (hk : k < d) (j : ℕ) : second d k (j+1) ≤ second d k j := by
  have h : diff d k (j+1) ≤ diff d k j := sub_nonneg.mp (second_nonneg hk j)
  rw [second_value hk, second_value hk j, Nat.cast_add, Nat.cast_one]
  have := diff_nonneg hk j
  have := diff_nonneg hk (j+1)
  gcongr
  linarith

theorem moment_logConvex (hk : k < d) (j : ℕ) :
    moment d k (j+1) ^ 2 ≤ moment d k j * moment d k (j+2) := by
  have ht : moment d k j * diff d k (j+1) ≤ moment d k (j+1) * diff d k j := by
    rw [diff_value hk, diff_value hk j, Nat.cast_add, Nat.cast_one, ← mul_div_assoc,
        ← mul_div_assoc, mul_left_comm (moment d k j)]
    have h₀ := (moment_bounds d k j).1
    have h₁ := (moment_bounds d k (j+1)).1
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    linarith
  unfold diff at ht
  nlinarith

theorem second_lower (hk : k < d) (j : ℕ) :
    4*((j : ℝ)+1)*diff d k (j+1) ≤
      ((j : ℝ)+1)^2 * second d k j + 4*moment d k (j+2) := by
  have hΔ : diff d k (j+1)^2 ≤ second d k j * moment d k (j+2) := by
    unfold second diff
    linarith [moment_logConvex hk j]
  have h := mul_le_mul_of_nonneg_left hΔ (sq_nonneg ((j : ℝ)+1))
  have hm := (moment_bounds d k (j+2)).1
  have hs := second_nonneg hk j
  have hh := diff_nonneg hk (j+1)
  have hx : 0 ≤ ((j : ℝ)+1)^2 * second d k j := by positivity
  nlinarith [sq_nonneg (((j : ℝ)+1)^2 * second d k j - 4 * moment d k (j+2))]

theorem second_upper (hk : k < d) (j : ℕ) :
    moment d k (j+2) + ((j : ℝ)+2) * diff d k (j+1) +
      (((j : ℝ)+1)*(j+2)/2) * second d k j ≤ 1 := by
  induction j with
  | zero =>
    rw [Nat.cast_zero]
    unfold second diff
    norm_num
    linarith [moment_le_one d k 0]
  | succ j ih =>
    rw [Nat.cast_succ]
    have ha := second_anti hk j
    have he := mul_le_mul_of_nonneg_left ha
      (by positivity : 0 ≤ ((j : ℝ)+1)*(j+2)/2)
    unfold second diff at ih he ⊢
    linarith

def weightedDifference (d k j : ℕ) : ℝ :=
  (j : ℝ)^2 * moment d k (j-1) - 2*((j : ℝ)+1)^2 * moment d k j +
    ((j : ℝ)+2)^2 * moment d k (j+1)

theorem weightedDifference_bound (hk : k < d) (j : ℕ) :
    |weightedDifference d k j| ≤ 2 := by
  cases j with
  | zero =>
    norm_num [weightedDifference]
    have h := diff_nonneg hk 0
    unfold diff at h
    norm_num at h
    exact abs_le.mpr ⟨by linarith [moment_le_one d k 0, (moment_bounds d k 1).1],
      by linarith [moment_le_one d k 0]⟩
  | succ j =>
    have hu := second_upper hk j
    have hl := second_lower hk j
    have hd := diff_nonneg hk (j+1)
    have ht := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hd
    have hs := mul_nonneg (by positivity : 0 ≤ (j : ℝ)+1) (second_nonneg hk j)
    unfold second diff at hu hl hs
    unfold diff at ht hd
    unfold weightedDifference
    rw [Nat.cast_succ, Nat.succ_sub_one]
    apply abs_le.mpr
    constructor
    · linarith [moment_le_one d k (j+1)]
    · linarith


/-- Successive brackets of (11) after cancellation of the zeroth and first moments. -/
theorem bracket_step (hk : k < d) (j : ℕ) :
    (d : ℝ)^2 * bracket d k (j+1) =
      (((d : ℝ)-k)/d) * ((d : ℝ)^2 * bracket d k j) +
        ((j : ℝ)+1)/2 * weightedDifference d k j := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hprev : (j : ℝ) * (((d : ℝ)+j+1)*moment d k j -
      ((d : ℝ)-k+j)*moment d k (j-1)) = 0 := by
    cases j with
    | zero => simp
    | succ j =>
      rw [Nat.succ_sub_one, Nat.cast_succ, mul_eq_zero]
      right
      linarith [moment_succ hk j]
  have hnext := moment_succ hk j
  unfold bracket weightedDifference
  rw [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ (((d : ℝ)-k)/d) j]
  generalize (((d : ℝ)-k)/d)^j = z
  field_simp
  linear_combination (j+1 : ℝ)*hprev -
    (2*d+((j : ℝ)+1)*(j+2))*hnext

theorem bracket_scaled (hk : k < d) (j : ℕ) :
    |(d : ℝ)^2 * bracket d k j| ≤ (j : ℝ)*(j+1)/2 := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt hk
  have hy : 0 ≤ ((d : ℝ)-k)/d :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hk.le)) hd.le
  have hy' : ((d : ℝ)-k)/d ≤ 1 := (div_le_one hd).mpr (by simp)
  induction j with
  | zero =>
    have h : bracket d k 0 = 0 := by
      rw [bracket, moment_zero, Nat.cast_zero, pow_zero, zero_mul, zero_div, zero_mul, add_zero]
      field_simp
      ring
    rw [h, mul_zero, abs_zero, Nat.cast_zero]
    norm_num
  | succ j ih =>
    rw [bracket_step hk, Nat.cast_succ]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg hy, abs_mul (((j : ℝ)+1)/2),
      abs_of_pos (by positivity : 0 < ((j : ℝ)+1)/2)]
    have h₁ := mul_le_mul hy' ih (abs_nonneg _) zero_le_one
    have h₂ := mul_le_mul_of_nonneg_left (weightedDifference_bound hk j)
      (by positivity : 0 ≤ ((j : ℝ)+1)/2)
    linarith

end Vienna27B.RationalCertificate
