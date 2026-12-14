module

public import Vienna27B.TraceCost

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Vienna27B

private theorem phase_ne_zero' (x : ℝ) : phase x ≠ 0 := Complex.exp_ne_zero _

private theorem val_sub_ge {d : ℕ} {j k : Fin d} (h : j ≤ k) :
    ((k - j).val : ℝ) = (k.val : ℝ) - j.val := by
  rw [Fin.sub_val_of_le h, Nat.cast_sub h]

private theorem val_sub_lt {d : ℕ} {j k : Fin d} (h : k < j) :
    ((k - j).val : ℝ) = (d : ℝ) + k.val - j.val := by
  rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega), Nat.cast_add,
    Nat.cast_sub (Nat.le_of_lt j.isLt)]
  ring

/-- Correlation of Fourier transports with increasing frequencies depends
only on their ordinary (nonwrapped) frequency difference. -/
theorem normalizedCorrelation_sub {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) {j k : Fin d} (h : j ≤ k) :
    normalizedCorrelation P j k = normalizedCorrelation P 0 (k - j) := by
  apply mul_left_cancel₀ (phase_ne_zero' (frequencyAngle (k - j)))
  have hh := FourierTransport_probability hd P j k
  unfold frequencyAngle normalizedCorrelation
  rw [val_sub_ge h, hh, ← val_sub_ge h, normalizedTransport_fourier hd]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  ring

/-- The closing quarter-step phase of the clock controls wraparound in the
frequency difference. -/
theorem normalizedCorrelation_sub_wrap {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) {j k : Fin d} (h : k < j) :
    normalizedCorrelation P j k = Complex.I * normalizedCorrelation P 0 (k - j) := by
  let x : ℝ := Real.pi * ((k.val : ℝ) - j.val) / (2 * d)
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have he : frequencyAngle (k - j) = x + Real.pi / 2 := by
    unfold frequencyAngle
    rw [val_sub_lt h]
    dsimp [x]
    field_simp
    ring
  have hh : phase x * normalizedCorrelation P j k =
      ∑ c : Fin d, (residueProbability P c : ℂ) *
        phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * c.val / d) :=
    FourierTransport_probability hd P j k
  have hh' :
      phase (frequencyAngle (k - j)) * normalizedCorrelation P 0 (k - j) =
      finiteFourier (fun a => (residueProbability P a : ℂ)) (k - j) :=
    normalizedTransport_fourier hd P _
  rw [finiteFourier] at hh'
  have helem (a : Fin d) :
      phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * a.val / d) =
        phase (-2 * Real.pi * a.val * (k - j).val / d) := by
    rw [val_sub_lt h, show -2 * Real.pi * ((a.val : ℕ) : ℝ) *
          ((d : ℝ) + k.val - j.val) / d =
        -2 * Real.pi * ((k.val : ℝ) - j.val) * a.val / d +
          2 * Real.pi * ((-(a.val : ℤ) : ℤ) : ℝ) by
      push_cast
      field_simp
      ring, phase_add_integer_turn]
  simp_rw [helem] at hh
  rw [← hh', he, phase_add, mul_assoc] at hh
  have hi : phase (Real.pi / 2) = Complex.I := by
    unfold phase
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rwa [hi, mul_right_inj' (phase_ne_zero' x)] at hh

theorem normalizedCorrelation_swap {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    normalizedCorrelation P k j = star (normalizedCorrelation P j k) := by
  unfold normalizedCorrelation
  rw [star_div₀]
  simp only [← trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, star_mul', star_ofNat, star_natCast]


def pairSecantScore {n d : ℕ} [NeZero d] (P : Strategy n d) (j k : Fin d) : ℝ :=
  secantScore (k - j) (normalizedCorrelation P 0 (k - j))

theorem pairSecantScore_upper {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) {j k : Fin d} (h : j < k) :
    pairSecantScore P j k =
      (Real.cos (frequencyAngle (k - j)))⁻¹ * (normalizedCorrelation P j k).re -
      (Real.sin (frequencyAngle (k - j)))⁻¹ * (normalizedCorrelation P j k).im := by
  have hn : k - j ≠ 0 := by
    intro hh
    have hh' := eq_of_sub_eq_zero hh
    exact h.ne hh'.symm
  simp only [pairSecantScore, secantScore, hn, ite_false]
  rw [normalizedCorrelation_sub hd P h.le]

theorem pairSecantScore_diagonal {n d : ℕ} [NeZero d]
    (P : Strategy n d) (j : Fin d) : pairSecantScore P j j = 0 := by
  simp [pairSecantScore, secantScore]

private theorem frequencyAngle_complement {d : ℕ} [NeZero d] {j k : Fin d} (h : j < k) :
    frequencyAngle (j - k) = Real.pi / 2 - frequencyAngle (k - j) := by
  unfold frequencyAngle
  rw [val_sub_lt h, val_sub_ge h.le]
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  field_simp
  ring

private theorem pairSecantScore_symm_of_lt {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) {j k : Fin d} (h : j < k) :
    pairSecantScore P j k = pairSecantScore P k j := by
  rw [pairSecantScore_upper hd P h]
  have hn : j - k ≠ 0 := fun hn => h.ne (eq_of_sub_eq_zero hn)
  have hz := normalizedCorrelation_sub_wrap hd P h
  rw [normalizedCorrelation_swap] at hz
  have hi : -Complex.I * Complex.I = 1 := by
    rw [neg_mul, ← pow_two, Complex.I_sq, neg_neg]
  have hzw : normalizedCorrelation P 0 (j - k) =
      -Complex.I * star (normalizedCorrelation P j k) := by
    rw [hz, ← mul_assoc, hi, one_mul]
  simp only [pairSecantScore, secantScore, hn, ite_false, hzw,
    frequencyAngle_complement h, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

theorem pairSecantScore_symm {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) (j k : Fin d) :
    pairSecantScore P j k = pairSecantScore P k j := by
  rcases lt_trichotomy j k with h | rfl | h
  · exact pairSecantScore_symm_of_lt hd P h
  · rfl
  · exact (pairSecantScore_symm_of_lt hd P h).symm

theorem bellValue_pairSecantScore {n d : ℕ} [NeZero d] (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d) :
    bellValue P = 4 / ((d : ℝ) * ((d : ℝ) - 1)) *
      ∑ j : Fin d, ∑ k : Fin d, if j < k then pairSecantScore P j k else 0 := by
  have h := sum_pair_split (pairSecantScore P) (pairSecantScore_symm hd P)
    (pairSecantScore_diagonal P)
  have hrow (j : Fin d) :
      (∑ k : Fin d, pairSecantScore P j k) =
        ∑ k : Fin d, secantScore k (normalizedCorrelation P 0 k) := by
    unfold pairSecantScore
    exact Equiv.sum_comp (Equiv.subRight j)
      (fun k => secantScore k (normalizedCorrelation P 0 k))
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [bellValue_secantScore hn hd]
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  field_simp
  linear_combination 2 * h


/-- Every positive difference `m` occurs in exactly `d - m` increasing pairs. -/
theorem sum_increasing_pairs (d : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin d, ∑ k : Fin d, if j < k then f (k.val - j.val) else 0) =
      ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) * f m := by
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range
    (fun j : ℕ => ∑ k : Fin d, if j < k.val then f (k.val - j) else 0)]
  have hinner (j : ℕ) :
      (∑ k : Fin d, if j < k.val then f (k.val - j) else 0) =
        ∑ k ∈ Finset.range d, if j < k then f (k - j) else 0 :=
    Fin.sum_univ_eq_sum_range (fun k : ℕ => if j < k then f (k - j) else 0) d
  simp_rw [hinner]
  let s := (Finset.range d ×ˢ Finset.range d).filter fun p => p.1 < p.2
  let t := (Finset.Ico 1 d ×ˢ Finset.range d).filter fun p => p.2 < d - p.1
  calc
    _ = ∑ p ∈ s, f (p.2 - p.1) := by
      unfold s
      rw [Finset.sum_filter, Finset.sum_product]
    _ = ∑ p ∈ t, f p.1 := by
      apply Finset.sum_nbij' (fun p => (p.2 - p.1, p.1)) (fun p => (p.2, p.2 + p.1))
      · rintro ⟨j,k⟩
        simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        omega
      · rintro ⟨m,j⟩
        simp only [s, t, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_Ico]
        omega
      · rintro ⟨j,k⟩
        simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Prod.mk.injEq, true_and]
        omega
      · rintro ⟨m,j⟩
        simp
      · intro p _
        rfl
    _ = _ := by
      unfold t
      rw [Finset.sum_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro m _
      rw [← Finset.sum_filter]
      have he : (Finset.range d).filter (fun j => j < d - m) = Finset.range (d - m) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [he]
      change (∑ _a ∈ Finset.range (d - m), f m) = _
      simp [Finset.sum_const, nsmul_eq_mul]

def pairSecantLoss {n d : ℕ} [NeZero d] (P : Strategy n d) (j k : Fin d) : ℝ :=
  (Real.cos (frequencyAngle (k - j)))⁻¹ * (1 - (normalizedCorrelation P j k).re) +
    (Real.sin (frequencyAngle (k - j)))⁻¹ * (normalizedCorrelation P j k).im

theorem fourierValue_pair_count {d : ℕ} [NeZero d] :
    fourierValue d = 4 / ((d : ℝ) * ((d : ℝ) - 1)) *
      ∑ j : Fin d, ∑ k : Fin d,
        if j < k then (Real.cos (frequencyAngle (k - j)))⁻¹ else 0 := by
  unfold fourierValue
  congr 1
  have h (j k : Fin d) (hj : j < k) :
      (Real.cos (frequencyAngle (k - j)))⁻¹ =
        (Real.cos (Real.pi * ((k.val - j.val : ℕ) : ℝ) / (2 * d)))⁻¹ := by
    unfold frequencyAngle
    rw [Fin.sub_val_of_le hj.le]
  calc
    _ = ∑ m ∈ Finset.Ico 1 d, ((d - m : ℕ) : ℝ) *
        (Real.cos (Real.pi * m / (2 * d)))⁻¹ := by
      apply Finset.sum_congr rfl
      intro m hm
      rw [Nat.cast_sub (Finset.mem_Ico.mp hm).2.le, div_eq_mul_inv]
    _ = ∑ j : Fin d, ∑ k : Fin d,
        if j < k then (Real.cos (Real.pi * ((k.val - j.val : ℕ) : ℝ) / (2 * d)))⁻¹
        else 0 := (sum_increasing_pairs d _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      by_cases hj : j < k
      · simp [hj, h j k hj]
      · simp [hj]

/-- Exact finite gap functional to which the uniform analytic inequality applies. -/
theorem scaledBellGap_pairSecantLoss {n d : ℕ} [NeZero d] (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d) :
    scaledBellGap P =
      (1 / (2 * (d : ℝ)^2)) *
        ∑ j : Fin d, ∑ k : Fin d, if j < k then pairSecantLoss P j k else 0 := by
  have hd₀ : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  have hd₁ : (d : ℝ) - 1 ≠ 0 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [scaledBellGap, fourierValue_pair_count, bellValue_pairSecantScore hn hd]
  rw [← mul_sub]
  have hscalar : ((d : ℝ) - 1) / (8 * d) * (4 / ((d : ℝ) * ((d : ℝ) - 1))) =
      1 / (2 * (d : ℝ)^2) := by field_simp; ring
  rw [← mul_assoc, hscalar]
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : j < k
  · simp only [h, ite_true, pairSecantScore_upper hd P h, pairSecantLoss]
    ring
  · simp [h]

end Vienna27B
