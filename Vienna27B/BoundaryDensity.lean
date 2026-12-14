module

public import Vienna27B.Coboundary

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Vienna27B

/-- The Fourier cosine interaction for an ordered boundary pair. -/
def boundaryInteraction {d : ℕ} (θ : Fin d → ℝ) : ℝ :=
  upperPair (fun i j => Real.cos (θ i - θ j))

private theorem phase_star_mul_re (x y : ℝ) :
    (phase x * star (phase y)).re = Real.cos (x-y) := by
  rw [phase_star, ← phase_add, ← sub_eq_add_neg]
  unfold phase
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, mul_zero, zero_mul, sub_self, add_zero]

/-- The pairwise cosine interaction is exactly half the squared phase sum
minus the number of boundaries. -/
theorem boundaryPhase_normSq {d : ℕ} (θ : Fin d → ℝ) :
    Complex.normSq (∑ i : Fin d, phase (θ i)) =
      (d : ℝ) + 2 * boundaryInteraction θ := by
  let h (i j : Fin d) := Real.cos (θ i - θ j) - if i = j then 1 else 0
  have hh (i j : Fin d) : h j i = h i j := by
    unfold h
    rw [show θ j - θ i = -(θ i - θ j) by ring, Real.cos_neg]
    by_cases hi : i = j <;> simp [hi, eq_comm]
  have hz (i : Fin d) : h i i = 0 := by simp [h]
  have hpair := sum_pair_split h (fun i j => hh j i) hz
  have hUpper : upperPair h = boundaryInteraction θ := by
    unfold upperPair boundaryInteraction
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hij : i < j
    · simp [h, hij, hij.ne]
    · simp [hij]
  change (∑ i : Fin d, ∑ j : Fin d, h i j) = 2 * upperPair h at hpair
  rw [hUpper] at hpair
  have hFull : (∑ i : Fin d, ∑ j : Fin d, h i j) =
      (∑ i : Fin d, ∑ j : Fin d, Real.cos (θ i - θ j)) - (d : ℝ) := by
    simp [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, nsmul_eq_mul]
  rw [hFull] at hpair
  have hnorm : ∀ z : ℂ, Complex.normSq z = (z * star z).re := by
    intro z
    simp [Complex.normSq_apply, Complex.mul_re ]
  rw [hnorm, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Complex.re_sum, phase_star_mul_re]
  linarith

/-- Finite perturbation of the independent-uniform boundary law by selected
pair Fourier modes. -/
def finiteBoundaryDensity {d : ℕ} (T : Fin d → ℝ) (A : Finset ℕ)
    (a : ℕ → ℝ) : ℝ :=
  1 + 2 / (d : ℝ) *
    ∑ l ∈ A, a l * boundaryInteraction (fun i => 2 * Real.pi * l * T i)

theorem finiteBoundaryDensity_square {d : ℕ} (hd : 0 < d) (T : Fin d → ℝ)
    (A : Finset ℕ) (a : ℕ → ℝ) :
    finiteBoundaryDensity T A a =
      1 - (∑ l ∈ A, a l) +
        1 / (d : ℝ) * ∑ l ∈ A, a l *
          Complex.normSq (∑ i : Fin d, phase (2 * Real.pi * l * T i)) := by
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  unfold finiteBoundaryDensity
  simp_rw [boundaryPhase_normSq, mul_add, Finset.sum_add_distrib]
  rw [show (∑ l ∈ A, a l * (d : ℝ)) = (∑ l ∈ A, a l) * (d : ℝ) from (Finset.sum_mul ..).symm]
  have h (l : ℕ) : a l * (2 * boundaryInteraction fun i => 2 * Real.pi * l * T i) =
      2 * (a l * boundaryInteraction fun i => 2 * Real.pi * l * T i) := by ring
  simp_rw [h, ← Finset.mul_sum]
  field_simp
  ring

theorem finiteBoundaryDensity_nonneg {d : ℕ} (hd : 0 < d) (T : Fin d → ℝ)
    (A : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ l ∈ A, 0 ≤ a l)
    (hmass : ∑ l ∈ A, a l ≤ 1) :
    0 ≤ finiteBoundaryDensity T A a := by
  rw [finiteBoundaryDensity_square hd]
  apply add_nonneg (sub_nonneg.mpr hmass)
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg (fun l hl => mul_nonneg (ha l hl) (Complex.normSq_nonneg _))


theorem boundaryInteraction_abs_le {d : ℕ} (θ : Fin d → ℝ) :
    |boundaryInteraction θ| ≤ (d : ℝ)^2 := by
  unfold boundaryInteraction upperPair
  calc
    _ ≤ ∑ i : Fin d, |∑ j : Fin d, if i < j then Real.cos (θ i - θ j) else 0| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, |if i < j then Real.cos (θ i - θ j) else 0| :=
      Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin d, ∑ j : Fin d, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      split
      · exact Real.abs_cos_le_one _
      · norm_num
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul, pow_two]

/-- Fourier-series form of the boundary density, with a bounded cosine
interaction at each mode. -/
def seriesBoundaryDensity {d : ℕ} (T : Fin d → ℝ) (a : ℕ → ℝ) : ℝ :=
  1 + 2 / (d : ℝ) *
    ∑' l : ℕ, a l * boundaryInteraction (fun i => 2 * Real.pi * l * T i)

theorem boundaryInteraction_series_summable {d : ℕ} (T : Fin d → ℝ)
    (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l) (hs : Summable a) :
    Summable (fun l : ℕ => a l * boundaryInteraction (fun i => 2 * Real.pi * l * T i)) := by
  have h := hs.mul_right ((d : ℝ)^2)
  apply h.of_norm_bounded
  intro l
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha l)]
  exact mul_le_mul_of_nonneg_left (boundaryInteraction_abs_le _) (ha l)

theorem seriesBoundaryDensity_nonneg {d : ℕ} (hd : 0 < d) (T : Fin d → ℝ)
    (a : ℕ → ℝ) (ha : ∀ l, 0 ≤ a l) (hs : Summable a) (hmass : ∑' l, a l ≤ 1) :
    0 ≤ seriesBoundaryDensity T a := by
  let x (l : ℕ) := boundaryInteraction (fun i => 2 * Real.pi * l * T i)
  have hx (l : ℕ) : -(d : ℝ)/2 ≤ x l := by
    have h := Complex.normSq_nonneg (∑ i : Fin d, phase (2 * Real.pi * l * T i))
    rw [boundaryPhase_normSq] at h
    change 0 ≤ (d : ℝ) + 2*x l at h
    linarith
  have hy : (∑' l : ℕ, (-(d : ℝ)/2) * a l) ≤ ∑' l : ℕ, a l * x l :=
    (hs.mul_left _).tsum_le_tsum
      (fun l => by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (hx l) (ha l))
      (boundaryInteraction_series_summable T a ha hs)
  rw [tsum_mul_left] at hy
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hz : 0 ≤ (2 : ℝ) / d := by positivity
  have hi := mul_le_mul_of_nonneg_left hy hz
  rw [← mul_assoc, show (2 : ℝ) / d * (-(d : ℝ)/2) = -1 by field_simp, neg_one_mul] at hi
  unfold seriesBoundaryDensity
  change 0 ≤ 1 + 2 / (d : ℝ) * ∑' l : ℕ, a l * x l
  linarith

/-- The exact pair-count generating polynomial correction. The four
weighted cells arise from a zero-marginal interaction whose arc-square
integral is `q`; one pair contributes q(z−1)^2. -/
theorem pair_generating_correction (q z : ℝ) :
    q*z^2 - q*z - q*z + q = q*(z-1)^2 := by ring

/-- The factor in the generating polynomial after summing over the unordered
boundary pairs and dividing each pair interaction by `d`. -/
def pairGeneratingContribution (v z x : ℝ) (d : ℕ) : ℝ :=
  2*v*(z-1)^2*(1-x+x*z)^(d-2)

theorem boundary_pair_generating_factor {d : ℕ} (hd : 2 ≤ d) (v z x : ℝ) :
    ((d.choose 2 : ℕ) : ℝ) / d * pairGeneratingContribution v z x d =
      ((d : ℝ)-1)*v*(z-1)^2*(1-x+x*z)^(d-2) := by
  have h := Nat.choose_two_right d
  have hp : d.choose 2 * 2 = d*(d-1) := by
    rw [h]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
  have h₂ : (d.choose 2 : ℝ) * 2 = (d : ℝ) * ((d : ℝ)-1) := by
    calc
      _ = ((d.choose 2 * 2 : ℕ) : ℝ) := by push_cast; rfl
      _ = ((d * (d-1 : ℕ) : ℕ) : ℝ) := congrArg (fun a : ℕ => (a : ℝ)) hp
      _ = _ := by rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  unfold pairGeneratingContribution
  field_simp
  linear_combination ((z-1)^2 * (1-x+x*z)^(d-2) * v) * h₂

end Vienna27B
