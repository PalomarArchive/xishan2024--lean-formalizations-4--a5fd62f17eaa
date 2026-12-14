module

public import Vienna27B.Cycle

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Vienna27B

theorem phase_integer_turn (m : ℤ) : phase (2 * Real.pi * m) = 1 := by
  unfold phase
  push_cast
  rw [show 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I =
    (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I m

theorem phase_add_integer_turn (x : ℝ) (m : ℤ) :
    phase (x + 2 * Real.pi * m) = phase x := by
  rw [phase_add, phase_integer_turn, mul_one]

/-- Modular decrement is the closing-edge relabeling. -/
def edgeRelabel {d : ℕ} [NeZero d] (t : Fin 4) : Equiv.Perm (Fin d) :=
  if t.val = 3 then Equiv.subRight 1 else Equiv.refl _

theorem edgeRelabel_apply {d : ℕ} [NeZero d] (hd : 2 ≤ d) (t : Fin 4) (b : Fin d) :
    edgeRelabel t b = nextOutcome t b := by
  by_cases ht : t.val = 3
  · simp only [edgeRelabel, nextOutcome, ht, ite_true]
    apply Fin.ext
    change ((b - 1 : Fin d) : ℕ) = (b.val + d - 1) % d
    rw [Fin.val_sub, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < d)]
    congr 1
    omega
  · simp [edgeRelabel, nextOutcome, ht]

private theorem natMod_cast {a d : ℕ} :
    (((a % d : ℕ) : ℝ)) = (a : ℝ) - (d : ℝ) * ((a / d : ℕ) : ℝ) := by
  have h := Nat.mod_add_div a d
  exact (eq_sub_iff_add_eq).mpr (by exact_mod_cast h)

/-- The rotated edge phases after removing the common quarter-step phase. -/
private theorem twist_reduction {d : ℕ} (t : Fin 4) (j k a b : Fin d) :
    phase (Real.pi * ((k.val : ℝ) - j.val) / (2 * d)) *
      phase (clockAngle k t - clockAngle j t) *
      phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * a.val / d) *
      phase (-2 * Real.pi * ((j.val : ℝ) - k.val) * (nextOutcome t b).val / d) =
      phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * residue a b / d) := by
  let m : ℤ := (k.val : ℤ) - j.val
  have hm : ((m : ℤ) : ℝ) = (k.val : ℝ) - j.val := by simp [m, Int.cast_sub]
  have hd : 0 < d := Nat.zero_lt_of_lt a.isLt
  have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hres : (residue a b : ℝ) = a.val + d - b.val - (d : ℝ) * ((a.val + d - b.val) / d : ℕ) := by
    unfold residue
    rw [natMod_cast, Nat.cast_sub (by omega), Nat.cast_add]
  simp only [← phase_add, ← hm, show (j.val : ℝ) - k.val = -(m : ℝ) by rw [hm]; ring]
  by_cases ht : t.val = 3
  · have ht' : t = 3 := Fin.ext ht
    have hb : ((nextOutcome t b).val : ℝ) =
        (b.val : ℝ) + d - 1 - (d : ℝ) * ((b.val + d - 1) / d : ℕ) := by
      simp only [nextOutcome, ht, ite_true]
      rw [natMod_cast, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    let q : ℤ := ((a.val + d - b.val) / d : ℕ)
    let p : ℤ := ((b.val + d - 1) / d : ℕ)
    have he :
        Real.pi * (m : ℝ) / (2 * d) +
          (clockAngle k t - clockAngle j t) +
          -2 * Real.pi * (m : ℝ) * a.val / d +
          -2 * Real.pi * -(m : ℝ) * (nextOutcome t b).val / d =
        -2 * Real.pi * (m : ℝ) * residue a b / d +
          2 * Real.pi * (((2 - p - q) * m : ℤ) : ℝ) := by
      rw [hb]
      simp only [clockAngle, ht', ite_true, hres, Int.cast_mul, Int.cast_sub,
        Int.cast_ofNat, Int.cast_natCast, p, q, hm]
      field_simp
      ring
    rw [he, phase_add_integer_turn]
  · have ht' : t ≠ 3 := fun h => ht (by rw [h]; rfl)
    let q : ℤ := ((a.val + d - b.val) / d : ℕ)
    have he :
        Real.pi * (m : ℝ) / (2 * d) +
          (clockAngle k t - clockAngle j t) +
          -2 * Real.pi * (m : ℝ) * a.val / d +
          -2 * Real.pi * -(m : ℝ) * (nextOutcome t b).val / d =
        -2 * Real.pi * (m : ℝ) * residue a b / d +
          2 * Real.pi * (((1 - q) * m : ℤ) : ℝ) := by
      simp only [clockAngle, ht', ht, ite_false, nextOutcome, hres,
        Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_natCast, q, hm]
      field_simp
      ring
    rw [he, phase_add_integer_turn]


/-- The transport trace is the Fourier transform of the residue-weighted
edge trace distribution, with the quarter-step phase removed. -/
theorem FourierTransport_residue {n d : ℕ} (hd : 2 ≤ d)
    (P : Strategy n d) (j k : Fin d) :
    phase (Real.pi * ((k.val : ℝ) - j.val) / (2 * d)) *
        ((FourierTransport P j)ᴴ * FourierTransport P k).trace =
      ∑ t : Fin 4, ∑ a : Fin d, ∑ b : Fin d,
        phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * residue a b / d) *
        ((P t).effect a * (P (nextSetting t)).effect (nextOutcome t b)).trace := by
  let _ : NeZero d := j.neZero
  rw [FourierTransport_overlap, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [outcomeTransform]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul]
  simp only [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs => rw [← Equiv.sum_comp (edgeRelabel t)]
  apply Finset.sum_congr rfl
  intro b _
  rw [edgeRelabel_apply hd]
  have h := twist_reduction t j k a b
  rw [← h]
  change _ = _ * ((P t).effect a * (P (clockStep t)).effect (nextOutcome t b)).trace
  ring


/-- Joint outcome trace on one of the four edges, using its residue coordinates. -/
def edgeTrace {n d : ℕ} (P : Strategy n d) (t : Fin 4) (a b : Fin d) : ℂ :=
  ((P t).effect a * (P (nextSetting t)).effect (nextOutcome t b)).trace

/-- Place each edge trace in the bin corresponding to its least residue. -/
def residueMass {n d : ℕ} (P : Strategy n d) (c : Fin d) : ℂ :=
  ∑ t : Fin 4, ∑ a : Fin d, ∑ b : Fin d,
    if residue a b = c.val then edgeTrace P t a b else 0

theorem residueMass_sum_mul {n d : ℕ} (P : Strategy n d) (f : Fin d → ℂ) :
    ∑ c, residueMass P c * f c =
      ∑ t : Fin 4, ∑ a : Fin d, ∑ b : Fin d,
        edgeTrace P t a b * f ⟨residue a b, residue_lt a b⟩ := by
  simp only [residueMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  let r : Fin d := ⟨residue a b, residue_lt a b⟩
  calc
    _ = (if residue a b = r.val then edgeTrace P t a b else 0) * f r := ?_
    _ = _ := by simp [r]
  apply Finset.sum_eq_single r
  · intro c _ hc
    have hc' : residue a b ≠ c.val := fun h => hc (Fin.ext h.symm)
    simp [hc']
  · simp

theorem residueMass_total {n d : ℕ} (hd : 2 ≤ d) (P : Strategy n d) :
    ∑ c, residueMass P c = 4 * (n : ℂ) := by
  have h := residueMass_sum_mul P (fun _ => 1)
  simp only [mul_one] at h
  rw [h]
  let _ : NeZero d := ⟨by omega⟩
  have hrow (t : Fin 4) (a : Fin d) :
      ∑ b, edgeTrace P t a b = ((P t).effect a).trace := by
    simp only [edgeTrace, ← edgeRelabel_apply hd]
    rw [Equiv.sum_comp (edgeRelabel t) (fun b =>
      ((P t).effect a * (P (nextSetting t)).effect b).trace)]
    rw [← trace_sum, ← Matrix.mul_sum, (P _).complete, mul_one]
  have htrace (t : Fin 4) : ∑ a, ((P t).effect a).trace = (n : ℂ) := by
    rw [← trace_sum, (P t).complete, trace_one]
    simp
  simp_rw [hrow, htrace]
  simp [Finset.sum_const, nsmul_eq_mul]

theorem FourierTransport_mass {n d : ℕ} (hd : 2 ≤ d) (P : Strategy n d) (j k : Fin d) :
    phase (Real.pi * ((k.val : ℝ) - j.val) / (2 * d)) *
        ((FourierTransport P j)ᴴ * FourierTransport P k).trace =
      ∑ c : Fin d, residueMass P c *
        phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * c.val / d) := by
  rw [residueMass_sum_mul, FourierTransport_residue hd]
  simp only [edgeTrace, mul_comm]

/-- The same residue mass gives the first moment in the CGLMP expression. -/
theorem bellValue_mass {n d : ℕ} (P : Strategy n d) :
    bellValue P = 4 - 2 / ((n : ℝ) * ((d : ℝ) - 1)) *
      (∑ c : Fin d, residueMass P c * (c.val : ℂ)).re := by
  rw [residueMass_sum_mul]
  simp only [bellValue, edgeTrace, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, mul_comm]


open scoped ComplexOrder MatrixOrder in
theorem edgeTrace_nonneg {n d : ℕ} (P : Strategy n d) (t : Fin 4) (a b : Fin d) :
    0 ≤ edgeTrace P t a b := by
  let A := (P t).effect a
  let B := (P (nextSetting t)).effect (nextOutcome t b)
  let S := CFC.sqrt B
  have hB : 0 ≤ B := ((P (nextSetting t)).positive _).nonneg
  have hS : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hSS : S * S = B := by simpa only [pow_two] using CFC.sq_sqrt B hB
  have hA : A.PosSemidef := (P t).positive a
  have h := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hS.isHermitian.eq, Matrix.mul_assoc, ← trace_mul_cycle', hSS] at h
  exact h

open scoped ComplexOrder in
theorem residueMass_nonneg {n d : ℕ} (P : Strategy n d) (c : Fin d) :
    0 ≤ residueMass P c := by
  unfold residueMass
  apply Finset.sum_nonneg
  intro t _
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  split
  · exact edgeTrace_nonneg P t a b
  · exact le_rfl

/-- Average residue probability expressed as a real number. -/
def residueProbability {n d : ℕ} (P : Strategy n d) (c : Fin d) : ℝ :=
  (residueMass P c).re / (4 * n)

theorem residueProbability_nonneg {n d : ℕ} (P : Strategy n d) (c : Fin d) :
    0 ≤ residueProbability P c :=
  div_nonneg (residueMass_nonneg P c).1 (by positivity)

theorem residueProbability_total {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d) : ∑ c, residueProbability P c = 1 := by
  unfold residueProbability
  rw [← Finset.sum_div, ← Complex.re_sum, residueMass_total hd]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, mul_zero, sub_zero,
    Complex.re_ofNat, Complex.im_ofNat]
  apply div_self
  positivity

/-- Normalized matrix correlation is the discrete Fourier transform of the
average residue probability up to its common quarter-step phase. -/
theorem FourierTransport_probability {n d : ℕ} (hd : 2 ≤ d)
    (P : Strategy n d) (j k : Fin d) :
    phase (Real.pi * ((k.val : ℝ) - j.val) / (2 * d)) *
        (((FourierTransport P j)ᴴ * FourierTransport P k).trace / (4 * n)) =
      ∑ c : Fin d, (residueProbability P c : ℂ) *
        phase (-2 * Real.pi * ((k.val : ℝ) - j.val) * c.val / d) := by
  rw [← mul_div_assoc, FourierTransport_mass hd, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c _
  have hm : ((residueMass P c).re : ℂ) = residueMass P c := by
    apply Complex.ext
    · simp
    · simpa using (residueMass_nonneg P c).2
  simp only [residueProbability, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, hm, div_mul_eq_mul_div]

end Vienna27B
