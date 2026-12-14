module

public import Vienna27B.Secant

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Vienna27B

theorem positive_trace_product {I : Type*} [Fintype I] [DecidableEq I]
    {A B : Matrix I I ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  let S := CFC.sqrt B
  have hS : S.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have hSS : S * S = B := by simpa only [pow_two] using CFC.sq_sqrt B hB.nonneg
  have h := (hA.conjTranspose_mul_mul_same S).trace_nonneg
  rw [hS.isHermitian.eq, Matrix.mul_assoc, ← trace_mul_cycle', hSS] at h
  exact h

/-- Combining positive blocks with the four fourth roots of unity. -/
def fourthMode {I : Type*} (E : Fin 4 → Matrix I I ℂ) : Matrix I I ℂ :=
  ∑ a : Fin 4, (Complex.I ^ a.val) • E a

/-- Coefficient of each pair of spectral blocks in the quadrant overlap cost. -/
def quadrantCoefficient (a b : Fin 4) : ℝ :=
  if (b.val + 4 - a.val) % 4 = 1 ∨ (b.val + 4 - a.val) % 4 = 2 then 1 else 0

private theorem fourthMode_scalar (a b : Fin 4) :
    1 - (star (Complex.I ^ a.val) * Complex.I ^ b.val).re +
      (star (Complex.I ^ a.val) * Complex.I ^ b.val).im = 2 * quadrantCoefficient a b := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  fin_cases a <;> fin_cases b <;>
    norm_num [quadrantCoefficient, h2, h3, Complex.star_def, Complex.mul_re, Complex.mul_im]

theorem fourthMode_trace_cost {I : Type*} [Fintype I] [DecidableEq I]
    (E F : Fin 4 → Matrix I I ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hF : ∀ b, (F b).PosSemidef) :
    ((∑ a, E a) * (∑ b, F b)).trace.re -
        ((fourthMode E)ᴴ * fourthMode F).trace.re +
        ((fourthMode E)ᴴ * fourthMode F).trace.im =
      2 * ∑ a : Fin 4, ∑ b : Fin 4, quadrantCoefficient a b * (E a * F b).trace.re := by
  unfold fourthMode
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    fun a => (hE a).isHermitian.eq]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul,
    trace_smul, smul_eq_mul, Complex.re_sum, Complex.im_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hz : (E a * F b).trace.im = 0 := ((positive_trace_product (hE a) (hF b)).2).symm
  simp only [← mul_assoc, Complex.mul_re, Complex.mul_im, hz, mul_zero, sub_zero, zero_add]
  have h := congrArg (fun x : ℝ => x * (E a * F b).trace.re) (fourthMode_scalar a b)
  simp only [Complex.mul_re, Complex.mul_im] at h
  linear_combination h

/-- The overlap cost always dominates the support mismatch for fourth-mode
operators whose spectral blocks are positive. -/
theorem fourthMode_trace_cost_nonneg {I : Type*} [Fintype I] [DecidableEq I]
    (E F : Fin 4 → Matrix I I ℂ)
    (hE : ∀ a, (E a).PosSemidef) (hF : ∀ b, (F b).PosSemidef) :
    0 ≤ ((∑ a, E a) * (∑ b, F b)).trace.re -
        ((fourthMode E)ᴴ * fourthMode F).trace.re +
        ((fourthMode E)ᴴ * fourthMode F).trace.im := by
  rw [fourthMode_trace_cost E F hE hF]
  apply mul_nonneg (by norm_num)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg _ (positive_trace_product (hE a) (hF b)).1
  unfold quadrantCoefficient
  split <;> norm_num


variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The four cyclic powers form an algebra with identity the support projection. -/
structure PartialFourth (Q V : Matrix I I ℂ) : Prop where
  left : Vᴴ * V = Q
  right : V * Vᴴ = Q
  fourth : V ^ 4 = Q
  idem : Q * Q = Q

namespace PartialFourth

variable {Q V : Matrix I I ℂ} (h : PartialFourth Q V)
include h

theorem support_adjoint : Qᴴ = Q := by rw [← h.left, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem mul_support : V * Q = V := by
  have hh : (V - V * Q)ᴴ * (V - V * Q) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, h.support_adjoint]
    rw [sub_mul, mul_sub, mul_sub]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, h.left, h.idem,
      sub_self]
  exact (sub_eq_zero.mp (conjTranspose_mul_self_eq_zero.mp hh)).symm

theorem support_mul : Q * V = V := by
  rw [← h.right, mul_assoc, h.left, h.mul_support]

theorem adjoint_eq_cube : Vᴴ = V ^ 3 := by
  have hstar : Vᴴ * Q = Vᴴ := by
    simpa only [Matrix.conjTranspose_mul, h.support_adjoint] using congrArg Matrix.conjTranspose h.support_mul
  calc
    Vᴴ = Vᴴ * V ^ 4 := by rw [h.fourth, hstar]
    _ = (Vᴴ * V) * V ^ 3 := by rw [show V ^ 4 = V * V ^ 3 by rw [← pow_succ', show 3 + 1 = 4 by decide], ← mul_assoc]
    _ = _ := by
      rw [h.left, pow_succ' V 2, ← mul_assoc, h.support_mul]

theorem pow_five : V ^ 5 = V := by
  rw [show V ^ 5 = V ^ 4 * V by rfl, h.fourth, h.support_mul]

theorem pow_six : V ^ 6 = V ^ 2 := by
  rw [show V ^ 6 = V ^ 5 * V by rfl, h.pow_five, pow_two]

theorem pow_two_adjoint : (V ^ 2)ᴴ = V ^ 2 := by
  rw [pow_two, Matrix.conjTranspose_mul, h.adjoint_eq_cube, ← pow_add, h.pow_six, pow_two]

theorem pow_three_adjoint : (V ^ 3)ᴴ = V := by
  rw [← h.adjoint_eq_cube, Matrix.conjTranspose_conjTranspose]

end PartialFourth

/-- The four real/imaginary modes, before dividing by four. -/
def fourthAmplitudes (Q V : Matrix I I ℂ) (a : Fin 4) : Matrix I I ℂ :=
  if a.val = 0 then Q + V + V ^ 2 + V ^ 3
  else if a.val = 1 then Q + (-Complex.I) • V - V ^ 2 + Complex.I • V ^ 3
  else if a.val = 2 then Q - V + V ^ 2 - V ^ 3
  else Q + Complex.I • V - V ^ 2 + (-Complex.I) • V ^ 3

private theorem amplitudes_star {Q V : Matrix I I ℂ} (h : PartialFourth Q V)
    (a : Fin 4) : (fourthAmplitudes Q V a)ᴴ = fourthAmplitudes Q V a := by
  fin_cases a <;>
    norm_num [fourthAmplitudes, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, h.support_adjoint, h.adjoint_eq_cube, h.pow_two_adjoint,
      h.pow_three_adjoint, star_neg, Complex.star_def, Complex.conj_I] <;> abel

/-- The four spectral summands reconstructed from the polynomial projectors. -/
def fourthBlocks (Q V : Matrix I I ℂ) (a : Fin 4) : Matrix I I ℂ :=
  (1 / 4 : ℂ) • fourthAmplitudes Q V a

theorem fourthBlocks_sum (Q V : Matrix I I ℂ) : ∑ a, fourthBlocks Q V a = Q := by
  norm_num [Fin.sum_univ_four, fourthBlocks, fourthAmplitudes, Fin.coe_ofNat_eq_mod]
  module

theorem fourthMode_blocks (Q V : Matrix I I ℂ) : fourthMode (fourthBlocks Q V) = V := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  norm_num [fourthMode, Fin.sum_univ_four, fourthBlocks, fourthAmplitudes, Fin.coe_ofNat_eq_mod,
    h2, h3]
  match_scalars <;> ring_nf <;> norm_num [h2]


private theorem amplitudes_square {Q V : Matrix I I ℂ} (h : PartialFourth Q V)
    (a : Fin 4) :
    fourthAmplitudes Q V a * fourthAmplitudes Q V a = (4 : ℂ) • fourthAmplitudes Q V a := by
  have hleft (m : ℕ) : Q * V ^ (m + 1) = V ^ (m + 1) := by
    rw [pow_succ', ← mul_assoc, h.support_mul]
  have hright (m : ℕ) : V ^ (m + 1) * Q = V ^ (m + 1) := by
    rw [pow_succ, mul_assoc, h.mul_support]
  have h11 : V * V = V ^ 2 := (pow_two V).symm
  have h12 : V * V ^ 2 = V ^ 3 := (pow_succ' V 2).symm
  have h21 : V ^ 2 * V = V ^ 3 := (pow_succ V 2).symm
  have h13 : V * V ^ 3 = Q := (pow_succ' V 3).symm.trans h.fourth
  have h31 : V ^ 3 * V = Q := (pow_succ V 3).symm.trans h.fourth
  have h22 : V ^ 2 * V ^ 2 = Q := (pow_add V 2 2).symm.trans h.fourth
  have h23 : V ^ 2 * V ^ 3 = V := (pow_add V 2 3).symm.trans h.pow_five
  have h32 : V ^ 3 * V ^ 2 = V := (pow_add V 3 2).symm.trans h.pow_five
  have h33 : V ^ 3 * V ^ 3 = V ^ 2 := (pow_add V 3 3).symm.trans h.pow_six
  fin_cases a <;>
    norm_num [fourthAmplitudes, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, h.idem, h.mul_support, h.support_mul,
      show Q * V ^ 2 = V ^ 2 from hleft 1,
      show Q * V ^ 3 = V ^ 3 from hleft 2,
      show V ^ 2 * Q = V ^ 2 from hright 1,
      show V ^ 3 * Q = V ^ 3 from hright 2,
      h11, h12, h21, h13, h31, h22, h23, h32, h33] <;>
    match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

theorem fourthBlocks_pos {Q V : Matrix I I ℂ} (h : PartialFourth Q V)
    (a : Fin 4) : (fourthBlocks Q V a).PosSemidef := by
  have hh := posSemidef_conjTranspose_mul_self (fourthAmplitudes Q V a)
  rw [amplitudes_star h, amplitudes_square h] at hh
  have hh' := hh.smul (show (0 : ℂ) ≤ 1 / 16 by
    exact (Complex.nonneg_iff.mpr ⟨by simp, by norm_num⟩))
  convert hh' using 1
  unfold fourthBlocks
  rw [smul_smul]
  norm_num


theorem FourierSupport_sq {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    FourierSupport P j * FourierSupport P j = FourierSupport P j := by
  unfold FourierSupport cycleSupport
  rw [band_mul]
  change band id _ = band id _
  congr 1
  funext t
  exact rangeProjection_sq (P t) (fun a => phase (-2 * Real.pi * j.val * a.val / d))
    (fun _ => phase_unit _)

theorem FourierTransport_partialFourth {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    PartialFourth (FourierSupport P j) (FourierTransport P j) :=
  ⟨FourierTransport_star_mul P j, FourierTransport_mul_star P j,
    FourierTransport_fourth P j, FourierSupport_sq P j⟩

/-- A positive fourth-root block of the actual phased clock transport. -/
def FourierBlock {n d : ℕ} (P : Strategy n d) (j : Fin d) (a : Fin 4) :
    Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ :=
  fourthBlocks (FourierSupport P j) (FourierTransport P j) a

theorem FourierBlock_positive {n d : ℕ} (P : Strategy n d) (j : Fin d) (a : Fin 4) :
    (FourierBlock P j a).PosSemidef :=
  fourthBlocks_pos (FourierTransport_partialFourth P j) a

def correlationCost {n d : ℕ} (P : Strategy n d) (j k : Fin d) : ℝ :=
  (1 - (normalizedCorrelation P j k).re + (normalizedCorrelation P j k).im) / 2

/-- Exact cost decomposition for the actual transports. The second term is
nonnegative even when the support projections for distinct frequencies differ. -/
theorem FourierTransport_cost_decomp {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (j k : Fin d) :
    correlationCost P j k = normalizedSupportDefect P j k / 2 +
      (∑ a : Fin 4, ∑ b : Fin 4, quadrantCoefficient a b *
        (FourierBlock P j a * FourierBlock P k b).trace.re) / (4 * n) := by
  have h := fourthMode_trace_cost (FourierBlock P j) (FourierBlock P k)
    (FourierBlock_positive P j) (FourierBlock_positive P k)
  have hm (l : Fin d) : fourthMode (FourierBlock P l) = FourierTransport P l :=
    fourthMode_blocks _ _
  simp only [hm, FourierBlock, fourthBlocks_sum] at h
  unfold FourierBlock
  unfold correlationCost normalizedCorrelation normalizedSupportDefect
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [show (4 * n : ℂ) = ((4 * n : ℝ) : ℂ) by push_cast; rfl]
  simp only [div_eq_mul_inv, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  field_simp
  linear_combination h

theorem correlationCost_ge_half_support {n d : ℕ} (hn : 0 < n)
    (P : Strategy n d) (j k : Fin d) :
    normalizedSupportDefect P j k / 2 ≤ correlationCost P j k := by
  rw [FourierTransport_cost_decomp hn]
  apply le_add_of_nonneg_right
  apply div_nonneg _ (by positivity)
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro b _
  apply mul_nonneg _ (positive_trace_product (FourierBlock_positive P j a)
    (FourierBlock_positive P k b)).1
  unfold quadrantCoefficient
  split <;> norm_num

/-- Universal lower bound on the sum of overlap costs. -/
theorem correlationCost_pair_sum_ge {n d : ℕ} (hn : 0 < n) (P : Strategy n d) :
    (d : ℝ)^2 * nonprojectivity P / (16 * n) ≤
      ∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0 := by
  calc
    _ = (∑ j : Fin d, ∑ k : Fin d,
          if j < k then normalizedSupportDefect P j k else 0) / 2 := by
      rw [normalizedSupportDefect_pair_sum hn]
      ring
    _ ≤ _ := by
      simp_rw [Finset.sum_div]
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro k _
      by_cases hjk : j < k
      · simp only [hjk, ite_true]
        exact correlationCost_ge_half_support hn P j k
      · simp [hjk]


/-- The normalized analytic gap that is bounded by the partition argument. -/
def scaledBellGap {n d : ℕ} (P : Strategy n d) : ℝ :=
  ((d : ℝ) - 1) / (8 * d) * (fourierValue d - bellValue P)

/-- The uniform scaled gap estimate implies the explicit Bell-value deficit bound. -/
theorem deficit_of_uniform_cost {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (P : Strategy n d)
    (hUniform :
      (1 / (8 * (d : ℝ)^2 * (d + 1))) *
        (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
        scaledBellGap P) :
    0 ≤ (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ∧
      (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) * nonprojectivity P ≤
        fourierValue d - bellValue P := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have hd₁ : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hd₂ : (0 : ℝ) < (d : ℝ)^2 - 1 := by nlinarith
  constructor
  · exact mul_nonneg (by positivity) (nonprojectivity_nonneg P)
  · have hcost := correlationCost_pair_sum_ge hn P
    have hchain := (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤
      (1 / (8 * (d : ℝ)^2 * (d + 1))))).trans hUniform
    calc
      _ = (8 * (d : ℝ) / ((d : ℝ) - 1)) *
          ((1 / (8 * (d : ℝ)^2 * (d + 1))) *
            ((d : ℝ)^2 * nonprojectivity P / (16 * n))) := by
        field_simp
        ring
      _ ≤ (8 * (d : ℝ) / ((d : ℝ) - 1)) * scaledBellGap P :=
        mul_le_mul_of_nonneg_left hchain (by positivity)
      _ = _ := by
        unfold scaledBellGap
        field_simp


theorem FourierSupport_positive {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    (FourierSupport P j).PosSemidef :=
  FourierTransport_star_mul P j ▸ posSemidef_conjTranspose_mul_self (FourierTransport P j)

theorem FourierSupport_complement_positive {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    (1 - FourierSupport P j).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1 - FourierSupport P j)
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    (FourierSupport_positive P j).isHermitian.eq, sub_mul, one_mul, mul_sub, mul_one,
    FourierSupport_sq, sub_self, sub_zero] at h
  exact h

theorem normalizedSupportDefect_nonneg {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (j k : Fin d) :
    0 ≤ normalizedSupportDefect P j k := by
  have h := (positive_trace_product (FourierSupport_positive P j)
    (FourierSupport_complement_positive P k)).1
  rw [Matrix.mul_sub, Matrix.mul_one, trace_sub, Complex.sub_re, FourierSupport_trace] at h
  have h' : (FourierSupport P j * FourierSupport P k).trace.re ≤ 4 * (n : ℝ) := by
    simpa [Complex.mul_re] using sub_nonneg.mp h
  apply sub_nonneg.mpr
  exact (div_le_one (by positivity : (0 : ℝ) < 4 * n)).mpr h'

theorem correlationCost_nonneg {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (j k : Fin d) :
    0 ≤ correlationCost P j k :=
  (div_nonneg (normalizedSupportDefect_nonneg hn P j k) (by norm_num)).trans
    (correlationCost_ge_half_support hn P j k)

theorem correlationCost_zero_of_uniform_equality {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d)
    (hUniform :
      (1 / (8 * (d : ℝ)^2 * (d + 1))) *
        (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
      scaledBellGap P)
    (hEq : bellValue P = fourierValue d) :
    ∀ j k : Fin d, j < k → correlationCost P j k = 0 := by
  let f (j k : Fin d) := if j < k then correlationCost P j k else 0
  have hf (j k) : 0 ≤ f j k := by
    unfold f
    split
    · exact correlationCost_nonneg hn _ _ _
    · exact le_rfl
  have h : (1 / (8 * (d : ℝ)^2 * (d + 1))) * (∑ j, ∑ k, f j k) ≤ 0 := by
    simpa [scaledBellGap, hEq] using hUniform
  have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsum := le_antisymm (nonpos_of_mul_nonpos_right h (by positivity))
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => hf j k)
  intro j k hjk
  have hj := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => Finset.sum_nonneg fun k _ => hf j k)).mp hsum
    j (Finset.mem_univ j)
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k (_ : k ∈ Finset.univ) => hf j k)).mp hj k (Finset.mem_univ k)
  simpa [f, hjk] using hk

theorem FourierSupport_eq_of_zero_defect {n d : ℕ} (hn : 0 < n) (P : Strategy n d)
    (j k : Fin d) (hzero : normalizedSupportDefect P j k = 0) :
    FourierSupport P j = FourierSupport P k := by
  let A := FourierSupport P j
  let B := FourierSupport P k
  have ha : Aᴴ = A := (FourierSupport_positive P j).isHermitian.eq
  have hb : Bᴴ = B := (FourierSupport_positive P k).isHermitian.eq
  have hA : A * A = A := FourierSupport_sq P j
  have hB : B * B = B := FourierSupport_sq P k
  have htA : A.trace = 4 * (n : ℂ) := FourierSupport_trace P j
  have htB : B.trace = 4 * (n : ℂ) := FourierSupport_trace P k
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have htrace : (A * B).trace = 4 * (n : ℂ) := by
    have h0 : 1 - (A * B).trace.re / (4 * n) = 0 := hzero
    have h1 : (A * B).trace.re / (4 * n) = 1 := by linarith
    apply Complex.ext
    · have he := (div_eq_iff (by positivity : (4 * n : ℝ) ≠ 0)).mp h1
      simpa [Complex.mul_re] using he
    · simpa [Complex.mul_im] using
        (positive_trace_product (FourierSupport_positive P j) (FourierSupport_positive P k)).2.symm
  apply sub_eq_zero.mp
  apply trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [Matrix.conjTranspose_sub, ha, hb, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hA, hB,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, trace_mul_comm B A, htrace, htA, htB]
  ring


/-- The uniform cost bound forces projectivity and coincident Fourier support projections
for strategies attaining the Fourier value. -/
theorem projective_common_support_of_uniform_equality {n d : ℕ}
    (hn : 0 < n) (hd : 2 ≤ d) (P : Strategy n d)
    (hUniform :
      (1 / (8 * (d : ℝ)^2 * (d + 1))) *
        (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
      scaledBellGap P)
    (hEq : bellValue P = fourierValue d) :
    (∀ t a, (P t).effect a * (P t).effect a = (P t).effect a) ∧
      (∀ j k, FourierSupport P j = FourierSupport P k) := by
  have hDef := deficit_of_uniform_cost hn hd P hUniform
  rw [hEq, sub_self] at hDef
  have hzero := le_antisymm hDef.2 hDef.1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by linarith
  have hd₂ : (0 : ℝ) < (d : ℝ)^2 - 1 := by nlinarith
  have hcoef : 0 < (d : ℝ) / (16 * n * ((d : ℝ)^2 - 1)) := by positivity
  constructor
  · exact projective_of_nonprojectivity_eq_zero P
      ((mul_eq_zero.mp hzero).resolve_left hcoef.ne')
  · have h (j k : Fin d) (hjk : j < k) : FourierSupport P j = FourierSupport P k := by
      apply FourierSupport_eq_of_zero_defect hn
      have hcost := correlationCost_ge_half_support hn P j k
      rw [correlationCost_zero_of_uniform_equality hn hd P hUniform hEq j k hjk] at hcost
      linarith [normalizedSupportDefect_nonneg hn P j k]
    intro j k
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact h j k hjk
    · rfl
    · exact (h k j hkj).symm


theorem fourthBlocks_idempotent {Q V : Matrix I I ℂ} (h : PartialFourth Q V)
    (a : Fin 4) :
    fourthBlocks Q V a * fourthBlocks Q V a = fourthBlocks Q V a := by
  unfold fourthBlocks
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, amplitudes_square h, smul_smul]
  norm_num

theorem FourierBlock_idempotent {n d : ℕ} (P : Strategy n d) (j : Fin d) (a : Fin 4) :
    FourierBlock P j a * FourierBlock P j a = FourierBlock P j a :=
  fourthBlocks_idempotent (FourierTransport_partialFourth P j) a

end Vienna27B
