module

public import Vienna27B.AnalyticKernel

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace Vienna27B

variable {I : Type*} [Fintype I]

private theorem trace_gram_nonneg (X : Matrix I I ℂ) :
    0 ≤ (Xᴴ * X).trace.re := (posSemidef_conjTranspose_mul_self X).trace_nonneg.1

private theorem trace_adjoint_pair_re (X Y : Matrix I I ℂ) :
    (Xᴴ * Y).trace.re = (Yᴴ * X).trace.re := by
  have h := congrArg Complex.re (trace_conjTranspose (Xᴴ * Y))
  simpa [Matrix.conjTranspose_mul, Complex.star_def] using h.symm

/-- Real Hilbert–Schmidt overlap is controlled by the two squared norms.
This form follows directly from the positivity of the sums and differences. -/
theorem hilbertSchmidt_real_two_abs_le (X Y : Matrix I I ℂ) :
    2 * |(Xᴴ * Y).trace.re| ≤ (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re := by
  have hpos := trace_gram_nonneg (X + Y)
  have hneg := trace_gram_nonneg (X - Y)
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, add_mul, mul_add,
    sub_mul, mul_sub, trace_add, trace_sub, Complex.add_re, Complex.sub_re,
    trace_adjoint_pair_re Y X] at hpos hneg
  by_cases h : 0 ≤ (Xᴴ * Y).trace.re
  · rw [abs_of_nonneg h]; linarith
  · rw [abs_of_neg (lt_of_not_ge h)]; linarith

theorem hilbertSchmidt_imag_two_abs_le (X Y : Matrix I I ℂ) :
    2 * |(Xᴴ * Y).trace.im| ≤ (Xᴴ * X).trace.re + (Yᴴ * Y).trace.re := by
  have h := hilbertSchmidt_real_two_abs_le X (Complex.I • Y)
  rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, Complex.star_def, Complex.conj_I, neg_mul, ← pow_two,
    Complex.I_sq, neg_neg, one_smul, trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, abs_neg] at h
  exact h

private theorem trace_projection_square (E F : Matrix I I ℂ)
    (hE : Eᴴ = E) (hF : Fᴴ = F) (hE2 : E * E = E) (hF2 : F * F = F) :
    ((F * E)ᴴ * (F * E)).trace = (E * F).trace := by
  rw [Matrix.conjTranspose_mul, hE, hF, ← mul_assoc _ F E, mul_assoc E F F,
    hF2, trace_mul_comm _ E, ← mul_assoc E E F, hE2]

/-- The triangle term of three projections admits the exact two-edge
Hilbert–Schmidt majorant around their common middle projection. -/
theorem projection_triangle_real {E F G : Matrix I I ℂ}
    (hE : Eᴴ = E) (hF : Fᴴ = F) (hG : Gᴴ = G)
    (hE2 : E * E = E) (hF2 : F * F = F) (hG2 : G * G = G) :
    2 * |(E * F * G).trace.re| ≤ (E * F).trace.re + (F * G).trace.re := by
  have h := hilbertSchmidt_real_two_abs_le (F * E) (F * G)
  rw [trace_projection_square E F hE hF hE2 hF2,
    trace_projection_square G F hG hF hG2 hF2, trace_mul_comm G F] at h
  have ht : (F * E)ᴴ * (F * G) = E * F * G := by
    rw [Matrix.conjTranspose_mul, hE, hF, ← mul_assoc _ F G, mul_assoc E F F, hF2]
  rwa [ht] at h

theorem projection_triangle_imag {E F G : Matrix I I ℂ}
    (hE : Eᴴ = E) (hF : Fᴴ = F) (hG : Gᴴ = G)
    (hE2 : E * E = E) (hF2 : F * F = F) (hG2 : G * G = G) :
    2 * |(E * F * G).trace.im| ≤ (E * F).trace.re + (F * G).trace.re := by
  have h := hilbertSchmidt_imag_two_abs_le (F * E) (F * G)
  rw [trace_projection_square E F hE hF hE2 hF2,
    trace_projection_square G F hG hF hG2 hF2, trace_mul_comm G F] at h
  have ht : (F * E)ᴴ * (F * G) = E * F * G := by
    rw [Matrix.conjTranspose_mul, hE, hF, ← mul_assoc _ F G, mul_assoc E F F, hF2]
  rwa [ht] at h


/-- Real two-block overlap at the specified cyclic offset. -/
def blockOffsetOverlap (E F : Fin 4 → Matrix I I ℂ) (x : Fin 4) : ℝ :=
  ∑ a : Fin 4, (E a * F (a + x)).trace.re

/-- Real triple-block overlap at the two cyclic offsets. -/
def tripleOffsetOverlap (E F G : Fin 4 → Matrix I I ℂ) (x y : Fin 4) : ℝ :=
  ∑ a : Fin 4, (E a * F (a + x) * G (a + x + y)).trace.re

theorem blockOffsetOverlap_nonneg [DecidableEq I] (E F : Fin 4 → Matrix I I ℂ) (x : Fin 4)
    (hE : ∀ a, (E a).PosSemidef) (hF : ∀ b, (F b).PosSemidef) :
    0 ≤ blockOffsetOverlap E F x :=
  Finset.sum_nonneg fun _ _ => (positive_trace_product (hE _) (hF _)).1

structure ProjectionFamily (E : Fin 4 → Matrix I I ℂ) : Prop where
  adjoint : ∀ a, (E a)ᴴ = E a
  idem : ∀ a, E a * E a = E a

theorem tripleOffsetOverlap_bound_12 (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G)
    (x y : Fin 4) :
    2 * |tripleOffsetOverlap E F G x y| ≤ blockOffsetOverlap E F x + blockOffsetOverlap F G y := by
  unfold tripleOffsetOverlap blockOffsetOverlap
  calc
    _ ≤ 2 * ∑ a : Fin 4, |(E a * F (a + x) * G (a + x + y)).trace.re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ a : Fin 4, 2 * |(E a * F (a + x) * G (a + x + y)).trace.re| := by rw [Finset.mul_sum]
    _ ≤ ∑ a : Fin 4, ((E a * F (a + x)).trace.re + (F (a + x) * G (a + x + y)).trace.re) :=
      Finset.sum_le_sum fun _ _ => projection_triangle_real
        (hE.adjoint _) (hF.adjoint _) (hG.adjoint _) (hE.idem _) (hF.idem _) (hG.idem _)
    _ = _ := by
      have hs : (∑ a : Fin 4, (F (a + x) * G (a + x + y)).trace.re) =
          ∑ a : Fin 4, (F a * G (a + y)).trace.re :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => (F a * G (a + y)).trace.re)
      rw [Finset.sum_add_distrib, hs]

theorem tripleOffsetOverlap_bound_13 (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G)
    (x y : Fin 4) :
    2 * |tripleOffsetOverlap E F G x y| ≤ blockOffsetOverlap E F x + blockOffsetOverlap E G (x+y) := by
  unfold tripleOffsetOverlap blockOffsetOverlap
  calc
    _ ≤ 2 * ∑ a : Fin 4, |(E a * F (a + x) * G (a + x + y)).trace.re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ a : Fin 4, 2 * |(E a * F (a + x) * G (a + x + y)).trace.re| := by rw [Finset.mul_sum]
    _ ≤ ∑ a : Fin 4, ((E a * G (a + (x + y))).trace.re + (E a * F (a + x)).trace.re) := by
      apply Finset.sum_le_sum
      intro a _
      rw [trace_mul_cycle, add_assoc, trace_mul_comm (E a) (G (a + (x + y)))]
      exact projection_triangle_real
        (hG.adjoint _) (hE.adjoint _) (hF.adjoint _) (hG.idem _) (hE.idem _) (hF.idem _)
    _ = _ := by rw [Finset.sum_add_distrib, add_comm]

theorem tripleOffsetOverlap_bound_23 (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G)
    (x y : Fin 4) :
    2 * |tripleOffsetOverlap E F G x y| ≤ blockOffsetOverlap F G y + blockOffsetOverlap E G (x+y) := by
  unfold tripleOffsetOverlap blockOffsetOverlap
  calc
    _ ≤ 2 * ∑ a : Fin 4, |(E a * F (a + x) * G (a + x + y)).trace.re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ = ∑ a : Fin 4, 2 * |(E a * F (a + x) * G (a + x + y)).trace.re| := by rw [Finset.mul_sum]
    _ ≤ ∑ a : Fin 4, ((F (a + x) * G (a + x + y)).trace.re +
                       (E a * G (a + (x + y))).trace.re) := by
      apply Finset.sum_le_sum
      intro a _
      rw [← trace_mul_cycle (F (a + x)) (G (a + x + y)) (E a),
        ← add_assoc a x y, trace_mul_comm (E a) (G (a + x + y))]
      exact projection_triangle_real
        (hF.adjoint _) (hG.adjoint _) (hE.adjoint _) (hF.idem _) (hG.idem _) (hE.idem _)
    _ = _ := by
      have hs : (∑ a : Fin 4, (F (a + x) * G (a + x + y)).trace.re) =
          ∑ a : Fin 4, (F a * G (a + y)).trace.re :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => (F a * G (a + y)).trace.re)
      rw [Finset.sum_add_distrib, hs]

theorem FourierBlock_projectionFamily {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    ProjectionFamily (FourierBlock P j) :=
  ⟨fun a => (FourierBlock_positive P j a).isHermitian.eq, FourierBlock_idempotent P j⟩


private theorem projected_trace_pair (X Y N : Matrix I I ℂ)
    (hN : Nᴴ = N) (hN2 : N * N = N) :
    ((X * N)ᴴ * (Y * N)).trace = (Xᴴ * Y * N).trace := by
  rw [Matrix.conjTranspose_mul, hN, mul_assoc N, trace_mul_comm N,
    mul_assoc (Xᴴ), mul_assoc Y N N, hN2, ← mul_assoc]

/-- Cost of inserting the omitted support complement into a transport
correlation, using the individual support losses on the other two edges. -/
theorem transport_complement_error {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    2 * |((FourierTransport P i)ᴴ * FourierTransport P j * (1 - FourierSupport P k)).trace.im| ≤
      ((4 * n : ℝ) - (FourierSupport P i * FourierSupport P k).trace.re) +
      ((4 * n : ℝ) - (FourierSupport P j * FourierSupport P k).trace.re) := by
  let N := (1 - FourierSupport P k)
  have hN : Nᴴ = N := (FourierSupport_complement_positive P k).isHermitian.eq
  have hN2 : N * N = N := by
    dsimp [N]
    rw [sub_mul, one_mul, mul_sub, mul_one, FourierSupport_sq, sub_self, sub_zero]
  have h := hilbertSchmidt_imag_two_abs_le (FourierTransport P i * N) (FourierTransport P j * N)
  rw [projected_trace_pair _ _ _ hN hN2, projected_trace_pair _ _ _ hN hN2,
    projected_trace_pair _ _ _ hN hN2, FourierTransport_star_mul P i,
    FourierTransport_star_mul P j] at h
  simpa [N, Matrix.mul_sub, trace_sub, FourierSupport_trace, Complex.sub_re, Complex.mul_re] using h

/-- Real error in the triple-block expansion when the middle support is
replaced with the identity. -/
theorem block_complement_error {n d : ℕ} (P : Strategy n d) (i j k : Fin d) (x : Fin 4) :
    2 * |∑ a : Fin 4, (FourierBlock P i a * (1 - FourierSupport P j) *
      FourierBlock P k (a + x)).trace.re| ≤
      ((4 * n : ℝ) - (FourierSupport P i * FourierSupport P j).trace.re) +
      ((4 * n : ℝ) - (FourierSupport P k * FourierSupport P j).trace.re) := by
  let N := (1 - FourierSupport P j)
  have hN : Nᴴ = N := (FourierSupport_complement_positive P j).isHermitian.eq
  have hN2 : N * N = N := by
    dsimp [N]
    rw [sub_mul, one_mul, mul_sub, mul_one, FourierSupport_sq, sub_self, sub_zero]
  change 2 * |∑ a : Fin 4, (FourierBlock P i a * N *
      FourierBlock P k (a + x)).trace.re| ≤ _
  calc
    _ ≤ 2 * ∑ a : Fin 4, |(FourierBlock P i a * N * FourierBlock P k (a + x)).trace.re| :=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
    _ ≤ ∑ a : Fin 4, ((FourierBlock P i a * N).trace.re + (N * FourierBlock P k (a + x)).trace.re) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => projection_triangle_real
        ((FourierBlock_projectionFamily P i).adjoint a) hN
        ((FourierBlock_projectionFamily P k).adjoint (a + x))
        (FourierBlock_idempotent P i a) hN2 (FourierBlock_idempotent P k (a + x))
    _ = _ := by
      have hs : (∑ a : Fin 4, (N * FourierBlock P k (a + x)).trace.re) =
          ∑ a : Fin 4, (N * FourierBlock P k a).trace.re :=
        Equiv.sum_comp (Equiv.addRight x) (fun a => (N * FourierBlock P k a).trace.re)
      rw [Finset.sum_add_distrib, hs, ← Complex.re_sum, ← Complex.re_sum, ← trace_sum,
        ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
      unfold FourierBlock
      rw [fourthBlocks_sum, fourthBlocks_sum, trace_mul_comm N]
      simp [N, Matrix.mul_sub, trace_sub, FourierSupport_trace, Complex.sub_re, Complex.mul_re]


private theorem projected_trace_pair_left (X Y N : Matrix I I ℂ)
    (hN : Nᴴ = N) (hN2 : N * N = N) :
    ((N * X)ᴴ * (N * Y)).trace = (Xᴴ * N * Y).trace := by
  rw [Matrix.conjTranspose_mul, hN, mul_assoc (Xᴴ), ← mul_assoc N N Y, hN2, ← mul_assoc]

theorem transport_complement_error_middle {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    2 * |((FourierTransport P i)ᴴ * (1 - FourierSupport P k) * FourierTransport P j).trace.im| ≤
      ((4 * n : ℝ) - (FourierSupport P i * FourierSupport P k).trace.re) +
      ((4 * n : ℝ) - (FourierSupport P j * FourierSupport P k).trace.re) := by
  let N := (1 - FourierSupport P k)
  have hN : Nᴴ = N := (FourierSupport_complement_positive P k).isHermitian.eq
  have hN2 : N * N = N := by
    dsimp [N]
    rw [sub_mul, one_mul, mul_sub, mul_one, FourierSupport_sq, sub_self, sub_zero]
  have h := hilbertSchmidt_imag_two_abs_le (N * FourierTransport P i) (N * FourierTransport P j)
  rw [projected_trace_pair_left _ _ _ hN hN2, projected_trace_pair_left _ _ _ hN hN2,
    projected_trace_pair_left _ _ _ hN hN2,
    trace_mul_cycle ((FourierTransport P i)ᴴ) N (FourierTransport P i),
    trace_mul_cycle ((FourierTransport P j)ᴴ) N (FourierTransport P j),
    FourierTransport_mul_star P i, FourierTransport_mul_star P j] at h
  simpa [N, Matrix.mul_sub, trace_sub, FourierSupport_trace, Complex.sub_re, Complex.mul_re] using h

private theorem trace_triple_flip (E F G : Matrix I I ℂ)
    (hE : Eᴴ = E) (hF : Fᴴ = F) (hG : Gᴴ = G) :
    (E * G * F).trace = star ((E * F * G).trace) := by
  rw [← trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hE, hF, hG, ← mul_assoc G F E, trace_mul_cycle G F E]

/-- Symmetric insertion of a support removes the unwanted imaginary part of
the trace of three spectral blocks. -/
def insertedImag (X Y Q : Matrix I I ℂ) : ℝ :=
  ((Xᴴ * Y * Q).trace.im + (Xᴴ * Q * Y).trace.im) / 2

def rootPairImag (a b : Fin 4) : ℝ := (star (Complex.I ^ a.val) * Complex.I ^ b.val).im

theorem insertedImag_expansion (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G) :
    insertedImag (fourthMode E) (fourthMode F) (∑ c : Fin 4, G c) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        rootPairImag a b * (E a * F b * G c).trace.re := by
  unfold insertedImag fourthMode
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hE.adjoint]
  simp_rw [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, trace_sum,
    trace_smul, smul_eq_mul, Complex.im_sum]
  simp_rw [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.im_sum,
    Finset.mul_sum]
  simp only [Complex.im_sum]
  have hf : (∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
      (star (Complex.I ^ a.val) * (Complex.I ^ b.val * (E a * F b * G c).trace)).im) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
      (star (Complex.I ^ a.val) * (Complex.I ^ b.val * (E a * F b * G c).trace)).im := by
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hf]
  simp_rw [← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  rw [trace_triple_flip (E a) (F b) (G c) (hE.adjoint _) (hF.adjoint _) (hG.adjoint _)]
  unfold rootPairImag
  simp only [Complex.mul_im, Complex.mul_re, Complex.star_def, Complex.conj_im, Complex.conj_re]
  ring


theorem insertedImag_combo (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G) :
    insertedImag (fourthMode E) (fourthMode F) (∑ c : Fin 4, G c) +
      insertedImag (fourthMode F) (fourthMode G) (∑ a : Fin 4, E a) -
      insertedImag (fourthMode E) (fourthMode G) (∑ b : Fin 4, F b) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (rootPairImag a b + rootPairImag b c - rootPairImag a c) *
          (E a * F b * G c).trace.re := by
  rw [insertedImag_expansion E F G hE hF hG, insertedImag_expansion F G E hF hG hE,
    insertedImag_expansion E G F hE hG hF]
  have hswap₁ : (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
      rootPairImag b c * (F b * G c * E a).trace.re) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        rootPairImag b c * (E a * F b * G c).trace.re := by
    simp only [trace_mul_cycle (F _) (G _) (E _)]
    rw [show (∑ b : Fin 4, ∑ c : Fin 4, ∑ a : Fin 4,
      rootPairImag b c * (E a * F b * G c).trace.re) =
      ∑ b : Fin 4, ∑ a : Fin 4, ∑ c : Fin 4,
        rootPairImag b c * (E a * F b * G c).trace.re from Finset.sum_congr rfl
          (fun _ _ => Finset.sum_comm), Finset.sum_comm]
  have hswap₂ : (∑ a : Fin 4, ∑ c : Fin 4, ∑ b : Fin 4,
      rootPairImag a c * (E a * G c * F b).trace.re) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        rootPairImag a c * (E a * F b * G c).trace.re := by
    simp only [trace_triple_flip (E _) (F _) (G _) (hE.adjoint _) (hF.adjoint _) (hG.adjoint _),
      Complex.star_def, Complex.conj_re]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hswap₁, hswap₂]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- Coefficients in the symmetrically inserted cyclic trace. -/
def tripleCoefficient (x y : Fin 4) : ℝ :=
  if (x = 1 ∧ (y = 1 ∨ y = 2)) ∨ (x = 2 ∧ y = 1) then 2
  else if (x = 3 ∧ (y = 2 ∨ y = 3)) ∨ (x = 2 ∧ y = 3) then -2 else 0

private theorem tripleCoefficient_eval (a x y : Fin 4) :
    rootPairImag a (a + x) + rootPairImag (a + x) (a + x + y) -
        rootPairImag a (a + x + y) =
      tripleCoefficient x y := by
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, h2]; ring
  fin_cases a <;> fin_cases x <;> fin_cases y <;>
    norm_num [rootPairImag, tripleCoefficient, Fin.val_add, h2, h3, Complex.star_def,
      Complex.mul_im]

theorem insertedImag_combo_offsets (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G) :
    insertedImag (fourthMode E) (fourthMode F) (∑ c : Fin 4, G c) +
      insertedImag (fourthMode F) (fourthMode G) (∑ a : Fin 4, E a) -
      insertedImag (fourthMode E) (fourthMode G) (∑ b : Fin 4, F b) =
      ∑ x : Fin 4, ∑ y : Fin 4, tripleCoefficient x y * tripleOffsetOverlap E F G x y := by
  rw [insertedImag_combo E F G hE hF hG]
  have he (a : Fin 4) :
      (∑ b : Fin 4, ∑ c : Fin 4,
        (rootPairImag a b + rootPairImag b c - rootPairImag a c) *
          (E a * F b * G c).trace.re) =
        ∑ x : Fin 4, ∑ y : Fin 4,
          tripleCoefficient x y * (E a * F (a+x) * G (a+x+y)).trace.re := by
    have he₁ := Equiv.sum_comp (Equiv.addLeft a) (fun b : Fin 4 =>
      ∑ c : Fin 4, (rootPairImag a b + rootPairImag b c - rootPairImag a c) *
        (E a * F b * G c).trace.re)
    rw [← he₁]
    apply Finset.sum_congr rfl
    intro x _
    have he₂ := Equiv.sum_comp (Equiv.addLeft (a+x)) (fun c : Fin 4 =>
      (rootPairImag a (a+x) + rootPairImag (a+x) c - rootPairImag a c) *
        (E a * F (a+x) * G c).trace.re)
    exact he₂.symm.trans (Finset.sum_congr rfl (fun y _ => by
      change (rootPairImag a (a+x) + rootPairImag (a+x) (a+x+y) - rootPairImag a (a+x+y)) * _ = _
      rw [tripleCoefficient_eval]; rfl))
  simp only [he, tripleOffsetOverlap]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


theorem insertedImag_combo_six (E F G : Fin 4 → Matrix I I ℂ)
    (hE : ProjectionFamily E) (hF : ProjectionFamily F) (hG : ProjectionFamily G) :
    insertedImag (fourthMode E) (fourthMode F) (∑ c : Fin 4, G c) +
      insertedImag (fourthMode F) (fourthMode G) (∑ a : Fin 4, E a) -
      insertedImag (fourthMode E) (fourthMode G) (∑ b : Fin 4, F b) =
      2 * (tripleOffsetOverlap E F G 1 1 + tripleOffsetOverlap E F G 1 2 +
        tripleOffsetOverlap E F G 2 1 - tripleOffsetOverlap E F G 2 3 -
        tripleOffsetOverlap E F G 3 2 - tripleOffsetOverlap E F G 3 3) := by
  rw [insertedImag_combo_offsets E F G hE hF hG]
  norm_num [Fin.sum_univ_four, tripleCoefficient]
  ring

variable [DecidableEq I]

def tripleBlockGap {n d : ℕ} (P : Strategy n d) (i j k : Fin d) (x : Fin 4) : ℝ :=
  ∑ a : Fin 4, (FourierBlock P i a * (1 - FourierSupport P j) *
       FourierBlock P k (a+x)).trace.re

theorem tripleOffset_eliminate_33 {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    let E := FourierBlock P i
    let F := FourierBlock P j
    let G := FourierBlock P k
    tripleOffsetOverlap E F G 3 3 =
      blockOffsetOverlap E G 2 -
        tripleOffsetOverlap E F G 0 2 - tripleOffsetOverlap E F G 1 1 -
        tripleOffsetOverlap E F G 2 0 - tripleBlockGap P i j k 2 := by
  dsimp only
  have hterm (x : Fin 4) :
      blockOffsetOverlap (FourierBlock P i) (FourierBlock P k) x =
        (∑ y : Fin 4, tripleOffsetOverlap (FourierBlock P i) (FourierBlock P j)
          (FourierBlock P k) y (x-y)) + tripleBlockGap P i j k x := by
    unfold blockOffsetOverlap tripleOffsetOverlap tripleBlockGap
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hadd (y : Fin 4) : a + y + (x - y) = a+x := by abel
    simp only [hadd]
    have hs : (∑ y : Fin 4, (FourierBlock P i a * FourierBlock P j (a + y) *
          FourierBlock P k (a + x)).trace.re) =
        ∑ y : Fin 4, (FourierBlock P i a * FourierBlock P j y *
          FourierBlock P k (a + x)).trace.re :=
      Equiv.sum_comp (Equiv.addLeft a) (fun y => (FourierBlock P i a * FourierBlock P j y * FourierBlock P k (a+x)).trace.re)
    rw [hs, ← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.mul_sum]
    unfold FourierBlock
    rw [fourthBlocks_sum]
    rw [← Complex.add_re, ← trace_add, ← add_mul, ← Matrix.mul_add, add_sub_cancel]
    simp
  have hh := hterm 2
  norm_num [Fin.sum_univ_four, show ((2 : Fin 4) - 3) = 3 by decide] at hh
  linear_combination -hh

def supportLoss {n d : ℕ} (P : Strategy n d) (j k : Fin d) : ℝ :=
  (4 * n : ℝ) - (FourierSupport P j * FourierSupport P k).trace.re

theorem supportLoss_symm {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    supportLoss P j k = supportLoss P k j := by unfold supportLoss; rw [trace_mul_comm]

theorem supportLoss_nonneg {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    0 ≤ supportLoss P j k := by
  have h := (positive_trace_product (FourierSupport_positive P j)
    (FourierSupport_complement_positive P k)).1
  simpa [supportLoss, Matrix.mul_sub, trace_sub, FourierSupport_trace,
    Complex.sub_re, Complex.mul_re] using h

private theorem insertedImag_add (X Y A B : Matrix I I ℂ) :
    insertedImag X Y (A + B) = insertedImag X Y A + insertedImag X Y B := by
  unfold insertedImag
  simp only [Matrix.mul_add, add_mul, trace_add, Complex.add_im]
  ring

private theorem insertedImag_one (X Y : Matrix I I ℂ) :
    insertedImag X Y 1 = (Xᴴ * Y).trace.im := by
  unfold insertedImag
  rw [mul_one, mul_one]
  ring

theorem transport_symmetrized_complement_error {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    |((FourierTransport P i)ᴴ * FourierTransport P j).trace.im -
      insertedImag (FourierTransport P i) (FourierTransport P j) (FourierSupport P k)| ≤
      (supportLoss P i k + supportLoss P j k) / 2 := by
  rw [← insertedImag_one, show (1 : Matrix _ _ ℂ) =
    FourierSupport P k + (1 - FourierSupport P k) by abel, insertedImag_add]
  rw [add_sub_cancel_left]
  unfold insertedImag
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ht := transport_complement_error P i j k
  have hm := transport_complement_error_middle P i j k
  have hh := abs_add_le
    (((FourierTransport P i)ᴴ * FourierTransport P j * (1 - FourierSupport P k)).trace.im)
    (((FourierTransport P i)ᴴ * (1 - FourierSupport P k) * FourierTransport P j).trace.im)
  unfold supportLoss
  linarith


private theorem quadrantCoefficient_shift (a b : Fin 4) :
    quadrantCoefficient a (a + b) = if b = 1 ∨ b = 2 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> norm_num [quadrantCoefficient, Fin.val_add]

omit [DecidableEq I] in
theorem quadrantOverlap_sum (E F : Fin 4 → Matrix I I ℂ) :
    (∑ a : Fin 4, ∑ b : Fin 4, quadrantCoefficient a b * (E a * F b).trace.re) =
      blockOffsetOverlap E F 1 + blockOffsetOverlap E F 2 := by
  unfold blockOffsetOverlap
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  have hs : (∑ b : Fin 4, quadrantCoefficient a (a+b) * (E a * F (a+b)).trace.re) =
      ∑ b : Fin 4, quadrantCoefficient a b * (E a * F b).trace.re :=
    Equiv.sum_comp (Equiv.addLeft a) (fun b => quadrantCoefficient a b * (E a * F b).trace.re)
  rw [← hs]
  norm_num [Fin.sum_univ_four, quadrantCoefficient_shift]

def edgeBlockCost {n d : ℕ} (P : Strategy n d) (j k : Fin d) : ℝ :=
  blockOffsetOverlap (FourierBlock P j) (FourierBlock P k) 1 +
    blockOffsetOverlap (FourierBlock P j) (FourierBlock P k) 2

theorem correlationCost_scaling {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (j k : Fin d) :
    (4 * n : ℝ) * correlationCost P j k =
      supportLoss P j k / 2 + edgeBlockCost P j k := by
  rw [FourierTransport_cost_decomp hn, quadrantOverlap_sum]
  unfold normalizedSupportDefect supportLoss edgeBlockCost
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

private theorem six_offset_triangle_bound {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    |insertedImag (FourierTransport P i) (FourierTransport P j) (FourierSupport P k) +
      insertedImag (FourierTransport P j) (FourierTransport P k) (FourierSupport P i) -
      insertedImag (FourierTransport P i) (FourierTransport P k) (FourierSupport P j)| ≤
      4 * (edgeBlockCost P i j + edgeBlockCost P j k + edgeBlockCost P i k) +
        supportLoss P i j + supportLoss P k j := by
  let E := FourierBlock P i
  let F := FourierBlock P j
  let G := FourierBlock P k
  let T := tripleOffsetOverlap E F G
  let H₁ := blockOffsetOverlap E F
  let H₂ := blockOffsetOverlap F G
  let H₃ := blockOffsetOverlap E G
  let e := tripleBlockGap P i j k 2
  have hE := FourierBlock_projectionFamily P i
  have hF := FourierBlock_projectionFamily P j
  have hG := FourierBlock_projectionFamily P k
  have he := insertedImag_combo_six E F G hE hF hG
  change _ = 2 * (T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2 - T 3 3) at he
  have hm (l : Fin d) : fourthMode (FourierBlock P l) = FourierTransport P l :=
    fourthMode_blocks _ _
  have hs (l : Fin d) : ∑ a, FourierBlock P l a = FourierSupport P l :=
    fourthBlocks_sum _ _
  dsimp only [E, F, G] at he
  rw [hm, hm, hm, hs, hs, hs] at he
  have h33 : T 3 3 = H₃ 2 - T 0 2 - T 1 1 - T 2 0 - e :=
    tripleOffset_eliminate_33 P i j k
  rw [he, h33]
  have h11 : 2 * |T 1 1| ≤ H₁ 1 + H₂ 1 := tripleOffsetOverlap_bound_12 E F G hE hF hG 1 1
  have h12 : 2 * |T 1 2| ≤ H₁ 1 + H₂ 2 := tripleOffsetOverlap_bound_12 E F G hE hF hG 1 2
  have h21 : 2 * |T 2 1| ≤ H₁ 2 + H₂ 1 := tripleOffsetOverlap_bound_12 E F G hE hF hG 2 1
  have h23 : 2 * |T 2 3| ≤ H₁ 2 + H₃ 1 := tripleOffsetOverlap_bound_13 E F G hE hF hG 2 3
  have h32 : 2 * |T 3 2| ≤ H₂ 2 + H₃ 1 := tripleOffsetOverlap_bound_23 E F G hE hF hG 3 2
  have h02 : 2 * |T 0 2| ≤ H₂ 2 + H₃ 2 := tripleOffsetOverlap_bound_23 E F G hE hF hG 0 2
  have h20 : 2 * |T 2 0| ≤ H₁ 2 + H₃ 2 := tripleOffsetOverlap_bound_13 E F G hE hF hG 2 0
  have he' : 2 * |e| ≤ supportLoss P i j + supportLoss P k j := block_complement_error P i j k 2
  have h1 (x : Fin 4) : 0 ≤ H₁ x := blockOffsetOverlap_nonneg E F x
    (FourierBlock_positive P i) (FourierBlock_positive P j)
  have h2 (x : Fin 4) : 0 ≤ H₂ x := blockOffsetOverlap_nonneg F G x
    (FourierBlock_positive P j) (FourierBlock_positive P k)
  have h3 (x : Fin 4) : 0 ≤ H₃ x := blockOffsetOverlap_nonneg E G x
    (FourierBlock_positive P i) (FourierBlock_positive P k)
  have hr : T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2 -
      (H₃ 2 - T 0 2 - T 1 1 - T 2 0 - e) =
      ((T 1 1 + T 1 1) + T 1 2 + T 2 1 - T 2 3 - T 3 2 + T 0 2 + T 2 0 - H₃ 2 + e) := by ring
  rw [hr, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  change _ ≤ 4 * ((H₁ 1 + H₁ 2) + (H₂ 1 + H₂ 2) + (H₃ 1 + H₃ 2)) +
    supportLoss P i j + supportLoss P k j
  have ha := abs_add_le (T 1 1) (T 1 1)
  have hb := abs_add_le (T 1 1 + T 1 1) (T 1 2)
  have hc := abs_add_le (T 1 1 + T 1 1 + T 1 2) (T 2 1)
  have hd := abs_sub (T 1 1 + T 1 1 + T 1 2 + T 2 1) (T 2 3)
  have hf := abs_sub (T 1 1 + T 1 1 + T 1 2 + T 2 1 - T 2 3) (T 3 2)
  have hg := abs_add_le (T 1 1 + T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2) (T 0 2)
  have hh := abs_add_le (T 1 1 + T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2 + T 0 2) (T 2 0)
  have hi := abs_sub (T 1 1 + T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2 + T 0 2 + T 2 0) (H₃ 2)
  have hj := abs_add_le
    (T 1 1 + T 1 1 + T 1 2 + T 2 1 - T 2 3 - T 3 2 + T 0 2 + T 2 0 - H₃ 2) e
  rw [abs_of_nonneg (h3 2)] at hi
  linarith [h1 1, h1 2, h2 1, h2 2, h3 1, h3 2]


def unnormalizedTransportImag {n d : ℕ} (P : Strategy n d) (i j : Fin d) : ℝ :=
  ((FourierTransport P i)ᴴ * FourierTransport P j).trace.im

/-- The unnormalized triangle estimate, including all moving-support errors. -/
theorem transport_triangle_raw {n d : ℕ} (P : Strategy n d) (i j k : Fin d) :
    |unnormalizedTransportImag P i j + unnormalizedTransportImag P j k -
      unnormalizedTransportImag P i k| ≤
      4 * (edgeBlockCost P i j + edgeBlockCost P j k + edgeBlockCost P i k) +
        2 * (supportLoss P i j + supportLoss P j k + supportLoss P i k) := by
  let A := unnormalizedTransportImag P i j
  let B := unnormalizedTransportImag P j k
  let C := unnormalizedTransportImag P i k
  let a := insertedImag (FourierTransport P i) (FourierTransport P j) (FourierSupport P k)
  let b := insertedImag (FourierTransport P j) (FourierTransport P k) (FourierSupport P i)
  let c := insertedImag (FourierTransport P i) (FourierTransport P k) (FourierSupport P j)
  have ha : |A-a| ≤ (supportLoss P i k + supportLoss P j k)/2 :=
    transport_symmetrized_complement_error P i j k
  have hb : |B-b| ≤ (supportLoss P j i + supportLoss P k i)/2 :=
    transport_symmetrized_complement_error P j k i
  have hc : |C-c| ≤ (supportLoss P i j + supportLoss P k j)/2 :=
    transport_symmetrized_complement_error P i k j
  have hh : |a+b-c| ≤ 4 * (edgeBlockCost P i j + edgeBlockCost P j k + edgeBlockCost P i k) +
    supportLoss P i j + supportLoss P k j := six_offset_triangle_bound P i j k
  change |A+B-C| ≤ _
  rw [show A+B-C = (a+b-c)+(A-a)+(B-b)-(C-c) by ring]
  rw [supportLoss_symm P j i, supportLoss_symm P k i] at hb
  rw [supportLoss_symm P k j] at hc hh
  linarith [abs_add_le (a+b-c) (A-a), abs_add_le ((a+b-c)+(A-a)) (B-b),
    abs_sub ((a+b-c)+(A-a)+(B-b)) (C-c), supportLoss_nonneg P i k]

/-- Exact triangle estimate from the manuscript. No common-support
assumption is used; the complement errors are counted explicitly. -/
theorem transport_triangle {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (i j k : Fin d) :
    |(normalizedCorrelation P i j + normalizedCorrelation P j k -
      normalizedCorrelation P i k).im| ≤
      4 * (correlationCost P i j + correlationCost P j k + correlationCost P i k) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : (0 : ℝ) < 4 * n := by positivity
  have h := transport_triangle_raw P i j k
  have he (l m : Fin d) : (normalizedCorrelation P l m).im =
      unnormalizedTransportImag P l m / (4 * n) := by
    unfold normalizedCorrelation unnormalizedTransportImag
    rw [show (4 * n : ℂ) = ((4 * n : ℝ) : ℂ) by push_cast; rfl]
    simp only [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, zero_add]
  simp only [Complex.sub_im, Complex.add_im, he, ← add_div, ← sub_div, abs_div, abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  have h₁ := correlationCost_scaling hn P i j
  have h₂ := correlationCost_scaling hn P j k
  have h₃ := correlationCost_scaling hn P i k
  linarith

end Vienna27B
