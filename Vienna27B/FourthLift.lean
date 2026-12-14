module

public import Vienna27B.SignedSpectrum

@[expose] public section

noncomputable section

open Matrix Real MeasureTheory Set Filter

namespace Vienna27B

variable {ι : Type*} {n d : ℕ}

def slopeA : ℂ := (1 - Complex.I)/2
def slopeB : ℂ := (1 + Complex.I)/2

theorem slopeA_star : star slopeA = slopeB := by simp [slopeA, slopeB, sub_eq_add_neg]
theorem slopeB_star : star slopeB = slopeA := by simp [slopeA, slopeB, sub_eq_add_neg]

theorem slopeA_mul : slopeA * slopeA = -Complex.I/2 := by
  unfold slopeA
  linear_combination Complex.I_sq/4

theorem slopeB_mul : slopeB * slopeB = Complex.I/2 := by
  unfold slopeB
  linear_combination Complex.I_sq/4

theorem slopes_mul : slopeA * slopeB = 1/2 := by
  unfold slopeA slopeB
  linear_combination -Complex.I_sq/4

theorem slopeA_I : slopeA * Complex.I = slopeB := by
  unfold slopeA slopeB
  linear_combination -Complex.I_sq/2

theorem slopeB_I : slopeB * Complex.I = -slopeA := by
  unfold slopeA slopeB
  linear_combination Complex.I_sq/2

/-- Real part plus imaginary part, using the matrix adjoint. -/
def stripA (X : Matrix ι ι ℂ) := slopeA • X + slopeB • Xᴴ

/-- Real part minus imaginary part. -/
def stripB (X : Matrix ι ι ℂ) := slopeB • X + slopeA • Xᴴ

theorem stripA_hermitian (X : Matrix ι ι ℂ) : (stripA X)ᴴ = stripA X := by
  simp [stripA, slopeA_star, slopeB_star, add_comm]

theorem stripB_hermitian (X : Matrix ι ι ℂ) : (stripB X)ᴴ = stripB X := by
  simp [stripB, slopeA_star, slopeB_star, add_comm]

theorem stripA_I (X : Matrix ι ι ℂ) : stripA (Complex.I • X) = stripB X := by
  simp [stripA, stripB, smul_smul, slopeA_I, slopeB_I]

theorem stripB_I (X : Matrix ι ι ℂ) : stripB (Complex.I • X) = -stripA X := by
  simp [stripA, stripB, smul_smul, slopeA_I, slopeB_I, add_comm]

theorem stripA_neg (X : Matrix ι ι ℂ) : stripA (-X) = -stripA X := by
  simp [stripA, add_comm]

variable [Fintype ι]

theorem strip_pair (X Y : Matrix ι ι ℂ) :
    stripA X * stripA Y + stripB X * stripB Y = X * Yᴴ + Xᴴ * Y := by
  simp only [stripA, stripB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  simp only [smul_add, smul_smul, slopeA_mul, slopeB_mul, slopes_mul, mul_comm slopeB slopeA]
  module

theorem strip_trace_pair (X Y : Matrix ι ι ℂ) :
    (stripA X * stripA Y).trace.re + (stripB X * stripB Y).trace.re =
      2 * (Xᴴ * Y).trace.re := by
  have he : (X * Yᴴ).trace.re = (Xᴴ * Y).trace.re := by
    rw [Matrix.trace_mul_comm]
    simpa [Complex.star_def] using congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ*Y))
  rw [← Complex.add_re, ← Matrix.trace_add, strip_pair, Matrix.trace_add, Complex.add_re, he, two_mul]

variable [DecidableEq ι] {Q X : Matrix ι ι ℂ}

theorem PartialFourth.adjoint (h : PartialFourth Q X) : PartialFourth Q Xᴴ := by
  refine ⟨by rw [conjTranspose_conjTranspose, h.right],
    by rw [conjTranspose_conjTranspose, h.left], ?_, h.idem⟩
  rw [← Matrix.conjTranspose_pow, h.fourth, h.support_adjoint]

theorem PartialFourth.rotate (h : PartialFourth Q X) (k : Fin 4) :
    PartialFourth Q ((Complex.I ^ k.val) • X) := by
  have hu : star (Complex.I ^ k.val) * Complex.I ^ k.val = 1 := by
    rw [star_pow, ← mul_pow, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg,
      one_pow]
  refine ⟨?_, ?_, ?_, h.idem⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hu, one_smul, h.left]
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm, hu, one_smul,
      h.right]
  · rw [smul_pow, ← pow_mul, Nat.mul_comm, pow_mul, Complex.I_pow_four, one_pow, one_smul, h.fourth]

theorem PartialFourth.strip_square (h : PartialFourth Q X) :
    stripA X * stripA X = Q ∧ stripB X * stripB X = Q := by
  have he : Xᴴ * Xᴴ = X * X := by
    rw [h.adjoint_eq_cube, ← pow_add, show 3+3=6 by decide, h.pow_six, pow_two]
  constructor <;>
    simp only [stripA, stripB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      h.left, h.right, he] <;>
    simp only [smul_add, smul_smul, slopeA_mul, slopeB_mul, slopes_mul, mul_comm slopeB slopeA] <;>
    module

theorem PartialFourth.strip_commute (h : PartialFourth Q X) :
    stripA X * stripB X = stripB X * stripA X := by
  simp only [stripA, stripB, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    h.left, h.right]
  module

/-- The four values of sU(s⁴) at the fourth roots of exp(2πit). -/
def quarterLift (k : Fin 4) (t : ℝ) (X : Matrix ι ι ℂ) :=
  (Complex.I ^ k.val) • (phase (π*t/2) • X)

theorem quarterLift_step (A : OrderedArcs d) (P : Strategy n d) (j : Fin d)
    {t : ℝ} (ht : t ∈ A.interval j) (k : Fin 4) :
    quarterLift k t (steppedTransportField A P t) =
      (Complex.I ^ k.val) • (FourierTransport P j)ᴴ := by
  rw [quarterLift, steppedTransportField_apply A P j ht, smul_smul (phase (π*t/2)), ← phase_add, add_neg_cancel,
    phase_zero, one_smul]

theorem quarterLift_partialFourth (A : OrderedArcs d) (P : Strategy n d)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (k : Fin 4) :
    ∃ Q, PartialFourth Q (quarterLift k t (steppedTransportField A P t)) ∧ Q.trace = 4*n := by
  obtain ⟨j,hj,_⟩ := A.cover t ht
  rw [quarterLift_step A P j hj k]
  exact ⟨_, (FourierTransport_partialFourth P j).adjoint.rotate k, FourierSupport_trace P j⟩

omit [DecidableEq ι] in
theorem quarter_pair (t : ℝ) (X Y : Matrix ι ι ℂ) :
    (∑ k : Fin 4, (stripA (quarterLift k t X) * stripA (quarterLift k t Y)).trace.re)/4 =
      (Xᴴ * Y).trace.re := by
  let x := phase (π*t/2) • X
  let y := phase (π*t/2) • Y
  have he : xᴴ*y = Xᴴ*Y := by
    unfold x y
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, phase_unit, one_smul]
  rw [← he]
  change (∑ k : Fin 4, (stripA ((Complex.I ^ k.val) • x) *
    stripA ((Complex.I ^ k.val) • y)).trace.re)/4 = _
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  norm_num [Fin.sum_univ_four, Fin.coe_ofNat_eq_mod, Complex.I_sq, h3, stripA_neg, stripA_I]
  linarith [strip_trace_pair x y]

omit [DecidableEq ι] [Fintype ι] in
theorem quarter_mean (t : ℝ) (X : Matrix ι ι ℂ) :
    (∑ k : Fin 4, stripA (quarterLift k t X)) = 0 ∧
    (∑ k : Fin 4, stripB (quarterLift k t X)) = 0 := by
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  have hn (Z : Matrix ι ι ℂ) : stripB (-Z) = -stripB Z := by simp [stripB, add_comm]
  norm_num [Fin.sum_univ_four, quarterLift, Fin.coe_ofNat_eq_mod, Complex.I_sq, h3, stripA_neg, hn]

end Vienna27B
