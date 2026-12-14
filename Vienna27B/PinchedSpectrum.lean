module

public import Vienna27B.BlockPinching

@[expose] public section

noncomputable section

open Matrix Finset

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The sum of the strip function on the spectrum, counting algebraic multiplicity. -/
def spectralU (X : Matrix ι ι ℂ) : ℝ :=
  (X.charpoly.roots.map (fun z => stripU z.re z.im)).sum

theorem spectralU_conj {W : Matrix ι ι ℂ} (hw : W*Wᴴ = 1) (X : Matrix ι ι ℂ) :
    spectralU (Wᴴ * X * W) = spectralU X := by
  rw [spectralU, charpoly_mul_comm, ← Matrix.mul_assoc, hw, Matrix.one_mul, spectralU]

theorem spectralU_diag (b c : ι → ℝ) :
    spectralU (realDiag b + Complex.I • realDiag c) =
      ∑ i, stripU (b i) (c i) := by
  rw [spectralU, realDiag, realDiag, ← diagonal_smul, diagonal_add, charpoly_diagonal,
    Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

theorem stripU_sign_bound {a b : ℝ} (hb : b = -1 ∨ b = 0 ∨ b = 1) (ha : a^2 ≤ b^2)
    (y : ℝ) : (1-b^2)*stripConstant + a*y ≤ stripU b y := by
  have he (he : b^2 = 1) : a*y ≤ |y| := by
    have hx : |a| ≤ 1 := by nlinarith [sq_abs a]
    exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hx)
  rcases hb with rfl|rfl|rfl
  · simpa [stripU_left] using he (by norm_num)
  · have ha' : a = 0 := by nlinarith
    simpa [ha'] using stripU_center y
  · simpa [stripU_right] using he (by norm_num)

omit [DecidableEq ι] in
theorem hermitian_diagonal_bound {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (i : ι) :
    (A i i).re^2 ≤ ((A*A) i i).re := by
  rw [← show Aᴴ * A = A*A by rw [ha.eq], Matrix.mul_apply, Complex.re_sum]
  have h (j : ι) : ((Aᴴ i j) * A j i).re = ‖A j i‖^2 := by
    rw [conjTranspose_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  simp_rw [h]
  exact (sq_le_sq.mpr (by rw [abs_norm]; exact Complex.abs_re_le_norm _)).trans
    (single_le_sum (f := fun j => ‖A j i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i))

theorem realDiag_sq (b : ι → ℝ) (i : ι) : ((realDiag b * realDiag b) i i).re = (b i)^2 := by
  rw [realDiag, diagonal_mul_diagonal, diagonal_apply_eq, ← Complex.ofReal_mul,
    Complex.ofReal_re, sq]

theorem realDiag_trace (b : ι → ℝ) : (realDiag b * realDiag b).trace.re = ∑ i, (b i)^2 := by
  simp only [trace, diag_apply, Complex.re_sum, realDiag_sq]

theorem spectralU_diagonal_bound {A : Matrix ι ι ℂ} {b : ι → ℝ}
    (ha : A.IsHermitian) (hs : A*A = realDiag b * realDiag b)
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (c : ι → ℝ) :
    ((Fintype.card ι : ℝ) - (realDiag b * realDiag b).trace.re) * stripConstant +
      (A * realDiag c).trace.re ≤ spectralU (realDiag b + Complex.I • realDiag c) := by
  have hs' : ((Fintype.card ι : ℝ) - (realDiag b * realDiag b).trace.re) =
      ∑ i, (1-(b i)^2) := by simp [sum_sub_distrib, realDiag_trace]
  rw [hs', sum_mul, spectralU_diag, Matrix.trace, Complex.re_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have he := hermitian_diagonal_bound ha i
  rw [hs, realDiag_sq] at he
  simp only [diag_apply, realDiag, mul_diagonal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  exact stripU_sign_bound (hb i) he _

theorem spectralU_pinched_bound {A Y : Matrix ι ι ℂ} {b : ι → ℝ} (ha : A.IsHermitian)
    (hs : A*A = realDiag b * realDiag b) (hab : A*realDiag b = realDiag b*A)
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (hy : Y.IsHermitian) :
    ((Fintype.card ι : ℝ) - (realDiag b * realDiag b).trace.re) * stripConstant +
      (A*Y).trace.re ≤ spectralU (realDiag b + Complex.I • pinch b Y) := by
  let W := pinchBasis b hy
  let c := pinchValue b hy
  have hw : Wᴴ * W = 1 := pinchBasis_unitary b hy
  have hw' : W * Wᴴ = 1 := (mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hw
  have hwb : realDiag b * W = W * realDiag b := pinchBasis_commute b hy
  have hwc : pinch b Y * W = W * realDiag c := pinchBasis_diag b hy
  have hU : Wᴴ * (realDiag b + Complex.I • pinch b Y) * W =
      realDiag b + Complex.I • realDiag c := by
    rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, hwc, hwb, ← Matrix.mul_smul,
      ← Matrix.mul_add, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  have hs' : Wᴴ*A*W * (Wᴴ*A*W) = realDiag b * realDiag b := by
    calc
      _ = Wᴴ * (A * (W*Wᴴ) * A) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hw', Matrix.mul_one, hs, Matrix.mul_assoc, Matrix.mul_assoc, hwb,
          ← Matrix.mul_assoc (realDiag b), hwb, Matrix.mul_assoc W, ← Matrix.mul_assoc Wᴴ, hw,
          Matrix.one_mul]
  have ha' : (Wᴴ*A*W).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      ha.eq, Matrix.mul_assoc]
  have ht : (Wᴴ*A*W * realDiag c).trace = (A*Y).trace := by
    rw [Matrix.mul_assoc, ← hwc, ← Matrix.mul_assoc, trace_mul_cycle,
      ← Matrix.mul_assoc, hw', Matrix.one_mul, pinch_trace hab]
  rw [← spectralU_conj hw', hU, ← ht]
  exact spectralU_diagonal_bound ha' hs' hb c

def inBasis (W X : Matrix ι ι ℂ) := Wᴴ * X * W

theorem inBasis_mul {W : Matrix ι ι ℂ} (hw : W*Wᴴ = 1) (X Y : Matrix ι ι ℂ) :
    inBasis W (X*Y) = inBasis W X * inBasis W Y := by
  unfold inBasis
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ W Wᴴ, hw, Matrix.mul_one]

theorem inBasis_trace {W : Matrix ι ι ℂ} (hw : W*Wᴴ = 1) (X : Matrix ι ι ℂ) :
    (inBasis W X).trace = X.trace := by
  rw [inBasis, trace_mul_cycle, hw, Matrix.one_mul]

omit [DecidableEq ι] in
theorem inBasis_hermitian {X : Matrix ι ι ℂ} (h : X.IsHermitian) (W : Matrix ι ι ℂ) :
    (inBasis W X).IsHermitian := by
  rw [inBasis, IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, h.eq,
    Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem inBasis_complex (W X Y : Matrix ι ι ℂ) :
    inBasis W (X + Complex.I • Y) = inBasis W X + Complex.I • inBasis W Y := by
  simp only [inBasis, Matrix.mul_add, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul]

theorem basis_signs {b : ι → ℝ}
    (h : realDiag b * realDiag b * (realDiag b * realDiag b) = realDiag b * realDiag b)
    (i : ι) : b i = -1 ∨ b i = 0 ∨ b i = 1 := by
  simp only [realDiag, diagonal_mul_diagonal] at h
  have hi := congrFun (diagonal_injective h) i
  have he : b i * b i * (b i * b i) = b i * b i := by exact_mod_cast hi
  have hp : b i * b i * (b i + 1) * (b i - 1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp hp with h₁|h₁
  · rcases mul_eq_zero.mp h₁ with h₂|h₂
    · exact Or.inr (Or.inl (mul_self_eq_zero.mp h₂))
    · exact Or.inl (by linarith)
  · exact Or.inr (Or.inr (by linarith))

/-- Block diagonal part of Y in the eigenspaces of B. -/
def spectralCompression {B : Matrix ι ι ℂ} (hb : B.IsHermitian) (Y : Matrix ι ι ℂ) :=
  let W : Matrix ι ι ℂ := hb.eigenvectorUnitary
  W * pinch hb.eigenvalues (inBasis W Y) * Wᴴ

theorem spectralCompression_bound {A B Y : Matrix ι ι ℂ}
    (ha : A.IsHermitian) (hb : B.IsHermitian) (hy : Y.IsHermitian)
    (hab : A*B = B*A) (hs : A*A = B*B) (hq : B*B*(B*B) = B*B) :
    ((Fintype.card ι : ℝ) - (B*B).trace.re) * stripConstant + (A*Y).trace.re ≤
      spectralU (B + Complex.I • spectralCompression hb Y) := by
  let W : Matrix ι ι ℂ := hb.eigenvectorUnitary
  have hw : W * Wᴴ = 1 := Unitary.coe_mul_star_self hb.eigenvectorUnitary
  have hw' : Wᴴ * W = 1 := Unitary.coe_star_mul_self hb.eigenvectorUnitary
  have he : inBasis W B = realDiag hb.eigenvalues := by
    have hd : B = W * realDiag hb.eigenvalues * Wᴴ := hb.spectral_theorem
    unfold inBasis
    conv_lhs => rw [hd]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw', Matrix.one_mul, Matrix.mul_assoc, hw',
      Matrix.mul_one]
  have hc : inBasis W (spectralCompression hb Y) = pinch hb.eigenvalues (inBasis W Y) := by
    change Wᴴ*(W * _ * Wᴴ)*W = _
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw', Matrix.one_mul, Matrix.mul_assoc, hw',
      Matrix.mul_one]
  have hq' := congrArg (inBasis W) hq
  simp only [inBasis_mul hw, he] at hq'
  have hs' := congrArg (inBasis W) hs
  have hab' := congrArg (inBasis W) hab
  simp only [inBasis_mul hw, he] at hs' hab'
  have ht := spectralU_pinched_bound (inBasis_hermitian ha W) hs' hab' (basis_signs hq')
    (inBasis_hermitian hy W)
  rw [← he, ← inBasis_mul hw, ← inBasis_mul hw, inBasis_trace hw, inBasis_trace hw, ← hc,
    ← inBasis_complex, inBasis, spectralU_conj hw] at ht
  exact ht

end Vienna27B
