module

public import Vienna27B.PolynomialSpectrum

@[expose] public section

noncomputable section

open Complex Matrix Polynomial Finset

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Numerical range in a vertical strip. -/
def StripRange (A : Matrix ι ι ℂ) (ρ : ℝ) : Prop :=
  ∀ v : ι → ℂ, |(star v ⬝ᵥ A *ᵥ v).re| ≤ ρ * ∑ i, ‖v i‖^2

omit [DecidableEq ι] in
theorem norm_form (v : ι → ℂ) : star v ⬝ᵥ v = ((∑ i, ‖v i‖^2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', ofReal_sum, ofReal_pow]

theorem StripRange.roots {A : Matrix ι ι ℂ} {ρ : ℝ} (h : StripRange A ρ) :
    ∀ z ∈ A.charpoly.roots, |z.re| ≤ ρ := by
  intro z hz
  rw [Polynomial.mem_roots A.charpoly_monic.ne_zero, Polynomial.IsRoot, Matrix.eval_charpoly] at hz
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hn : 0 < ∑ i, ‖v i‖^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,
      sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  have hs : scalar ι z = z • (1 : Matrix ι ι ℂ) := by
    rw [smul_one_eq_diagonal]; rfl
  rw [hs, Matrix.sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at he
  have hb := h v
  rw [← he, dotProduct_smul, norm_form, smul_eq_mul, mul_re, ofReal_re, ofReal_im,
    mul_zero, sub_zero, abs_mul, abs_of_pos hn] at hb
  exact le_of_mul_le_mul_right hb hn

omit [DecidableEq ι] in
theorem StripRange.scale {A : Matrix ι ι ℂ} {ρ r : ℝ} (h : StripRange A ρ) (hr : 0 ≤ r) :
    StripRange ((r : ℂ) • A) (r*ρ) := by
  intro v
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, mul_re, ofReal_re, ofReal_im, zero_mul,
    sub_zero, abs_mul, abs_of_nonneg hr, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h v) hr

omit [DecidableEq ι] in
theorem StripRange.add_imaginary {A Y : Matrix ι ι ℂ} {ρ : ℝ}
    (h : StripRange A ρ) (hy : Y.IsHermitian) :
    StripRange (A + I • Y) ρ := by
  intro v
  have hz : (star v ⬝ᵥ Y *ᵥ v).im = 0 := hy.im_star_dotProduct_mulVec_self v
  rw [Matrix.add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    add_re, I_mul_re, hz, neg_zero, add_zero]
  exact h v

theorem realDiag_range {b : ι → ℝ} (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) :
    StripRange (realDiag b) 1 := by
  intro v
  have he : (star v ⬝ᵥ realDiag b *ᵥ v).re = ∑ i, b i * ‖v i‖^2 := by
    rw [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : (realDiag b *ᵥ v) i = (b i : ℂ)*v i := by
      simp [Matrix.mulVec, dotProduct, realDiag, Matrix.diagonal, ite_mul]
    rw [hi, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← ofReal_mul, ofReal_re]
  rw [he, one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v i‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (by rcases hb i with h|h|h <;> simp [h])

omit [Fintype ι] [DecidableEq ι] in
theorem pinch_hermitian (b : ι → ℝ) {Y : Matrix ι ι ℂ} (hy : Y.IsHermitian) :
    (pinch b Y).IsHermitian := by
  ext i j : 1
  have he : star (Y j i) = Y i j := congrArg (fun M => M i j) hy.eq
  by_cases h : b i = b j
  · simp only [conjTranspose_apply, pinch, h, ite_true, he]
  · simp only [conjTranspose_apply, pinch, h, Ne.symm h, ite_false, star_zero]

theorem diagonal_strip_roots {b : ι → ℝ} {Y : Matrix ι ι ℂ} {ρ : ℝ}
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1) (hy : Y.IsHermitian) (hr : 0 ≤ ρ) :
    ∀ z ∈ ((ρ : ℂ) • realDiag b + I • Y).charpoly.roots, |z.re| ≤ ρ := by
  simpa only [mul_one] using (((realDiag_range hb).scale hr).add_imaginary hy).roots

end Vienna27B
