module

public import Vienna27B.LogTranslation

@[expose] public section

noncomputable section

open Matrix Complex Finset

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {U V A B : Matrix ι ι ℂ}

theorem matrix_col_norms (hu : Uᴴ * U = 1) (j : ι) : ∑ i, ‖U i j‖^2 = 1 := by
  have h := congrArg (fun T : Matrix ι ι ℂ => T j j) hu
  apply Complex.ofReal_injective
  simpa only [Matrix.mul_apply, conjTranspose_apply, star_def, Complex.conj_mul',
    Matrix.one_apply_eq, ofReal_sum, ofReal_pow, ofReal_one] using h

theorem matrix_row_norms (hu : U * Uᴴ = 1) (i : ι) : ∑ j, ‖U i j‖^2 = 1 := by
  have hh := matrix_col_norms (U := Uᴴ) (by rw [conjTranspose_conjTranspose, hu]) i
  simpa using hh

theorem matrix_entry_bound (hu : Uᴴ * U = 1) (i j : ι) : ‖U i j‖ ≤ 1 := by
  have h := (single_le_sum (f := fun i => ‖U i j‖^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans_eq (matrix_col_norms hu j)
  nlinarith

def entrySum (A : Matrix ι ι ℂ) := ∑ i, ∑ j, ‖A i j‖

omit [DecidableEq ι] in
theorem entrySum_nonneg (A : Matrix ι ι ℂ) : 0 ≤ entrySum A :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem unitary_sandwich_le (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (E : Matrix ι ι ℂ) (i j : ι) : ‖(Uᴴ * E * V) i j‖ ≤ entrySum E := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [norm_mul, conjTranspose_apply, norm_star, Matrix.mul_apply]
  refine (mul_le_of_le_one_left (norm_nonneg _) (matrix_entry_bound hu k i)).trans
    ((norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_))
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (matrix_entry_bound hv l j)

def offBlock (x : ι → ℝ) (H : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if x i = x j then 0 else H i j / ((x j : ℂ) - x i)

theorem offBlock_commutator (x : ι → ℝ) (H : Matrix ι ι ℂ) :
    realDiag x * offBlock x H - offBlock x H * realDiag x = pinch x H - H := by
  ext i j : 1
  simp only [realDiag, Matrix.sub_apply, diagonal_mul, mul_diagonal, offBlock, pinch]
  split
  · simp
  · rename_i h
    have hh : (x j:ℂ) - x i ≠ 0 := sub_ne_zero.mpr (fun e => h (Complex.ofReal_injective e.symm))
    field_simp
    ring

theorem offBlock_identity (x : ι → ℝ) (H : Matrix ι ι ℂ) (s : ℝ) :
    realPencil x H s * (1 + (s:ℂ)⁻¹ • offBlock x H) -
      (1 + (s:ℂ)⁻¹ • offBlock x H) * realPencil x (pinch x H) s =
      ((s:ℂ)⁻¹)^2 • (H * offBlock x H - offBlock x H * pinch x H) := by
  have he := congrArg (fun M => (s:ℂ)⁻¹ • M) (offBlock_commutator x H)
  simp only [smul_sub] at he
  simp only [realPencil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_one, smul_add, smul_smul, smul_sub, sq]
  rw [sub_eq_iff_eq_add] at he
  rw [he]
  abel

theorem basis_gap_eq {a b : ι → ℝ} (ha : Uᴴ * A = realDiag a * Uᴴ)
    (hb : B * V = V * realDiag b) (Q : Matrix ι ι ℂ) (i j : ι) :
    |a i - b j| * ‖(Uᴴ * Q * V) i j‖ = ‖(Uᴴ * (A * Q - Q * B) * V) i j‖ := by
  have he : Uᴴ * (A * Q - Q * B) * V =
      realDiag a * (Uᴴ * Q * V) - (Uᴴ * Q * V) * realDiag b := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, ha]
    simp only [Matrix.mul_assoc, hb]
  rw [he, Matrix.sub_apply, realDiag, realDiag, diagonal_mul, mul_diagonal, mul_comm _ (b j:ℂ),
    ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem unitary_overlap {a b : ι → ℝ} (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1)
    (hv : Vᴴ * V = 1)
    (ha : Uᴴ * A = realDiag a * Uᴴ) (hb : B * V = V * realDiag b)
    (t : ℂ) (K E D : Matrix ι ι ℂ) (he : A - B = t • D)
    (he' : A * (1 + t • K) - (1 + t • K) * B = t^2 • E) (i j : ι) :
    let w := ‖(Uᴴ * V) i j‖^2
    |a i - b j| * w ≤ ‖t‖ * entrySum D ∧
    |a i - b j| * w ≤ ‖t‖^2 * (entrySum E + entrySum D * entrySum K) := by
  have hw : ‖(Uᴴ * V) i j‖ ≤ 1 := matrix_entry_bound (by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hu', Matrix.one_mul, hv]) i j
  have h₁ := basis_gap_eq ha hb 1 i j
  rw [Matrix.mul_one, Matrix.mul_one, Matrix.one_mul, he, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_apply, smul_eq_mul, norm_mul] at h₁
  have hd := h₁.trans_le (mul_le_mul_of_nonneg_left (unitary_sandwich_le hu hv D i j) (norm_nonneg _))
  have h₂ := basis_gap_eq ha hb (1 + t • K) i j
  rw [he', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow] at h₂
  have hf := h₂.trans_le (mul_le_mul_of_nonneg_left (unitary_sandwich_le hu hv E i j) (sq_nonneg _))
  have hk : ‖(Uᴴ * V) i j‖ ≤ ‖(Uᴴ * (1 + t • K) * V) i j‖ + ‖t‖ * entrySum K := by
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (show ∀ p q : ℂ, ‖p‖ ≤ ‖p+q‖ + ‖q‖ from fun p q =>
      by simpa using norm_sub_le (p+q) q) _ (t * (Uᴴ * K * V) i j) |>.trans ?_
    rw [norm_mul]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (unitary_sandwich_le hu hv K i j)
      (norm_nonneg _))
  dsimp only
  constructor
  · exact (mul_le_mul_of_nonneg_left (show ‖(Uᴴ * V) i j‖^2 ≤ ‖(Uᴴ * V) i j‖ by
      nlinarith [norm_nonneg ((Uᴴ * V) i j)]) (abs_nonneg _)).trans hd
  · have h₃ := mul_le_mul_of_nonneg_left hk
      (mul_nonneg (abs_nonneg (a i - b j)) (norm_nonneg ((Uᴴ * V) i j)))
    have h₄ := mul_le_mul_of_nonneg_right hd (mul_nonneg (norm_nonneg t) (entrySum_nonneg K))
    have h₅ := mul_le_mul_of_nonneg_left hw (mul_nonneg (abs_nonneg (a i-b j))
      (norm_nonneg ((Uᴴ * (1 + t • K) * V) i j)))
    linarith

theorem weighted_gap_decay {w a s d e : ℝ} (hs : s ≠ 0)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h₁ : a*w ≤ |s|⁻¹*d) (h₂ : a*w ≤ (|s|⁻¹)^2*e) :
    w * a ^ (3/4:ℝ) ≤ (d+e) ^ (3/4:ℝ) * pencilDecay s := by
  have hw₀ : w ≤ w ^ (3/4:ℝ) := by
    rcases hw.eq_or_lt with h|h
    · simp [← h]
    · simpa using Real.rpow_le_rpow_of_exponent_ge h hw' (show (3/4:ℝ) ≤ 1 by norm_num)
  refine (mul_le_mul_of_nonneg_right hw₀ (by positivity : 0 ≤ a ^ (3/4:ℝ))).trans ?_
  rw [← Real.mul_rpow hw ha, mul_comm w]
  unfold pencilDecay
  split
  · refine (Real.rpow_le_rpow (mul_nonneg ha hw) (h₁.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right he) (by positivity))) (by norm_num :
        (0:ℝ) ≤ 3/4)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow (abs_nonneg _),
      Real.rpow_neg (abs_nonneg _), mul_comm]
  · refine (Real.rpow_le_rpow (mul_nonneg ha hw) (h₂.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) (by positivity))) (by norm_num :
        (0:ℝ) ≤ 3/4)).trans_eq ?_
    rw [Real.mul_rpow (sq_nonneg _) (by positivity),
      ← Real.rpow_natCast_mul (by positivity), Real.inv_rpow (abs_nonneg _),
      Real.rpow_neg (abs_nonneg _), mul_comm]
    norm_num

def overlapBound (x : ι → ℝ) (H : Matrix ι ι ℂ) :=
  let K := offBlock x H
  let D := H - pinch x H
  let E := H * K - K * pinch x H
  (entrySum D + (entrySum E + entrySum D * entrySum K)) ^ (3/4:ℝ)

theorem pencil_overlap {x : ι → ℝ} {s : ℝ} {a b : ι → ℝ} {H : Matrix ι ι ℂ}
    (hs : s ≠ 0) (hu : Uᴴ * U = 1) (hu' : U * Uᴴ = 1) (hv : Vᴴ * V = 1)
    (ha : Uᴴ * realPencil x H s = realDiag a * Uᴴ)
    (hb : realPencil x (pinch x H) s * V = V * realDiag b) (i j : ι) :
    ‖(Uᴴ * V) i j‖^2 * |a i - b j| ^ (3/4:ℝ) ≤ overlapBound x H * pencilDecay s := by
  have he : realPencil x H s - realPencil x (pinch x H) s =
      (s:ℂ)⁻¹ • (H - pinch x H) := by rw [realPencil, realPencil, add_sub_add_left_eq_sub, smul_sub]
  have hh := unitary_overlap hu hu' hv ha hb _ _ _ _ he (offBlock_identity x H s) i j
  have hw := matrix_entry_bound (U := Uᴴ * V) (by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hu', Matrix.one_mul, hv]) i j
  simp only [norm_inv, Complex.norm_real, Real.norm_eq_abs] at hh
  exact weighted_gap_decay hs (sq_nonneg _) (by nlinarith [norm_nonneg ((Uᴴ * V) i j)])
    (abs_nonneg _) (entrySum_nonneg _) (add_nonneg (entrySum_nonneg _)
      (mul_nonneg (entrySum_nonneg _) (entrySum_nonneg _))) hh.1 hh.2

theorem eigenbasis_relations {H : Matrix ι ι ℂ} (h : H.IsHermitian) :
    let W : Matrix ι ι ℂ := h.eigenvectorUnitary
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ Wᴴ * H = realDiag h.eigenvalues * Wᴴ ∧
    H * W = W * realDiag h.eigenvalues := by
  let W : Matrix ι ι ℂ := h.eigenvectorUnitary
  have hw : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have he : H = W * realDiag h.eigenvalues * Wᴴ := h.spectral_theorem
  refine ⟨hw, Unitary.coe_mul_star_self h.eigenvectorUnitary, ?_, ?_⟩
  · change Wᴴ * H = _
    conv_lhs => rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.one_mul]
  · change H * W = _
    conv_lhs => rw [he, Matrix.mul_assoc, hw, Matrix.mul_one]

end Vienna27B
