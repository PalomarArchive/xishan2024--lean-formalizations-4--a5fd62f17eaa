module

public import Vienna27B.QuarterHardy
public import Vienna27B.StripSeries

@[expose] public section

noncomputable section

open Matrix Finset

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def realDiag (b : ι → ℝ) : Matrix ι ι ℂ := diagonal fun i => (b i : ℂ)

/-- The block diagonal part in a basis of eigenvectors with eigenvalues b. -/
def pinch (b : ι → ℝ) (Y : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => if b i = b j then Y i j else 0

theorem pinch_trace {b : ι → ℝ} {A : Matrix ι ι ℂ} (h : A * realDiag b = realDiag b * A)
    (Y : Matrix ι ι ℂ) : (A * pinch b Y).trace = (A * Y).trace := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change A i j * (if b j = b i then Y j i else 0) = A i j * Y j i
  by_cases he : b j = b i
  · rw [ite_eq_left he]
  have hj := congrArg (fun M : Matrix ι ι ℂ => M i j) h
  simp only [realDiag, mul_diagonal, diagonal_mul] at hj
  have hz : A i j = 0 :=
    (mul_eq_zero.mp (show A i j * ((b j : ℂ)-b i) = 0 by
      rw [mul_sub, hj, mul_comm, sub_self])).resolve_right
        (sub_ne_zero.mpr (fun e => he (Complex.ofReal_injective e)))
  rw [hz, zero_mul, zero_mul]

variable (b : ι → ℝ) {Y : Matrix ι ι ℂ}

abbrev levelSet (b : ι → ℝ) (a : ℝ) := {i : ι // b i = a}

omit [Fintype ι] [DecidableEq ι] in
theorem blockHermitian (hY : Y.IsHermitian) (a : ℝ) :
    (Y.submatrix (fun i : levelSet b a => i.val) (fun i : levelSet b a => i.val)).IsHermitian :=
  hY.submatrix _

def blockBasis (hY : Y.IsHermitian) (a : ℝ) : Matrix (levelSet b a) (levelSet b a) ℂ :=
  (blockHermitian b hY a).eigenvectorUnitary

def pinchBasis (hY : Y.IsHermitian) : Matrix ι ι ℂ :=
  fun i j => if h : b i = b j then blockBasis b hY (b j) ⟨i,h⟩ ⟨j,rfl⟩ else 0

def pinchValue (hY : Y.IsHermitian) (i : ι) :=
  (blockHermitian b hY (b i)).eigenvalues ⟨i,rfl⟩

theorem pinchBasis_entry (hY : Y.IsHermitian) {i j : ι} {a : ℝ} (hi : b i = a)
    (hj : b j = a) :
    pinchBasis b hY i j = blockBasis b hY a ⟨i,hi⟩ ⟨j,hj⟩ := by
  cases hj
  exact dite_eq_left hi

theorem pinchBasis_zero (hY : Y.IsHermitian) {i j : ι} (h : b i ≠ b j) :
    pinchBasis b hY i j = 0 := dite_eq_right h

theorem pinchBasis_unitary (hY : Y.IsHermitian) :
    (pinchBasis b hY)ᴴ * pinchBasis b hY = 1 := by
  ext i j : 1
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hij : b i = b j
  · let U := blockBasis b hY (b j)
    have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self (blockHermitian b hY (b j)).eigenvectorUnitary
    rw [← Fintype.sum_subtype_add_sum_subtype (fun k => b k = b j)]
    have he : (∑ k : levelSet b (b j), (pinchBasis b hY)ᴴ i k.val * pinchBasis b hY k.val j) =
        (Uᴴ*U) ⟨i,hij⟩ ⟨j,rfl⟩ := by
      refine sum_congr rfl fun k _ => ?_
      rw [conjTranspose_apply, pinchBasis_entry b hY k.property hij,
        pinchBasis_entry b hY k.property rfl]
      rfl
    rw [he, hu, one_apply, sum_eq_zero (s := (univ : Finset {k // b k ≠ b j}))]
    · simp [Subtype.mk.injEq]
    · intro k _
      rw [pinchBasis_zero b hY k.property, mul_zero]
  · rw [ite_eq_right (show i ≠ j from fun h => hij (congrArg b h))]
    refine sum_eq_zero fun k _ => ?_
    rw [conjTranspose_apply]
    by_cases h : b k = b j
    · rw [pinchBasis_zero b hY (show b k ≠ b i from fun he => hij (he.symm.trans h)),
        star_zero, zero_mul]
    · rw [pinchBasis_zero b hY h, mul_zero]

theorem pinchBasis_commute (hY : Y.IsHermitian) :
    realDiag b * pinchBasis b hY = pinchBasis b hY * realDiag b := by
  ext i j : 1
  rw [realDiag, diagonal_mul, mul_diagonal]
  by_cases h : b i = b j
  · rw [h, mul_comm]
  · rw [pinchBasis_zero b hY h, zero_mul, mul_zero]

theorem pinchBasis_diag (hY : Y.IsHermitian) :
    pinch b Y * pinchBasis b hY = pinchBasis b hY * realDiag (pinchValue b hY) := by
  ext i j : 1
  rw [realDiag, mul_diagonal, Matrix.mul_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun k => b k = b j),
    sum_eq_zero (s := (univ : Finset {k // b k ≠ b j})), add_zero]
  · by_cases hij : b i = b j
    · let U := blockBasis b hY (b j)
      let H := Y.submatrix (fun i : levelSet b (b j) => i.val) (fun i : levelSet b (b j) => i.val)
      let v := (blockHermitian b hY (b j)).eigenvalues
      have hu : Uᴴ*U = 1 := Unitary.coe_star_mul_self (blockHermitian b hY (b j)).eigenvectorUnitary
      have hh : H = U * realDiag v * Uᴴ := (blockHermitian b hY (b j)).spectral_theorem
      have he : H*U = U*realDiag v := by rw [hh, Matrix.mul_assoc, hu, Matrix.mul_one]
      trans (H*U) ⟨i,hij⟩ ⟨j,rfl⟩
      · refine sum_congr rfl fun k _ => ?_
        rw [pinchBasis_entry b hY k.property rfl]
        unfold pinch
        rw [ite_eq_left (hij.trans k.property.symm)]
        rfl
      · rw [he, realDiag, mul_diagonal, pinchBasis_entry b hY hij rfl]
        rfl
    · rw [pinchBasis_zero b hY hij, zero_mul]
      refine sum_eq_zero fun k _ => ?_
      unfold pinch
      rw [ite_eq_right (show b i ≠ b k.val from fun h => hij (h.trans k.property)), zero_mul]
  · intro k _
    rw [pinchBasis_zero b hY k.property, mul_zero]

end Vienna27B
