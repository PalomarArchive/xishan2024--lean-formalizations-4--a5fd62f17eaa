module

public import Vienna27B.Defect
public import Vienna27B.Specification

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Vienna27B

def dilation {n d : ℕ} (M : POVM n d) (w : Fin d → ℂ) :
    Matrix (Fin d × Fin n) (Fin n) ℂ :=
  fun r i => w r.1 * CFC.sqrt (M.effect r.1) r.2 i

theorem dilation_isometry {n d : ℕ} (M : POVM n d) (w : Fin d → ℂ)
    (hw : ∀ a, star (w a) * w a = 1) :
    (dilation M w)ᴴ * dilation M w = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have h (a : Fin d) :
      (CFC.sqrt (M.effect a))ᴴ * CFC.sqrt (M.effect a) = M.effect a := by
    rw [((CFC.sqrt_nonneg (M.effect a)).posSemidef).isHermitian.eq]
    simpa only [pow_two] using CFC.sq_sqrt (M.effect a) (M.positive a).nonneg
  calc
    _ = ∑ a, (M.effect a) i j := by
      apply Finset.sum_congr rfl
      intro a _
      rw [← h a, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro k _
      simp only [dilation, conjTranspose_apply, star_mul']
      calc
        _ = (star (w a) * w a) *
            (star (CFC.sqrt (M.effect a) k i) * CFC.sqrt (M.effect a) k j) := by ring
        _ = _ := by rw [hw, one_mul]
    _ = (1 : Op n) i j := by rw [← Matrix.sum_apply, M.complete]

def rangeProjection {n d : ℕ} (M : POVM n d) (w : Fin d → ℂ) :
    Matrix (Fin d × Fin n) (Fin d × Fin n) ℂ :=
  dilation M w * (dilation M w)ᴴ

theorem rangeProjection_sq {n d : ℕ} (M : POVM n d) (w : Fin d → ℂ)
    (hw : ∀ a, star (w a) * w a = 1) :
    rangeProjection M w * rangeProjection M w = rangeProjection M w := by
  unfold rangeProjection
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dilation M w)ᴴ, dilation_isometry M w hw, Matrix.one_mul]

theorem rangeProjection_trace {n d : ℕ} (M : POVM n d) (w : Fin d → ℂ)
    (hw : ∀ a, star (w a) * w a = 1) :
    (rangeProjection M w).trace = (n : ℂ) := by
  unfold rangeProjection
  rw [trace_mul_comm, dilation_isometry M w hw]
  simp

theorem dilation_overlap {n d : ℕ} (M : POVM n d) (v w : Fin d → ℂ) :
    (dilation M v)ᴴ * dilation M w = ∑ a, (star (v a) * w a) • M.effect a := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  have h : (CFC.sqrt (M.effect a))ᴴ * CFC.sqrt (M.effect a) = M.effect a := by
    rw [((CFC.sqrt_nonneg (M.effect a)).posSemidef).isHermitian.eq]
    simpa only [pow_two] using CFC.sq_sqrt (M.effect a) (M.positive a).nonneg
  rw [← h, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [dilation, conjTranspose_apply, star_mul']
  ring

end Vienna27B
