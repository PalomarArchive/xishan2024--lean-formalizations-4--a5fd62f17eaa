module

public import Vienna27B.RigidModes

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

namespace Vienna27B

variable {n d : ℕ}

def layerProjection (P : Strategy n d) (j : ℕ) : Op n :=
  modePart P j * (twistedMode P 0 j)ᴴ

theorem layerProjection_zero (P : Strategy n d) : layerProjection P 0 = 0 := by
  simp [layerProjection, modePart, twistedMode_zero]

theorem layerProjection_end (P : Strategy n d) (hd : 0 < d) : layerProjection P d = 1 := by
  simp only [layerProjection, modePart, twistedMode_end P hd, Fin.val_zero, pow_zero, one_smul,
    show (2 : Fin 4).val = 2 by rfl, Complex.I_sq, Matrix.conjTranspose_one, mul_one]
  module

private theorem two_modes_projection (U B : Op n) (hu : U * Uᴴ = 1)
    (ha : (U + (Complex.I-1) • B) * (U + (Complex.I-1) • B)ᴴ = 1)
    (hb : (U + ((-1 : ℂ)-1) • B) * (U + ((-1 : ℂ)-1) • B)ᴴ = 1) :
    B * Uᴴ = B * Bᴴ := by
  have h₁ := sub_eq_zero.mpr ha
  have h₂ := sub_eq_zero.mpr hb
  simp only [conjTranspose_add, conjTranspose_smul, star_sub, star_one, star_neg,
    Complex.star_def, Complex.conj_I, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, hu] at h₁ h₂
  have hx := congrArg₂ (· + ·) (congrArg (fun M : Op n => (-Complex.I/2) • M) h₁)
    (congrArg (fun M : Op n => ((Complex.I-1)/4) • M) h₂)
  rw [smul_zero, smul_zero, add_zero] at hx
  apply sub_eq_zero.mp
  rw [← hx]
  match_scalars <;> ring_nf <;> norm_num [Complex.I_sq]

private theorem two_modes_product (U B V C T : Op n)
    (ha : U * V + (Complex.I-1) • T = (U + (Complex.I-1) • B) * (V + (Complex.I-1) • C))
    (hb : U * V + ((-1 : ℂ)-1) • T =
      (U + ((-1 : ℂ)-1) • B) * (V + ((-1 : ℂ)-1) • C)) :
    T = B * V + U * C := by
  have h₁ := sub_eq_zero.mpr ha
  have h₂ := sub_eq_zero.mpr hb
  simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul] at h₁ h₂
  have hx := congrArg₂ (· + ·) (congrArg (fun M : Op n => (-1 : ℂ) • M) h₁)
    (congrArg (fun M : Op n => (-Complex.I/2) • M) h₂)
  rw [smul_zero, smul_zero, add_zero] at hx
  apply sub_eq_zero.mp
  rw [← hx]
  match_scalars <;> ring_nf
  norm_num [Complex.I_sq]

variable [NeZero d] {P : Strategy n d}

theorem ZeroCost.layer_eq (hp : ZeroCost P) (hn : 0 < n) {j : ℕ} (hj : j ≤ d) :
    layerProjection P j = modePart P j * (modePart P j)ᴴ := by
  have ha := (hp.projective.twisted_unitary 1 j).1
  have hb := (hp.projective.twisted_unitary 2 j).1
  rw [hp.interpolate hn 1 j hj, show (1 : Fin 4).val = 1 by rfl, pow_one] at ha
  rw [hp.interpolate hn 2 j hj, show (2 : Fin 4).val = 2 by rfl, Complex.I_sq] at hb
  exact two_modes_projection _ _ (hp.projective.twisted_unitary 0 j).1 ha hb

theorem ZeroCost.layer_projection (hp : ZeroCost P) (hn : 0 < n) {j : ℕ} (hj : j ≤ d) :
    (layerProjection P j)ᴴ = layerProjection P j ∧
      layerProjection P j * layerProjection P j = layerProjection P j := by
  have h : (layerProjection P j)ᴴ = layerProjection P j := by
    rw [hp.layer_eq hn hj, conjTranspose_mul, conjTranspose_conjTranspose]
  refine ⟨h, ?_⟩
  conv_lhs => rhs; rw [← h]
  conv_rhs => rw [hp.layer_eq hn hj]
  unfold layerProjection
  rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (twistedMode P 0 j)ᴴ, (hp.projective.twisted_unitary 0 j).2, one_mul]

theorem ZeroCost.modePart_add (hp : ZeroCost P) (hn : 0 < n) {j k : ℕ} (hjk : j+k ≤ d) :
    modePart P (j+k) = modePart P j * twistedMode P 0 k + twistedMode P 0 j * modePart P k := by
  have aux (t : Fin 4) := hp.projective.twisted_add t j k
  have ha := aux 1
  have hb := aux 2
  rw [hp.interpolate hn _ _ hjk, hp.interpolate hn 1 j (by omega),
    hp.interpolate hn 1 k (by omega), aux 0, show (1 : Fin 4).val = 1 by rfl, pow_one] at ha
  rw [hp.interpolate hn _ _ hjk, hp.interpolate hn 2 j (by omega),
    hp.interpolate hn 2 k (by omega), aux 0, show (2 : Fin 4).val = 2 by rfl, Complex.I_sq] at hb
  exact two_modes_product _ _ _ _ _ ha hb

theorem ZeroCost.layer_add (hp : ZeroCost P) (hn : 0 < n) {j k : ℕ} (hjk : j+k ≤ d) :
    layerProjection P (j+k) = layerProjection P j +
      twistedMode P 0 j * layerProjection P k * (twistedMode P 0 j)ᴴ := by
  unfold layerProjection
  rw [hp.modePart_add hn hjk, hp.projective.twisted_add, conjTranspose_mul, add_mul]
  congr 1
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (twistedMode P 0 k),
      (hp.projective.twisted_unitary 0 k).1, one_mul]
  · simp only [Matrix.mul_assoc]

theorem ZeroCost.layer_sum (hp : ZeroCost P) (hn : 0 < n) (j : ℕ) (hj : j ≤ d) :
    (∑ k ∈ range j, twistedMode P 0 k * layerProjection P 1 * (twistedMode P 0 k)ᴴ) =
      layerProjection P j := by
  induction j with
  | zero => simp [layerProjection_zero]
  | succ j ih => rw [sum_range_succ, ih (by omega), hp.layer_add hn hj]

theorem ZeroCost.layer_resolution (hp : ZeroCost P) (hn : 0 < n) :
    ∑ k ∈ range d, twistedMode P 0 k * layerProjection P 1 * (twistedMode P 0 k)ᴴ = 1 := by
  rw [hp.layer_sum hn d le_rfl, layerProjection_end P (NeZero.pos d)]

end Vienna27B
