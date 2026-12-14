module

public import Vienna27B.Model
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace Vienna27B

theorem POVM.complement_positive {n d : ℕ} (M : POVM n d) (a : Fin d) :
    (1 - M.effect a).PosSemidef := by
  have h := Matrix.posSemidef_sum (Finset.univ.erase a) fun i _ => M.positive i
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ a), M.complete] at h
  exact h

theorem POVM.defect_positive {n d : ℕ} (M : POVM n d) (a : Fin d) :
    (M.effect a - M.effect a * M.effect a).PosSemidef := by
  let X := M.effect a
  let S := CFC.sqrt X
  have hn : 0 ≤ X := (M.positive a).nonneg
  have hS : S.PosSemidef := (CFC.sqrt_nonneg X).posSemidef
  have hSS : S * S = X := by
    simpa only [pow_two] using CFC.sq_sqrt X
  have h := (M.complement_positive a).conjTranspose_mul_mul_same S
  change (Sᴴ * (1 - X) * S).PosSemidef at h
  rw [hS.isHermitian.eq, mul_sub, mul_one, sub_mul, hSS] at h
  have he : S * X * S = X * X := by
    calc
      S * X * S = S * (S * S) * S := by rw [hSS]
      _ = (S * S) * (S * S) := by simp only [mul_assoc]
      _ = X * X := by rw [hSS]
  exact he ▸ h

theorem nonprojectivity_nonneg {n d : ℕ} (P : Strategy n d) :
    0 ≤ nonprojectivity P := by
  unfold nonprojectivity
  exact Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun a _ =>
    ((P t).defect_positive a).trace_nonneg.1

theorem projective_of_nonprojectivity_eq_zero {n d : ℕ} (P : Strategy n d)
    (h : nonprojectivity P = 0) :
    ∀ t a, (P t).effect a * (P t).effect a = (P t).effect a := by
  intro t a
  let Y : Fin 4 → Fin d → Op n := fun j b =>
    (P j).effect b - (P j).effect b * (P j).effect b
  have hp (j b) : (Y j b).PosSemidef := (P j).defect_positive b
  have hr (j b) : 0 ≤ (Y j b).trace.re := (hp j b).trace_nonneg.1
  have ht := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => Finset.sum_nonneg (fun b _ => hr j b))).mp h
    t (Finset.mem_univ t)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun b (_ : b ∈ Finset.univ) => hr t b)).mp ht a (Finset.mem_univ a)
  have hz : (Y t a).trace = 0 := by
    apply Complex.ext
    · simpa using ha
    · exact (hp t a).trace_nonneg.2.symm
  exact (sub_eq_zero.mp ((hp t a).trace_eq_zero_iff.mp hz)).symm

theorem POVM.mul_eq_zero_of_ne {n d : ℕ} (M : POVM n d)
    (hp : ∀ a, M.effect a * M.effect a = M.effect a)
    {a b : Fin d} (hne : a ≠ b) : M.effect a * M.effect b = 0 := by
  classical
  let A := M.effect b
  let R : Fin d → Op n := fun i => M.effect i * A
  have he (i) : (R i)ᴴ * R i = A * M.effect i * A := by
    dsimp [R, A]
    rw [conjTranspose_mul, (M.positive i).isHermitian.eq, (M.positive b).isHermitian.eq]
    calc
      _ = M.effect b * (M.effect i * M.effect i) * M.effect b := by simp only [mul_assoc]
      _ = _ := by rw [hp]
  have hb : A * A = A := hp b
  have hsum : ∑ i ∈ Finset.univ.erase b, (R i)ᴴ * R i = 0 := by
    simp_rw [he]
    rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_erase_eq_sub (Finset.mem_univ b),
      M.complete]
    change A * (1 - A) * A = 0
    rw [mul_sub, mul_one, hb, sub_self, zero_mul]
  have ht : ∑ i ∈ Finset.univ.erase b, ((R i)ᴴ * R i).trace.re = 0 := by
    simpa only [trace_sum, Complex.re_sum, trace_zero, Complex.zero_re] using
      congrArg (fun X : Op n => X.trace.re) hsum
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i ∈ Finset.univ.erase b) =>
    (posSemidef_conjTranspose_mul_self (R i)).trace_nonneg.1)).mp ht a (by simp [hne])
  have hz : ((R a)ᴴ * R a).trace = 0 := by
    apply Complex.ext
    · simpa using ha
    · exact (posSemidef_conjTranspose_mul_self (R a)).trace_nonneg.2.symm
  exact trace_conjTranspose_mul_self_eq_zero_iff.mp hz

end Vienna27B
