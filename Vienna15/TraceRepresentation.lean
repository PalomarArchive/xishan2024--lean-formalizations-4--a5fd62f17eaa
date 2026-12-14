module

public import Vienna15.TraceWitness
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Vienna15

theorem linear_apply_single_complex {m n : ℕ}
    (f : PairOperator m n →ₗ[ℝ] ℝ) (i j : LocalPair m n) (z : ℂ) :
    f (Matrix.single i j z) =
      z.re * f (Matrix.single i j 1) + z.im * f (Matrix.single i j Complex.I) := by
  have hz : Matrix.single i j z =
      z.re • (Matrix.single i j (1 : ℂ)) + z.im • Matrix.single i j Complex.I := by
    rw [smul_single, smul_single, ← single_add]
    simp only [Complex.real_smul, mul_one, Complex.re_add_im]
  rw [hz, map_add, map_smul, map_smul]
  rfl

/-- Every real linear functional on complex matrices is a real trace pairing.
The transpose of the basis indices and the sign of the imaginary term are explicit. -/
theorem linear_eq_traceFunctional {m n : ℕ} (f : PairOperator m n →ₗ[ℝ] ℝ) :
    ∃ H : PairOperator m n, f = traceFunctional H := by
  let H : PairOperator m n := fun j i =>
    Complex.mk (f (Matrix.single i j (1 : ℂ))) (-f (Matrix.single i j Complex.I))
  refine ⟨H, ?_⟩
  ext X
  rw [traceFunctional_apply]
  have hf : f X = ∑ i, ∑ j,
      ((X i j).re * f (Matrix.single i j 1) + (X i j).im * f (Matrix.single i j Complex.I)) := by
    calc
      f X = f (∑ i, ∑ j, Matrix.single i j (X i j)) :=
        congrArg f (Matrix.matrix_eq_sum_single X)
      _ = _ := by
        simp only [map_sum]
        exact Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => linear_apply_single_complex f i j (X i j)
  rw [hf, Matrix.trace_mul_comm H X]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  simp only [H, Complex.mul_re]
  ring

/-- Taking the Hermitian part leaves the real trace pairing unchanged on Hermitian inputs. -/
theorem traceFunctional_hermitianPart {m n : ℕ}
    (H X : PairOperator m n) (hX : Xᴴ = X) :
    traceFunctional ((1 / 2 : ℝ) • (H + Hᴴ)) X = traceFunctional H X := by
  have h : (Matrix.trace (Hᴴ * X)).re = (Matrix.trace (H * X)).re := by
    calc
      (Matrix.trace (Hᴴ * X)).re = (Matrix.trace (Xᴴ * Hᴴ)).re := by
        rw [hX, Matrix.trace_mul_comm]
      _ = (Matrix.trace ((H * X)ᴴ)).re := by rw [conjTranspose_mul]
      _ = _ := by rw [Matrix.trace_conjTranspose]; rfl
  simp only [traceFunctional_apply, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_smul,
    Matrix.trace_add, Complex.smul_re, Complex.add_re, smul_eq_mul]
  change (1 / 2 : ℝ) * ((Matrix.trace (H * X)).re + (Matrix.trace (Hᴴ * X)).re) = _
  rw [h]
  ring

theorem linear_eq_hermitian_trace_on_hermitians {m n : ℕ}
    (f : PairOperator m n →ₗ[ℝ] ℝ) :
    ∃ H : PairOperator m n, Hᴴ = H ∧
      ∀ X : PairOperator m n, Xᴴ = X → f X = traceFunctional H X := by
  obtain ⟨K, rfl⟩ := linear_eq_traceFunctional f
  refine ⟨(1 / 2 : ℝ) • (K + Kᴴ), ?_, fun X hX => (traceFunctional_hermitianPart K X hX).symm⟩
  simp only [conjTranspose_smul, star_trivial, conjTranspose_add, conjTranspose_conjTranspose]
  rw [add_comm]

end Vienna15
