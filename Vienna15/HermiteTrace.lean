module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section

namespace Vienna15

variable {A I J : Type*} [CommRing A] [Algebra ℝ A]

/-- Matrix-weighted Hermite trace form on a finite quotient described by a basis. -/
def weightedHermite (e : Module.Basis I ℝ A) (B : Matrix J J A) :
    Matrix (I × J) (I × J) ℝ :=
  fun i j => Algebra.trace ℝ A (e i.1 * e j.1 * B i.2 j.2)

theorem weightedHermite_isSymm (e : Module.Basis I ℝ A)
    (B : Matrix J J A) (hB : B.IsSymm) :
    (weightedHermite e B).IsSymm := by
  ext i j
  change Algebra.trace ℝ A (e j.1 * e i.1 * B j.2 i.2) =
    Algebra.trace ℝ A (e i.1 * e j.1 * B i.2 j.2)
  rw [show B j.2 i.2 = B i.2 j.2 from congrFun (congrFun hB i.2) j.2]
  rw [mul_comm (e j.1) (e i.1)]

/-- For a real residue factor, trace descends to evaluation with a positive
local-length factor (the positivity follows when the local algebra is nonzero). -/
theorem trace_eq_finrank_mul_real_residue (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) (x : A) :
    Algebra.trace ℝ A x = (Module.finrank ℝ A : ℝ) * res x := by
  have h := (Algebra.isNilpotent_trace_of_isNilpotent (R := ℝ) (S := A) (hn x)).eq_zero
  rw [map_sub, Algebra.trace_algebraMap] at h
  simpa [nsmul_eq_mul] using sub_eq_zero.mp h

theorem weightedHermite_real_residue_entry (e : Module.Basis I ℝ A)
    (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) (i j : I × J) :
    weightedHermite e B i j =
      (Module.finrank ℝ A : ℝ) * (res (e i.1) * res (e j.1) * res (B i.2 j.2)) := by
  change Algebra.trace ℝ A (e i.1 * e j.1 * B i.2 j.2) = _
  rw [trace_eq_finrank_mul_real_residue (A := A) res hn (e i.1 * e j.1 * B i.2 j.2)]
  simp only [map_mul]

end Vienna15
