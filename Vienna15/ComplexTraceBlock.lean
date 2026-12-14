module

public import Vienna15.HermiteTrace
public import Mathlib.RingTheory.Complex

@[expose] public section

noncomputable section

namespace Vienna15

section LocalComplexTrace
attribute [-instance] Module.complexToReal

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A] [Module.Finite ℂ A]

/-- Multiplication on a complex local factor has real trace equal to
twice its complex local length times the real part at the residue point. -/
theorem trace_eq_twice_finrank_mul_complex_residue (res : A →ₐ[ℂ] ℂ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℂ A (res x))) (x : A) :
    Algebra.trace ℝ A x = 2 * (Module.finrank ℂ A : ℝ) * (res x).re := by
  have h := (Algebra.isNilpotent_trace_of_isNilpotent (R := ℂ) (S := A) (hn x)).eq_zero
  rw [map_sub, Algebra.trace_algebraMap] at h
  have htr : Algebra.trace ℂ A x = (Module.finrank ℂ A : ℂ) * res x := by
    simpa only [nsmul_eq_mul] using sub_eq_zero.mp h
  rw [← Algebra.trace_trace_of_basis Complex.basisOneI (Module.Free.chooseBasis ℂ A),
    htr, Algebra.trace_complex_apply, Complex.mul_re]
  simp [mul_assoc]

/-- Entries of the real Hermite matrix on a complex local factor reduce
to the real part of the residue pairing. -/
theorem weightedHermite_complex_residue_entry {I J : Type*}
    (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℂ] ℂ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℂ A (res x))) (i j : I × J) :
    weightedHermite e B i j =
      2 * (Module.finrank ℂ A : ℝ) *
        (res (e i.1) * res (e j.1) * res (B i.2 j.2)).re := by
  rw [weightedHermite, trace_eq_twice_finrank_mul_complex_residue res hn]
  simp only [map_mul]

end LocalComplexTrace

/-- Real part of the complex residue pairing for a matrix weight. -/
def realPartResiduePairing {J : Type*} [Fintype J] (B : Matrix J J ℂ)
    (u v : J → ℂ) : ℝ := (∑ i, ∑ j, u i * B i j * v j).re

/-- Multiplication by the imaginary unit reverses the real residue pairing.
This is the anti-isometry that balances positive and negative inertia. -/
theorem realPartResiduePairing_I {J : Type*} [Fintype J] (B : Matrix J J ℂ)
    (u v : J → ℂ) :
    realPartResiduePairing B (fun i => Complex.I * u i) (fun i => Complex.I * v i) =
      - realPartResiduePairing B u v := by
  unfold realPartResiduePairing
  have h (i j : J) :
      Complex.I * u i * B i j * (Complex.I * v j) = -(u i * B i j * v j) := by
    calc
      _ = (Complex.I * Complex.I) * (u i * B i j * v j) := by ac_rfl
      _ = _ := by rw [Complex.I_mul_I, neg_one_mul]
  simp only [h, Finset.sum_neg_distrib, Complex.neg_re]

end Vienna15
