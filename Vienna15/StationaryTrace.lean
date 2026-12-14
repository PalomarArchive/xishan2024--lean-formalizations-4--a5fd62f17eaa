module

public import Vienna15.StationaryBasis
public import Mathlib.RingTheory.Trace.Defs

@[expose] public section

noncomputable section
open MvPolynomial
namespace Vienna15

variable {σ R : Type*} [Fintype σ] [CommRing R]
variable (q : ℕ) (tail : σ → MvPolynomial σ R) (hd : ∀ i, (tail i).totalDegree < q)

open Classical in
def normalCoordinate (hd : ∀ i, (tail i).totalDegree < q) (a : σ → Fin q) :
    MvPolynomial σ R →ₗ[R] R :=
  normalFunctional q tail hd fun u => if u = boxExponent a then 1 else 0

/-- Reduction computes the coordinates in the quotient, independently of
the choice of a representative. -/
theorem stationaryBasis_repr (p : MvPolynomial σ R) (a : σ → Fin q) :
    (stationaryBasis q tail hd).repr (Ideal.Quotient.mk (stationaryIdeal q tail) p) a =
      normalCoordinate q tail hd a p := by
  classical
  let e := stationaryBasis q tail hd
  let φ := Ideal.Quotient.mkₐ R (stationaryIdeal q tail)
  let c := e.repr (φ p)
  let r : MvPolynomial σ R := ∑ b, c b • monomial (boxExponent b) 1
  have hr : φ r = φ p := by
    simp only [r, map_sum, map_smul]
    have h (b : σ → Fin q) : φ (monomial (boxExponent b) 1) = e b :=
      (stationaryBasis_apply q tail hd b).symm
    simp only [h]
    exact e.sum_repr (φ p)
  have hmem : r - p ∈ stationaryIdeal q tail := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change φ (r-p) = 0
    rw [map_sub, hr, sub_self]
  have h : normalCoordinate q tail hd a (r-p) = 0 :=
    normalFunctional_vanishes q tail hd _ hmem
  rw [map_sub, sub_eq_zero] at h
  rw [← h]
  have he (b : σ → Fin q) :
      normalCoordinate q tail hd a (monomial (boxExponent b) 1) =
        if b = a then 1 else 0 := by
    rw [normalCoordinate, normalFunctional_monomial, reduceMonomial_box _ _ _ _ _
      (by intro i; rw [boxExponent_apply]; exact (b i).isLt)]
    simp only [one_mul, (boxExponent_injective q).eq_iff]
  change c a = _
  simp [r, map_smul, he]

def reductionTrace (hd : ∀ i, (tail i).totalDegree < q) (p : MvPolynomial σ R) : R := by
  classical
  exact ∑ a : σ → Fin q, normalCoordinate q tail hd a (p * monomial (boxExponent a) 1)

theorem trace_stationary_eq_reduction (p : MvPolynomial σ R) :
    Algebra.trace R (MvPolynomial σ R ⧸ stationaryIdeal q tail)
      (Ideal.Quotient.mk (stationaryIdeal q tail) p) = reductionTrace q tail hd p := by
  classical
  rw [Algebra.trace_eq_matrix_trace (stationaryBasis q tail hd), Matrix.trace, reductionTrace]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul, stationaryBasis_apply,
    stationaryMonomial, ← map_mul, stationaryBasis_repr]

end Vienna15
