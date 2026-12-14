module

public import Vienna15.Separation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Bilinear

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Vienna15

def productVector {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    LocalPair m n → ℂ := fun i => a i.1 * b i.2

theorem pureProductProjector_eq_vecMulVec {m n : ℕ} (a : Fin m → ℂ) (b : Fin n → ℂ) :
    pureProductProjector a b = vecMulVec (productVector a b) (star (productVector a b)) := rfl

/-- Left multiplication as a real linear map on bipartite matrices. -/
def witnessMulLeft {m n : ℕ} (H : PairOperator m n) :
    PairOperator m n →ₗ[ℝ] PairOperator m n where
  toFun := fun X => H * X
  map_add' := fun X Y => Matrix.mul_add H X Y
  map_smul' := by
    intro c X
    change H * (c • X) = c • (H * X)
    exact Matrix.mul_smul H c X

/-- The linear functional associated with a matrix witness. -/
def traceFunctional {m n : ℕ} (H : PairOperator m n) : PairOperator m n →ₗ[ℝ] ℝ :=
  Complex.reLm.comp ((Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := LocalPair m n)).comp
    (witnessMulLeft H))

theorem traceFunctional_apply {m n : ℕ} (H X : PairOperator m n) :
    traceFunctional H X = (Matrix.trace (H * X)).re := rfl

/-- A trace pairing with a pure product projector is the usual product-vector score. -/
theorem traceFunctional_product {m n : ℕ} (H : PairOperator m n)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    traceFunctional H (pureProductProjector a b) =
      (dotProduct (star (productVector a b)) (H *ᵥ productVector a b)).re := by
  rw [traceFunctional_apply, pureProductProjector_eq_vecMulVec, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]

/-- A strict matrix witness on one orbit point rules out absolute separability. -/
theorem not_absolutelySeparable_of_strict_trace_witness {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (U : Matrix.unitaryGroup (LocalPair m n) ℂ)
    (H : PairOperator m n) (c : ℝ)
    (hp : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
      (dotProduct (star (productVector a b)) (H *ᵥ productVector a b)).re ≤ c)
    (h : let u : PairOperator m n := U
      c < (Matrix.trace (H * (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ))).re) :
    ¬ AbsolutelySeparable spectrum := by
  refine not_absolutelySeparable_of_strict_support_witness spectrum U (traceFunctional H) c ?_ h
  intro a b ha hb
  rw [traceFunctional_product]
  exact hp a b ha hb

end Vienna15
