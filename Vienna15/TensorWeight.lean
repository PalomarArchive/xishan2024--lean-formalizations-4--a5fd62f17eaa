module

public import Vienna15.HermiteWeight
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Data.Matrix.Block

@[expose] public section

noncomputable section
open Matrix
open scoped Kronecker
namespace Vienna15

/-- Append the factor indexed by j to the tensor product. -/
def weightIndex (ι : Type) : ℕ → Type _
  | 0 => Fin 2
  | k+1 => weightIndex ι k × (Fin (k+1) ⊕ ι)

instance weightIndexFintype {ι : Type} [Fintype ι] : ∀ k, Fintype (weightIndex ι k)
  | 0 => inferInstanceAs (Fintype (Fin 2))
  | k+1 =>
    letI := weightIndexFintype (ι := ι) k
    inferInstanceAs (Fintype (weightIndex ι k × (Fin (k+1) ⊕ ι)))

instance weightIndexDecidableEq {ι : Type} [DecidableEq ι] :
    ∀ k, DecidableEq (weightIndex ι k)
  | 0 => inferInstanceAs (DecidableEq (Fin 2))
  | k+1 =>
    letI := weightIndexDecidableEq (ι := ι) k
    inferInstanceAs (DecidableEq (weightIndex ι k × (Fin (k+1) ⊕ ι)))

variable {ι : Type} {R : Type*} [CommRing R]

def shiftBlock (H : Matrix ι ι R) (j : ℕ) : Matrix (Fin j ⊕ ι) (Fin j ⊕ ι) R :=
  Matrix.fromBlocks 1 0 0 (-H)

/-- The first factor is diag(W,W²). The remaining factors are I_j ⊕ (−H). -/
def tensorWeight (W : R) (H : Matrix ι ι R) :
    ∀ k, Matrix (weightIndex ι k) (weightIndex ι k) R
  | 0 => (diagonal ![W, W^2] : Matrix (Fin 2) (Fin 2) R)
  | k+1 => tensorWeight W H k ⊗ₖ shiftBlock H (k+1)

theorem shiftBlock_symm (H : Matrix ι ι R) (hH : H.IsSymm) (j : ℕ) :
    (shiftBlock H j).IsSymm := by
  unfold IsSymm shiftBlock
  rw [fromBlocks_transpose, transpose_one, transpose_zero, transpose_zero, hH.neg]

theorem tensorWeight_symm (W : R) (H : Matrix ι ι R) (hH : H.IsSymm) (k : ℕ) :
    (tensorWeight W H k).IsSymm := by
  induction k with
  | zero => exact Matrix.isSymm_diagonal ![W,W^2]
  | succ k ih =>
    change (tensorWeight W H k)ᵀ ⊗ₖ (shiftBlock H (k+1))ᵀ =
      tensorWeight W H k ⊗ₖ shiftBlock H (k+1)
    rw [ih, shiftBlock_symm H hH]

variable {S : Type*} [CommRing S]

theorem map_shiftBlock (φ : R →+* S) (H : Matrix ι ι R) (j : ℕ) :
    (shiftBlock H j).map φ = shiftBlock (H.map φ) j := by
  ext i l
  cases i <;> cases l <;> simp [shiftBlock, Matrix.one_apply, apply_ite φ]

theorem map_tensorWeight (φ : R →+* S) (W : R) (H : Matrix ι ι R) (k : ℕ) :
    (tensorWeight W H k).map φ = tensorWeight (φ W) (H.map φ) k := by
  induction k with
  | zero =>
    change (diagonal ![W,W^2]).map φ = diagonal ![φ W, φ W^2]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    change (tensorWeight W H k ⊗ₖ shiftBlock H (k+1)).map φ =
      tensorWeight (φ W) (H.map φ) k ⊗ₖ shiftBlock (H.map φ) (k+1)
    rw [← ih, ← map_shiftBlock]
    ext i j
    simp [kroneckerMap_apply]

end Vienna15
