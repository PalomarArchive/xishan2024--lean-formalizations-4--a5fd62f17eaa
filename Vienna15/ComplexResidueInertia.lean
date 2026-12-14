module

public import Vienna15.RealResidueInertia
public import Vienna15.ComplexTraceBlock
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

noncomputable section

open Matrix

namespace Vienna15

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- Treat the real part of a complex symmetric quadratic form as a real form. -/
def complexRealForm (B : Matrix J J ℂ) : QuadraticForm ℝ (J → ℂ) :=
  Complex.reCLM.toLinearMap.compQuadraticMap' B.toQuadraticForm'

theorem complexRealForm_apply (B : Matrix J J ℂ) (v : J → ℂ) :
    complexRealForm B v = realPartResiduePairing B v v := by
  change (B.toQuadraticForm' v).re = _
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, mulVec, Finset.mul_sum, realPartResiduePairing]
  congr 2
  funext i
  congr 1
  funext j
  ring

private def rotateReal : (J → ℂ) →ₗ[ℝ] (J → ℂ) where
  toFun v i := Complex.I * v i
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' r v := by
    funext i
    change Complex.I * ((r : ℂ) * v i) = (r : ℂ) * (Complex.I * v i)
    ring

private def rotateRealBack : (J → ℂ) →ₗ[ℝ] (J → ℂ) where
  toFun v i := -Complex.I * v i
  map_add' v w := by funext i; exact mul_add _ _ _
  map_smul' r v := by
    funext i
    change -Complex.I * ((r : ℂ) * v i) = (r : ℂ) * (-Complex.I * v i)
    ring

theorem complexRealForm_inertia_balanced (B : Matrix J J ℂ) :
    sigPos (complexRealForm B) = sigNeg (complexRealForm B) := by
  have hs : (rotateReal (J := J)).comp rotateRealBack = LinearMap.id := by
    apply LinearMap.ext
    intro v
    funext j
    change Complex.I * (-Complex.I * v j) = v j
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
  have he : (complexRealForm B).comp rotateReal = -complexRealForm B := by
    ext v
    change complexRealForm B (fun i => Complex.I * v i) = -(complexRealForm B v)
    simp only [complexRealForm_apply, realPartResiduePairing_I]
  have hh := sigPos_comp_section (complexRealForm B) rotateReal rotateRealBack hs
  rw [he, sigPos_neg] at hh
  exact hh.symm


section LocalFactor
attribute [-instance] Module.complexToReal
variable {A I : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A] [IsScalarTower ℝ ℂ A] [Module.Finite ℂ A]
    [Fintype I] [DecidableEq I]

def complexCoordinateMatrix (e : Module.Basis I ℝ A) (res : A →ₐ[ℂ] ℂ) :
    Matrix J (I × J) ℂ :=
  fun j u => if j = u.2 then res (e u.1) else 0

def complexifyCoordinates :
    (I × J → ℝ) →ₗ[ℝ] (I × J → ℂ) where
  toFun v i := (v i : ℂ)
  map_add' v w := by funext i; exact Complex.ofReal_add _ _
  map_smul' r v := by funext i; exact Complex.ofReal_mul _ _

def residueMap (e : Module.Basis I ℝ A) (res : A →ₐ[ℂ] ℂ) :
    (I × J → ℝ) →ₗ[ℝ] (J → ℂ) :=
  ((complexCoordinateMatrix e res).mulVecLin.restrictScalars ℝ).comp complexifyCoordinates

private def residueSection (e : Module.Basis I ℝ A) :
    (J → ℂ) →ₗ[ℝ] (I × J → ℝ) where
  toFun w i := e.repr (algebraMap ℂ A (w i.2)) i.1
  map_add' v w := by
    funext i
    change e.repr (algebraMap ℂ A (v i.2 + w i.2)) i.1 = _
    rw [map_add, map_add]
    rfl
  map_smul' r v := by
    funext i
    change e.repr (algebraMap ℂ A (r • v i.2)) i.1 = _
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℝ ℂ A,
      ← Algebra.smul_def, map_smul]
    rfl

omit [Module.Finite ℂ A] [DecidableEq I] in
private theorem residue_split (e : Module.Basis I ℝ A) (res : A →ₐ[ℂ] ℂ) :
    (residueMap (J := J) e res).comp (residueSection e) = LinearMap.id := by
  classical
  apply LinearMap.ext
  intro v
  funext j
  change ((complexCoordinateMatrix e res) *ᵥ
    (fun i => (e.repr (algebraMap ℂ A (v i.2)) i.1 : ℂ))) j = v j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [complexCoordinateMatrix, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  have h := congrArg (res.restrictScalars ℝ) (e.sum_repr (algebraMap ℂ A (v j)))
  simpa only [map_sum, map_smul, Complex.real_smul, AlgHom.restrictScalars_apply,
    AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_comm] using h

private theorem dotProduct_map_re {K : Type*} [Fintype K] (C : Matrix K K ℂ) (v : K → ℝ) :
    v ⬝ᵥ (C.map Complex.re *ᵥ v) =
      ((fun i => (v i : ℂ)) ⬝ᵥ (C *ᵥ fun i => (v i : ℂ))).re := by
  simp only [Matrix.mulVec, dotProduct, Complex.re_sum, Matrix.map_apply, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, sub_zero]

theorem weightedHermite_complex_quadratic_residue
    (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℂ] ℂ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℂ A (res x))) :
    (weightedHermite e B).toQuadraticForm' =
      (2 * (Module.finrank ℂ A : ℝ)) • (complexRealForm (Matrix.of fun i j => res (B i j))).comp
        (residueMap e res) := by
  classical
  let M : Matrix J (I × J) ℂ := complexCoordinateMatrix e res
  let T : Matrix J J ℂ := Matrix.of fun i j => res (B i j)
  have he : weightedHermite e B =
      (2 * (Module.finrank ℂ A : ℝ)) • ((Mᵀ * T * M).map Complex.re) := by
    ext i j
    rw [weightedHermite_complex_residue_entry e B res hn]
    simp [Matrix.smul_apply, M, T, complexCoordinateMatrix, Matrix.mul_apply, mul_ite, ite_mul]
    ring_nf
    simp
  ext v
  simp only [QuadraticMap.comp_apply, _root_.smul_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']
  rw [he, Matrix.smul_mulVec, dotProduct_smul, dotProduct_map_re]
  congr 1
  let u : I × J → ℂ := fun i => (v i : ℂ)
  change (u ⬝ᵥ ((Mᵀ * T * M) *ᵥ u)).re =
    (T.toQuadraticForm' (M *ᵥ u)).re
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem weightedHermite_complex_inertia_balanced [Nontrivial A]
    (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℂ] ℂ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℂ A (res x))) :
    sigPos (weightedHermite e B).toQuadraticForm' =
      sigNeg (weightedHermite e B).toQuadraticForm' := by
  have h : (0 : ℝ) < Module.finrank ℂ A := by exact_mod_cast Module.finrank_pos (R := ℂ) (M := A)
  have hp : (0 : ℝ) < 2 * (Module.finrank ℂ A : ℝ) := mul_pos (by norm_num) h
  rw [weightedHermite_complex_quadratic_residue e B res hn,
    sigPos_pos_scale _ hp, sigNeg_pos_scale _ hp,
    sigPos_comp_section _ _ _ (residue_split e res),
    sigNeg_comp_section _ _ _ (residue_split e res)]
  exact complexRealForm_inertia_balanced _

end LocalFactor
end Vienna15
