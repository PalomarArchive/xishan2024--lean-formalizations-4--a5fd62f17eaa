module

public import Vienna15.PositiveWitness
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder
open Matrix

namespace Vienna15

/-- Equal norm profiles give a linear isometry on the range of one map.
Extend this isometry rather than assuming either of the maps is invertible. -/
theorem isometry_comp_of_equal_norm {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (f g : E →ₗ[ℂ] E) (hn : ∀ x : E, ‖f x‖ = ‖g x‖) :
    ∃ v : E →ₗᵢ[ℂ] E, v.toLinearMap.comp g = f := by
  have hk : LinearMap.ker g.rangeRestrict ≤ LinearMap.ker f := by
    rw [LinearMap.ker_rangeRestrict]
    intro x hx
    rw [LinearMap.mem_ker] at hx ⊢
    exact norm_eq_zero.mp (by simpa [hx] using hn x)
  let L := g.rangeRestrict.liftOfSurjective g.surjective_rangeRestrict ⟨f,hk⟩
  have hL (x : E) : L (g.rangeRestrict x) = f x :=
    LinearMap.equivOfSurjective_apply g.surjective_rangeRestrict hk
  let I : LinearMap.range g →ₗᵢ[ℂ] E :=
    { toLinearMap := L
      norm_map' := by
        intro y
        obtain ⟨x,rfl⟩ := g.surjective_rangeRestrict y
        rw [hL]
        exact hn x }
  refine ⟨I.extend, ?_⟩
  ext x
  change I.extend (g x) = f x
  calc
    I.extend (g x) = I (g.rangeRestrict x) := I.extend_apply (g.rangeRestrict x)
    _ = f x := hL x

/-- Matrices with equal Gram matrices differ by a unitary on the left,
including rank-deficient matrices. -/
theorem unitary_mul_of_equal_gram {m n : ℕ} (A B : PairOperator m n)
    (h : Aᴴ * A = Bᴴ * B) :
    ∃ U : Matrix.unitaryGroup (LocalPair m n) ℂ, (U : PairOperator m n) * B = A := by
  let E := EuclideanSpace ℂ (LocalPair m n)
  let f : E →ₗ[ℂ] E := A.toEuclideanLin
  let g : E →ₗ[ℂ] E := B.toEuclideanLin
  have hcomp : f.adjoint.comp f = g.adjoint.comp g := by
    simpa only [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, f, g]
      using congrArg (fun X : PairOperator m n => X.toEuclideanLin) h
  have hn (x : E) : ‖f x‖ = ‖g x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hx := congrArg (fun T : E →ₗ[ℂ] E => @inner ℂ E _ x (T x)) hcomp
    simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K] at hx
    exact_mod_cast hx
  obtain ⟨v,hv⟩ := isometry_comp_of_equal_norm f g hn
  let M : PairOperator m n := Matrix.toEuclideanLin.symm v.toLinearMap
  have hM : M.toEuclideanLin = v.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hu : M ∈ Matrix.unitaryGroup (LocalPair m n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    apply (Matrix.toEuclideanLin (𝕜 := ℂ)).injective
    simpa only [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.toLpLin_one, hM] using v.adjoint_comp_self'
  refine ⟨⟨M,hu⟩, ?_⟩
  apply (Matrix.toEuclideanLin (𝕜 := ℂ)).injective
  simpa only [Matrix.toLpLin_mul_same, hM, f, g] using hv

theorem right_polar {m n : ℕ} (Z : PairOperator m n) :
    ∃ (U : Matrix.unitaryGroup (LocalPair m n) ℂ) (Y : PairOperator m n),
      Yᴴ = Y ∧ Z = (U : PairOperator m n) * Y := by
  obtain ⟨Y,hy,hY⟩ := psd_exists_hermitian_square (Zᴴ * Z) (posSemidef_conjTranspose_mul_self _)
  obtain ⟨U,hU⟩ := unitary_mul_of_equal_gram Z Y (by rw [hy, hY])
  exact ⟨U,Y,hy,hU.symm⟩

end Vienna15
