module

public import Vienna15.HermiteTrace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.QuadraticForm.Signature

@[expose] public section

noncomputable section

open Matrix

namespace Vienna15

variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype J] [DecidableEq J]

section
/-- Residue evaluation on the coordinates of a weighted Hermite form. -/
def residueCoordinates (e : Module.Basis I ℝ A) (res : A →ₐ[ℝ] ℝ) :
    Matrix J (I × J) ℝ :=
  fun j v => if j = v.2 then res (e v.1) else 0

omit [Fintype I] in
theorem weightedHermite_residue_congruence (e : Module.Basis I ℝ A)
    (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) :
    weightedHermite e B = (Module.finrank ℝ A : ℝ) •
      ((residueCoordinates e res)ᵀ * (Matrix.of (fun i j => res (B i j))) * residueCoordinates e res) := by
  ext i j
  rw [weightedHermite_real_residue_entry e B res hn]
  simp [Matrix.smul_apply, residueCoordinates, Matrix.mul_apply, mul_ite, ite_mul]
  ring_nf
  simp

theorem weightedHermite_mulVec_eq_zero_of_residue (e : Module.Basis I ℝ A)
    (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) (v : I × J → ℝ)
    (hv : residueCoordinates e res *ᵥ v = 0) :
    weightedHermite e B *ᵥ v = 0 := by
  rw [weightedHermite_residue_congruence e B res hn, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero]


theorem residueCoordinates_section (e : Module.Basis I ℝ A) (res : A →ₐ[ℝ] ℝ)
    (w : J → ℝ) :
    residueCoordinates e res *ᵥ (fun v => e.repr 1 v.1 * w v.2) = w := by
  classical
  have h := congrArg res (e.sum_repr (1 : A))
  have h' : ∑ i, e.repr 1 i * res (e i) = 1 := by
    simpa only [map_sum, map_one, map_smul, smul_eq_mul] using h
  funext j
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [residueCoordinates, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  calc
    _ = (∑ i, e.repr 1 i * res (e i)) * w j := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = w j := by rw [h', one_mul]


section Pullback

variable {U V : Type*} [AddCommGroup U] [AddCommGroup V]
    [Module ℝ U] [Module ℝ V] [FiniteDimensional ℝ U] [FiniteDimensional ℝ V]

theorem sigPos_comp_le (Q : QuadraticForm ℝ V) (f : U →ₗ[ℝ] V) :
    sigPos (Q.comp f) ≤ sigPos Q := by
  obtain ⟨P, hP, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q.comp f)
  let g := f.comp P.subtype
  have hg : Function.Injective g := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro u hu
    by_contra hn
    have h := hp u hn
    change 0 < Q (g u) at h
    rw [hu, map_zero] at h
    exact (lt_irrefl _ h)
  have hr := LinearMap.finrank_range_of_inj hg
  have hp' : (Q.restrict (LinearMap.range g)).PosDef := by
    rintro ⟨v, ⟨u, rfl⟩⟩ hv
    have hu : u ≠ 0 := by
      intro hu
      apply hv
      apply Subtype.ext
      simp [hu]
    exact hp u hu
  rw [← hP, ← hr]
  exact le_sigPos_of_posDef Q hp'

theorem sigPos_comp_section (Q : QuadraticForm ℝ V) (f : U →ₗ[ℝ] V)
    (s : V →ₗ[ℝ] U) (hs : f.comp s = LinearMap.id) :
    sigPos (Q.comp f) = sigPos Q := by
  apply le_antisymm (sigPos_comp_le Q f)
  have h := sigPos_comp_le (Q.comp f) s
  have he : (Q.comp f).comp s = Q := by
    ext x
    change Q (f (s x)) = Q x
    have hx := DFunLike.congr_fun hs x
    exact congrArg Q hx
  rwa [he] at h

theorem sigNeg_comp_section (Q : QuadraticForm ℝ V) (f : U →ₗ[ℝ] V)
    (s : V →ₗ[ℝ] U) (hs : f.comp s = LinearMap.id) :
    sigNeg (Q.comp f) = sigNeg Q := by
  rw [← sigPos_neg (Q := Q.comp f), ← sigPos_neg (Q := Q)]
  have he : -(Q.comp f) = (-Q).comp f := by ext x; rfl
  rw [he, sigPos_comp_section (-Q) f s hs]

end Pullback


theorem weightedHermite_quadratic_residue
    [DecidableEq I] (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) :
    (weightedHermite e B).toQuadraticForm' =
      (((Module.finrank ℝ A : ℝ) • Matrix.of (fun i j => res (B i j))).toQuadraticForm').comp
        (residueCoordinates e res).mulVecLin := by
  ext v
  simp only [QuadraticMap.comp_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', Matrix.mulVecLin_apply]
  rw [weightedHermite_residue_congruence e B res hn, Matrix.smul_mulVec, dotProduct_smul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    Matrix.smul_mulVec, dotProduct_smul]

/-- On a real local factor, the weighted form and the residue form (scaled by
the local length) have identical positive and negative indices. -/
theorem weightedHermite_real_inertia
    [DecidableEq I] (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) :
    let q := (weightedHermite e B).toQuadraticForm'
    let q₀ := (((Module.finrank ℝ A : ℝ) • Matrix.of (fun i j => res (B i j))).toQuadraticForm')
    sigPos q = sigPos q₀ ∧ sigNeg q = sigNeg q₀ := by
  dsimp
  let s : (J → ℝ) →ₗ[ℝ] (I × J → ℝ) :=
    { toFun := fun w v => e.repr 1 v.1 * w v.2
      map_add' := by intro x y; funext j; exact mul_add _ _ _
      map_smul' := by intro c x; funext j; change _ * (c * _) = c * (_ * _); ring }
  have hs : (residueCoordinates e res).mulVecLin.comp s = LinearMap.id := by
    apply LinearMap.ext
    intro w
    exact residueCoordinates_section e res w
  rw [weightedHermite_quadratic_residue e B res hn]
  exact ⟨sigPos_comp_section _ _ s hs, sigNeg_comp_section _ _ s hs⟩


end

section Scaling

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

theorem sigPos_pos_scale (Q : QuadraticForm ℝ V) {r : ℝ} (hr : 0 < r) :
    sigPos (r • Q) = sigPos Q := by
  apply le_antisymm
  · obtain ⟨W, hW, hw⟩ := exists_finrank_eq_sigPos_and_posDef (r • Q)
    rw [← hW]
    apply le_sigPos_of_posDef Q
    intro w hn
    have hh := hw w hn
    change 0 < r * Q w at hh
    change 0 < Q w
    exact pos_of_mul_pos_right hh hr.le
  · obtain ⟨W, hW, hw⟩ := exists_finrank_eq_sigPos_and_posDef Q
    rw [← hW]
    apply le_sigPos_of_posDef (r • Q)
    intro w hn
    change 0 < r * Q w
    exact mul_pos hr (hw w hn)

theorem sigNeg_pos_scale (Q : QuadraticForm ℝ V) {r : ℝ} (hr : 0 < r) :
    sigNeg (r • Q) = sigNeg Q := by
  have he : -(r • Q) = r • (-Q) := by
    ext x
    change -(r * Q x) = r * (-Q x)
    ring
  rw [← sigPos_neg (Q := r • Q), ← sigPos_neg (Q := Q), he]
  exact sigPos_pos_scale (-Q) hr

end Scaling

theorem weightedHermite_real_inertia_unscaled
    [DecidableEq I] [Nontrivial A] [Module.Finite ℝ A]
    (e : Module.Basis I ℝ A) (B : Matrix J J A) (res : A →ₐ[ℝ] ℝ)
    (hn : ∀ x : A, IsNilpotent (x - algebraMap ℝ A (res x))) :
    let q := (weightedHermite e B).toQuadraticForm'
    let q₀ := (Matrix.of (fun i j => res (B i j))).toQuadraticForm'
    sigPos q = sigPos q₀ ∧ sigNeg q = sigNeg q₀ := by
  have hr : (0 : ℝ) < Module.finrank ℝ A := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := A)
  have h := weightedHermite_real_inertia e B res hn
  change sigPos (weightedHermite e B).toQuadraticForm' =
      sigPos (((Module.finrank ℝ A : ℝ) • Matrix.of (fun i j => res (B i j))).toQuadraticForm') ∧
    sigNeg (weightedHermite e B).toQuadraticForm' =
      sigNeg (((Module.finrank ℝ A : ℝ) • Matrix.of (fun i j => res (B i j))).toQuadraticForm') at h
  have he :
      (((Module.finrank ℝ A : ℝ) • Matrix.of (fun i j => res (B i j))).toQuadraticForm') =
        (Module.finrank ℝ A : ℝ) • (Matrix.of (fun i j => res (B i j))).toQuadraticForm' := by
    ext v
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul,
      _root_.smul_apply]
  rw [he, sigPos_pos_scale _ hr, sigNeg_pos_scale _ hr] at h
  exact h

end Vienna15
