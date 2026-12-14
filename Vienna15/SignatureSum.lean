module

public import Vienna15.RealResidueInertia
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.LinearAlgebra.QuadraticForm.Real

@[expose] public section

noncomputable section

open QuadraticMap

namespace Vienna15

variable {K : Type*} [Fintype K] {L : K → Type*} [∀ i, Fintype (L i)]

private theorem sigma_ncard (p : (i : K) → L i → Prop) :
    {x : Sigma L | p x.1 x.2}.ncard = ∑ i, {x | p i x}.ncard := by
  classical
  let eqv : {x : Sigma L // p x.1 x.2} ≃ (Σ i, {x : L i // p i x}) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := by rintro ⟨⟨i, x⟩, hx⟩; rfl
      right_inv := by rintro ⟨i, ⟨x, hx⟩⟩; rfl }
  calc
    _ = Nat.card {x : Sigma L // p x.1 x.2} := rfl
    _ = Nat.card (Σ i, {x : L i // p i x}) := Nat.card_congr eqv
    _ = _ := by
      simp only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro i _
      exact Fintype.card_congr (Equiv.refl {x : L i // p i x})

private theorem equiv_pi_weightedSquares (w : (i : K) → L i → ℝ) :
    Equivalent
      (weightedSumSquares ℝ (fun x : Sigma L => w x.1 x.2))
      (QuadraticMap.pi (fun i => weightedSumSquares ℝ (w i))) := by
  classical
  refine ⟨{ __ := LinearEquiv.piCurry ℝ (fun (i : K) (_ : L i) => ℝ), map_app' := ?_ }⟩
  intro x
  simp only [QuadraticMap.pi_apply,
    weightedSumSquares_apply]
  rw [Fintype.sum_sigma]
  rfl

variable {V : K → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]

/-- Both inertia indices are additive under finite orthogonal sums. -/
theorem signature_pi (Q : ∀ i, QuadraticForm ℝ (V i)) :
    sigPos (QuadraticMap.pi Q) = ∑ i, sigPos (Q i) ∧
    sigNeg (QuadraticMap.pi Q) = ∑ i, sigNeg (Q i) := by
  classical
  choose w hw using fun i => (Q i).equivalent_weightedSumSquares
  have hπ := QuadraticMap.Equivalent.pi hw
  have hσ := equiv_pi_weightedSquares w
  constructor
  · rw [hπ.sigPos_eq, ← hσ.sigPos_eq, QuadraticForm.sigPos_weightedSumSquares, sigma_ncard (fun i j => 0 < w i j)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hw i).sigPos_eq, QuadraticForm.sigPos_weightedSumSquares]
  · rw [hπ.sigNeg_eq, ← hσ.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, sigma_ncard (fun i j => w i j < 0)]
    apply Finset.sum_congr rfl
    intro i _
    rw [(hw i).sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares]


section TraceProduct

variable {A : K → Type*} [∀ i, CommRing (A i)] [∀ i, Algebra ℝ (A i)]

def productBasis (e : ∀ i, Module.Basis (L i) ℝ (A i)) :
    Module.Basis (Sigma L) ℝ (∀ i, A i) :=
  Module.Basis.ofEquivFun
    ((LinearEquiv.piCongrRight (fun i => (e i).equivFun)).trans
      (LinearEquiv.piCurry ℝ (fun (i : K) (_ : L i) => ℝ)).symm)

theorem productBasis_repr (e : ∀ i, Module.Basis (L i) ℝ (A i))
    (x : ∀ i, A i) (i : K) (j : L i) :
    (productBasis e).repr x ⟨i, j⟩ = (e i).repr (x i) j := by
  simp [productBasis]
  rfl

theorem productBasis_apply_same (e : ∀ i, Module.Basis (L i) ℝ (A i)) (i : K) (j : L i) :
    productBasis e ⟨i, j⟩ i = e i j := by
  classical
  apply (e i).repr.injective
  ext k
  rw [← productBasis_repr, Module.Basis.repr_self_apply, Module.Basis.repr_self_apply]
  simp [Sigma.mk.injEq]

theorem productBasis_apply_ne (e : ∀ i, Module.Basis (L i) ℝ (A i))
    {i j : K} (h : i ≠ j) (k : L i) : productBasis e ⟨i, k⟩ j = 0 := by
  classical
  apply (e j).repr.injective
  ext l
  rw [← productBasis_repr, Module.Basis.repr_self_apply]
  simp [Sigma.mk.injEq, h]

theorem algebra_trace_product (e : ∀ i, Module.Basis (L i) ℝ (A i)) (x : ∀ i, A i) :
    Algebra.trace ℝ (∀ i, A i) x = ∑ i, Algebra.trace ℝ (A i) (x i) := by
  classical
  rw [Algebra.trace_eq_matrix_trace (productBasis e), Matrix.trace, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [Algebra.trace_eq_matrix_trace (e i), Matrix.trace]
  apply Finset.sum_congr rfl
  intro j _
  simp [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply, productBasis_repr,
    productBasis_apply_same]


variable {J : Type*} [Fintype J] [DecidableEq J]

def componentWeight (B : Matrix J J (∀ i, A i)) (i : K) : Matrix J J (A i) :=
  Matrix.of fun j k => B j k i

omit [Fintype J] [DecidableEq J] in
theorem weightedHermite_pi_on (e : ∀ i, Module.Basis (L i) ℝ (A i))
    (B : Matrix J J (∀ i, A i)) (i : K) (u v : L i × J) :
    weightedHermite (productBasis e) B (⟨i, u.1⟩, u.2) (⟨i, v.1⟩, v.2) =
      weightedHermite (e i) (componentWeight B i) u v := by
  classical
  rw [weightedHermite, algebra_trace_product e]
  rw [Finset.sum_eq_single i]
  · simp [weightedHermite, componentWeight, productBasis_apply_same]
  · intro j _ hj
    simp [productBasis_apply_ne e (Ne.symm hj)]
  · simp

omit [Fintype J] [DecidableEq J] in
theorem weightedHermite_pi_off (e : ∀ i, Module.Basis (L i) ℝ (A i))
    (B : Matrix J J (∀ i, A i)) {i j : K} (h : i ≠ j)
    (u : L i × J) (v : L j × J) :
    weightedHermite (productBasis e) B (⟨i, u.1⟩, u.2) (⟨j, v.1⟩, v.2) = 0 := by
  classical
  rw [weightedHermite, algebra_trace_product e]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : i = l
  · subst l
    simp [productBasis_apply_ne e (Ne.symm h)]
  · simp [productBasis_apply_ne e hl]


private def splitIndex : (Σ i, L i × J) ≃ (Sigma L × J) where
  toFun i := (⟨i.1, i.2.1⟩, i.2.2)
  invFun i := ⟨i.1.1, i.1.2, i.2⟩
  left_inv := by rintro ⟨i, x, y⟩; rfl
  right_inv := by rintro ⟨⟨i, x⟩, y⟩; rfl

private def splitVectors : ((Sigma L × J) → ℝ) ≃ₗ[ℝ] ((i : K) → (L i × J) → ℝ) where
  toFun v i p := v (⟨i, p.1⟩, p.2)
  invFun w v := w v.1.1 (v.1.2, v.2)
  left_inv := by intro v; funext u; rfl
  right_inv := by intro v; funext i u; rfl
  map_add' := by intro u v; rfl
  map_smul' := by intro a v; rfl

open scoped Classical
theorem weightedHermite_pi_equiv (e : ∀ i, Module.Basis (L i) ℝ (A i))
    (B : Matrix J J (∀ i, A i)) :
    Equivalent (weightedHermite (productBasis e) B).toQuadraticForm'
      (QuadraticMap.pi fun i => (weightedHermite (e i) (componentWeight B i)).toQuadraticForm') := by
  classical
  refine ⟨{ __ := splitVectors, map_app' := ?_ }⟩
  intro v
  let H := weightedHermite (productBasis e) B
  let D := fun i => weightedHermite (e i) (componentWeight B i)
  change (QuadraticMap.pi fun i => (D i).toQuadraticForm') (splitVectors v) =
    H.toQuadraticForm' v
  simp only [QuadraticMap.pi_apply, Matrix.toQuadraticForm',
    LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct]
  have hre (f : Sigma L × J → ℝ) :
      (∑ j, f j) = ∑ i, ∑ j : L i × J, f (⟨i, j.1⟩, j.2) := by
    calc
      _ = ∑ j : Sigma (fun i => L i × J), f (splitIndex j) :=
        (Fintype.sum_equiv (splitIndex (L := L) (J := J)) _ f (fun _ => rfl)).symm
      _ = _ := Fintype.sum_sigma _
  rw [hre (fun j => v j * ∑ k, H j k * v k)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro u _
  change v (⟨i, u.1⟩, u.2) * (∑ w : L i × J, D i u w * v (⟨i, w.1⟩, w.2)) = _
  rw [hre (fun j => H (⟨i, u.1⟩, u.2) j * v j)]
  congr 1
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro w _
    rw [show H (⟨i, u.1⟩, u.2) (⟨i, w.1⟩, w.2) = D i u w from
      weightedHermite_pi_on e B i u w]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro w _
    simp only [H, weightedHermite_pi_off e B (Ne.symm hj) u w, zero_mul]
  · simp

theorem weightedHermite_pi_signature (e : ∀ i, Module.Basis (L i) ℝ (A i))
    (B : Matrix J J (∀ i, A i)) :
    sigPos (weightedHermite (productBasis e) B).toQuadraticForm' =
        ∑ i, sigPos (weightedHermite (e i) (componentWeight B i)).toQuadraticForm' ∧
    sigNeg (weightedHermite (productBasis e) B).toQuadraticForm' =
        ∑ i, sigNeg (weightedHermite (e i) (componentWeight B i)).toQuadraticForm' := by
  let h := weightedHermite_pi_equiv e B
  rw [h.sigPos_eq, h.sigNeg_eq]
  exact signature_pi (fun i => (weightedHermite (e i) (componentWeight B i)).toQuadraticForm')

end TraceProduct
end Vienna15
