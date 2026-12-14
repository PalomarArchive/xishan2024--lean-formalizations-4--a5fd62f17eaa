module

public import Vienna15.ArtinianResidues
public import Vienna15.StationaryPoints
public import Vienna15.SignatureSum
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

noncomputable section

open QuadraticMap
open scoped Classical

namespace Vienna15

def matrixSignature {I : Type*} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ) : ℤ :=
  (sigPos M.toQuadraticForm' : ℤ) - sigNeg M.toQuadraticForm'

theorem matrixSignature_eq_zero {I : Type*} [Fintype I] [DecidableEq I] {M : Matrix I I ℝ}
    (h : sigPos M.toQuadraticForm' = sigNeg M.toQuadraticForm') : matrixSignature M = 0 := by
  simp [matrixSignature, h]

theorem weightedHermite_transport {A C I J : Type*} [CommRing A] [CommRing C]
    [Algebra ℝ A] [Algebra ℝ C] (E : A ≃ₐ[ℝ] C)
    (e : Module.Basis I ℝ C) (B : Matrix J J A) :
    weightedHermite (e.map E.symm.toLinearEquiv) B =
      weightedHermite e (Matrix.of fun j k => E (B j k)) := by
  ext i j
  rw [weightedHermite, weightedHermite]
  rw [← Algebra.trace_eq_of_algEquiv E]
  simp

section LocalSum

variable {A J : Type*} [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]
    [Fintype J] [DecidableEq J]
local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
local instance : Fintype (MaximalSpectrum A) := Fintype.ofFinite _

abbrev Residue (m : MaximalSpectrum A) := A ⧸ m.asIdeal

abbrev Primary (k : ℕ) (m : MaximalSpectrum A) := A ⧸ m.asIdeal ^ k

/-- Each point contributes its real residue signature or zero for a complex residue. -/
def localSignature {k : ℕ} (hk : k ≠ 0) (m : MaximalSpectrum A)
    (kind : Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ))
    (B : Matrix J J (Primary k m)) : ℤ :=
  match kind with
  | .inl u => matrixSignature (Matrix.of fun i j => u (primaryResidue m hk (B i j)))
  | .inr _ => 0

theorem localSignature_eq {I : Type*} [Fintype I] [DecidableEq I]
    {k : ℕ} (hk : k ≠ 0) (m : MaximalSpectrum A)
    (kind : Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ))
    (e : Module.Basis I ℝ (Primary k m)) (B : Matrix J J (Primary k m)) :
    matrixSignature (weightedHermite e B) = localSignature hk m kind B := by
  cases kind with
  | inl u =>
    let r := (u : Residue m →ₐ[ℝ] ℝ).comp (primaryResidue m hk)
    let : Nontrivial (Primary k m) := Ideal.Quotient.nontrivial_iff.mpr
      (ne_top_of_le_ne_top m.isMaximal.ne_top (Ideal.pow_le_self hk))
    have hh := weightedHermite_real_inertia_unscaled e B r
      (fun x => primary_real_deviation_nilpotent m hk u x)
    change (_ = _) ∧ (_ = _) at hh
    unfold localSignature matrixSignature
    rw [hh.1, hh.2]
    rfl
  | inr u =>
    exact matrixSignature_eq_zero (primary_complex_inertia m hk u e B)

/-- Trace signature on the basis transported from the primary decomposition.
The result includes arbitrary weights and does not require a reduced ideal. -/
theorem weightedHermite_primary_sum {L : MaximalSpectrum A → Type*}
    [∀ i, Fintype (L i)] {k : ℕ} (hk : k ≠ 0)
    (E : A ≃ₐ[ℝ] ∀ m : MaximalSpectrum A, Primary k m)
    (kind : ∀ m : MaximalSpectrum A, Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ))
    (e : ∀ m : MaximalSpectrum A, Module.Basis (L m) ℝ (Primary k m))
    (B : Matrix J J A) :
    matrixSignature (weightedHermite ((productBasis e).map E.symm.toLinearEquiv) B) =
      ∑ m, localSignature hk m (kind m) (Matrix.of fun i j => E (B i j) m) := by
  rw [weightedHermite_transport]
  let T := Matrix.of (fun i j => E (B i j))
  calc
    matrixSignature (weightedHermite (productBasis e) T) =
        ∑ m, matrixSignature (weightedHermite (e m) (componentWeight T m)) := by
      obtain ⟨hp, hn⟩ := weightedHermite_pi_signature e T
      simp [matrixSignature, hp, hn, Nat.cast_sum, Finset.sum_sub_distrib]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro m _
      exact localSignature_eq hk m (kind m) (e m) (componentWeight T m)

end LocalSum

section BasisInvariance

variable {A I I' J : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype I] [Fintype I'] [Fintype J] [DecidableEq I] [DecidableEq I'] [DecidableEq J]

def coordinatesToAlgebra (e : Module.Basis I ℝ A) :
    ((I × J) → ℝ) ≃ₗ[ℝ] (J → A) where
  toFun v j := e.equivFun.symm (fun i => v (i, j))
  invFun w p := e.equivFun (w p.2) p.1
  left_inv := by
    intro v
    funext p
    change e.equivFun (e.equivFun.symm (fun i => v (i, p.2))) p.1 = v p
    rw [e.equivFun.apply_symm_apply]
  right_inv := by
    intro w
    funext j
    exact e.equivFun.symm_apply_apply (w j)
  map_add' := by
    intro v w
    funext j
    exact map_add e.equivFun.symm (fun i => v (i, j)) (fun i => w (i, j))
  map_smul' := by
    intro r v
    funext j
    exact map_smul e.equivFun.symm r (fun i => v (i, j))

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
private theorem coordinates_sum (e : Module.Basis I ℝ A) (v : (I × J) → ℝ) (j : J) :
    coordinatesToAlgebra e v j = ∑ i, v (i,j) • e i := by
  change e.equivFun.symm (fun i => v (i,j)) = _
  simpa only [LinearEquiv.apply_symm_apply] using
    (e.sum_equivFun (e.equivFun.symm (fun i => v (i,j)))).symm

theorem weightedHermite_eval_intrinsic (e : Module.Basis I ℝ A) (B : Matrix J J A)
    (v : (I × J) → ℝ) :
    (weightedHermite e B).toQuadraticForm' v =
      ∑ j, ∑ k, Algebra.trace ℝ A
        (coordinatesToAlgebra e v j * coordinatesToAlgebra e v k * B j k) := by
  simp_rw [coordinates_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, map_sum]
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct, weightedHermite,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset I)) (t := (Finset.univ : Finset J))]
  apply Finset.sum_congr rfl
  intro j _
  have reorder (P : I → I → J → ℝ) :
      (∑ i, ∑ l, ∑ k, P i l k) = ∑ k, ∑ i, ∑ l, P i l k := by
    calc
      _ = ∑ i, ∑ k, ∑ l, P i l k :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [reorder (fun i l k => v (i,j) *
    (Algebra.trace ℝ A (e i * e l * B j k) * v (l,k)))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro l _
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  ring

theorem weightedHermite_change_basis (e : Module.Basis I ℝ A) (f : Module.Basis I' ℝ A)
    (B : Matrix J J A) :
    Equivalent (weightedHermite e B).toQuadraticForm' (weightedHermite f B).toQuadraticForm' := by
  let E : (I × J → ℝ) ≃ₗ[ℝ] (I' × J → ℝ) :=
    (coordinatesToAlgebra e).trans (coordinatesToAlgebra f).symm
  refine ⟨{ __ := E, map_app' := ?_ }⟩
  intro v
  change (weightedHermite f B).toQuadraticForm' (E v) = (weightedHermite e B).toQuadraticForm' v
  have hx : coordinatesToAlgebra f (E v) = coordinatesToAlgebra e v :=
    (coordinatesToAlgebra f).apply_symm_apply _
  rw [weightedHermite_eval_intrinsic, weightedHermite_eval_intrinsic, hx]

theorem weightedHermite_signature_basis (e : Module.Basis I ℝ A) (f : Module.Basis I' ℝ A)
    (B : Matrix J J A) :
    matrixSignature (weightedHermite e B) = matrixSignature (weightedHermite f B) := by
  have h := weightedHermite_change_basis e f B
  rw [matrixSignature, matrixSignature, h.sigPos_eq, h.sigNeg_eq]

end BasisInvariance

section Counting

variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
local instance : Fintype (MaximalSpectrum A) := Fintype.ofFinite _

/-- Any basis gives the same weighted Hermite count over the local residue fields. -/
theorem weightedHermite_local_count (e : Module.Basis I ℝ A) (B : Matrix J J A) :
    ∃ (k : ℕ) (hk : k ≠ 0) (E : A ≃ₐ[ℝ] ∀ m : MaximalSpectrum A, Primary k m)
      (kind : ∀ m : MaximalSpectrum A, Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ)),
      matrixSignature (weightedHermite e B) =
        ∑ m, localSignature hk m (kind m) (Matrix.of fun i j => E (B i j) m) := by
  obtain ⟨k, hk, ⟨E⟩⟩ := exists_primary_decomposition (A := A)
  let kind (m : MaximalSpectrum A) : Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ) :=
    if h : Nonempty (Residue m ≃ₐ[ℝ] ℝ) then .inl (Classical.choice h)
    else .inr (Classical.choice ((residue_real_or_complex m).resolve_left h))
  let b (m : MaximalSpectrum A) := Module.Free.chooseBasis ℝ (Primary k m)
  let _ (m : MaximalSpectrum A) : Fintype (Module.Free.ChooseBasisIndex ℝ (Primary k m)) :=
    Fintype.ofFinite _
  refine ⟨k, hk.ne', E, kind, ?_⟩
  rw [weightedHermite_signature_basis e ((productBasis b).map E.symm.toLinearEquiv)]
  exact weightedHermite_primary_sum hk.ne' E kind b B

end Counting

section RealCounting
variable {A I J : Type*} [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
local instance : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
local instance : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
local instance : Fintype (A →ₐ[ℝ] ℝ) := Fintype.ofEquiv _ realPointIdealEquiv.symm

/-- The weighted Hermite form counts each scalar-valued point once, with its
residue weight's signature, including for a nonreduced algebra. -/
theorem weightedHermite_sum_real_points (e : Module.Basis I ℝ A) (B : Matrix J J A) :
    matrixSignature (weightedHermite e B) =
      ∑ f : A →ₐ[ℝ] ℝ, matrixSignature (Matrix.of fun i j => f (B i j)) := by
  classical
  obtain ⟨k, hk, E, hE⟩ := exists_canonical_primary_decomposition (A := A)
  let kind (m : MaximalSpectrum A) : Sum (Residue m ≃ₐ[ℝ] ℝ) (Residue m ≃ₐ[ℝ] ℂ) :=
    if h : Nonempty (Residue m ≃ₐ[ℝ] ℝ) then .inl (Classical.choice h)
    else .inr (Classical.choice ((residue_real_or_complex m).resolve_left h))
  let b (m : MaximalSpectrum A) := Module.Free.chooseBasis ℝ (Primary k m)
  let _ (m : MaximalSpectrum A) : Fintype (Module.Free.ChooseBasisIndex ℝ (Primary k m)) :=
    Fintype.ofFinite _
  rw [weightedHermite_signature_basis e ((productBasis b).map E.symm.toLinearEquiv),
    weightedHermite_primary_sum hk.ne' E kind b B]
  let G (m : MaximalSpectrum A) (hm : Nonempty (Residue m ≃ₐ[ℝ] ℝ)) : ℤ :=
    matrixSignature (Matrix.of fun i j => Classical.choice hm (Ideal.Quotient.mk _ (B i j)))
  calc
    _ = ∑ m, if hm : Nonempty (Residue m ≃ₐ[ℝ] ℝ) then G m hm else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      by_cases hm : Nonempty (Residue m ≃ₐ[ℝ] ℝ)
      · simp only [kind, dite_eq_left hm, localSignature, G, Matrix.of_apply, hE]
        rfl
      · simp [kind, hm, localSignature]
    _ = ∑ m : {m : MaximalSpectrum A // Nonempty (Residue m ≃ₐ[ℝ] ℝ)}, G m.1 m.2 := by
      rw [Finset.sum_dite]
      simp only [Finset.sum_const_zero, add_zero]
      let T : Finset (MaximalSpectrum A) := Finset.univ.filter (fun x => Nonempty (Residue x ≃ₐ[ℝ] ℝ))
      let E₀ : (↥T) ≃ {m : MaximalSpectrum A // Nonempty (Residue m ≃ₐ[ℝ] ℝ)} :=
        Equiv.subtypeEquivRight (fun _ => by simp [T])
      exact Finset.sum_equiv E₀ (fun _ => by simp) (fun _ _ => rfl)
    _ = _ := by
      exact Fintype.sum_equiv realPointIdealEquiv.symm _ _ (fun _ => rfl)

end RealCounting

section StationaryCounting

variable {σ I J : Type*} [Fintype σ] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- For a monic stationary system with strict degree descent, the Hermite
signature is exactly the sum of the weighted signatures at its real roots. -/
theorem weightedHermite_sum_stationary_points (q : ℕ)
    (tail : σ → MvPolynomial σ ℝ) (hdeg : ∀ i, (tail i).totalDegree < q)
    [Fintype (StationaryPoint q tail)]
    (e : Module.Basis I ℝ ((MvPolynomial σ ℝ) ⧸ stationaryIdeal q tail))
    (B : Matrix J J (MvPolynomial σ ℝ)) :
    matrixSignature (weightedHermite e (Matrix.of fun i j =>
      Ideal.Quotient.mk (stationaryIdeal q tail) (B i j))) =
      ∑ x : StationaryPoint q tail,
        matrixSignature (Matrix.of fun i j => MvPolynomial.eval x.val (B i j)) := by
  let : Module.Finite ℝ ((MvPolynomial σ ℝ) ⧸ stationaryIdeal q tail) :=
    stationary_finite q tail hdeg
  rw [weightedHermite_sum_real_points]
  refine @Fintype.sum_equiv _ _ _ ?_ ?_ ?_ (stationaryPointsEquiv q tail).symm ?_ ?_ ?_
  intro f
  let x := (stationaryPointsEquiv q tail).symm f
  have h : stationaryPointEvaluation q tail x = f :=
    (stationaryPointsEquiv q tail).apply_symm_apply f
  change matrixSignature (Matrix.of fun i j => f (Ideal.Quotient.mk (stationaryIdeal q tail) (B i j))) =
    matrixSignature (Matrix.of fun i j => MvPolynomial.eval x.val (B i j))
  apply congrArg matrixSignature
  ext i j
  exact DFunLike.congr_fun h.symm (Ideal.Quotient.mk _ (B i j))


end StationaryCounting
end Vienna15
