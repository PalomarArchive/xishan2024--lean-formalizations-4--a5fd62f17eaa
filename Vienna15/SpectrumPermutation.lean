module

public import Vienna15.FormalOuter

@[expose] public section

noncomputable section
open Matrix Polynomial
open scoped Classical
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ) (π σ : Equiv.Perm (LocalPair m n))

theorem probability_permute (hs : ProbabilitySpectrum s) : ProbabilitySpectrum (s ∘ π) :=
  ⟨fun i => hs.1 (π i), (Equiv.sum_comp π s).trans hs.2⟩

theorem ase_permute (hs : AbsolutelySeparable s) : AbsolutelySeparable (s ∘ π) := by
  intro U
  let u : PairOperator m n := U
  have hu : u * uᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  have hv : u.submatrix id π.symm ∈ unitaryGroup (LocalPair m n) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, hu, submatrix_id_id]
  have h := hs ⟨_,hv⟩
  let d := fun i => ((s ∘ π) i : ℂ)
  have he : diagonal (fun i => (s i : ℂ)) = (diagonal d).submatrix π.symm π.symm := by
    rw [submatrix_diagonal_equiv]
    simp [d, Function.comp_def]
  change u.submatrix id π.symm * diagonal (fun i => (s i : ℂ)) *
    (u.submatrix id π.symm)ᴴ ∈ _ at h
  rw [he, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id] at h
  exact h

def renameParameters : ParameterRing m n →+* ParameterRing m n :=
  mapRingHom (mapRingHom (MvPolynomial.rename (R := ℚ) π).toRingHom)

theorem renameParameters_mul :
    (renameParameters σ).comp (renameParameters π) = renameParameters (σ * π) := by
  rw [renameParameters, renameParameters, mapRingHom_comp, mapRingHom_comp]
  unfold renameParameters
  congr 2
  exact RingHom.ext fun p => MvPolynomial.rename_rename π σ p

theorem parameters_rename (ε η : ℝ) :
    (parameters s ε η).comp (renameParameters π) = parameters (s ∘ π) ε η := by
  apply RingHom.ext
  intro p
  change eval₂ (eval₂RingHom (evalLambda s) η) ε
    (p.map (mapRingHom (MvPolynomial.rename π).toRingHom)) = _
  rw [eval₂_map]
  have he : (eval₂RingHom (evalLambda s) η).comp
      (mapRingHom (MvPolynomial.rename π).toRingHom) =
        eval₂RingHom (evalLambda (s ∘ π)) η := by
    apply RingHom.ext
    intro q
    change eval₂ (evalLambda s) η (q.map (MvPolynomial.rename π).toRingHom) = _
    rw [eval₂_map, show (evalLambda s).comp (MvPolynomial.rename π).toRingHom =
      evalLambda (s ∘ π) from RingHom.ext fun r => MvPolynomial.eval₂Hom_rename _ _ _ r]
    rfl
  rw [he]
  rfl

theorem parameters_coeff (ε η : ℝ) (p : SpectrumPolynomial m n) (i : ℕ) :
    parameters s ε η (p.coeff i) =
      ((specializeTCoefficient p s i).map (evalRingHom η)).eval ε := by
  change eval₂ (eval₂RingHom (evalLambda s) η) ε (p.coeff i) =
    (((p.coeff i).map (mapRingHom (evalLambda s))).map (evalRingHom η)).eval ε
  rw [eval_map, eval₂_map]
  have he : (evalRingHom η).comp (mapRingHom (evalLambda s)) = eval₂RingHom (evalLambda s) η :=
    RingHom.ext fun _ => eval_map _ _
  rw [he]

section Orbit
variable {G R : Type} [Group G] [Fintype G] [CommRing R]
  (ρ : G → R →+* R) (p : Polynomial R)

def orbitProduct : Polynomial R := ∏ τ, p.map (ρ τ)

theorem orbitProduct_invariant (hρ : ∀ x y, (ρ x).comp (ρ y) = ρ (x * y)) (x : G) :
    (orbitProduct ρ p).map (ρ x) = orbitProduct ρ p := by
  rw [orbitProduct, Polynomial.map_prod]
  refine Fintype.prod_equiv (Equiv.mulLeft x) _ _ ?_
  intro τ
  rw [Polynomial.map_map, hρ]
  rfl

end Orbit

def spectrumProduct (p : SpectrumPolynomial m n) : SpectrumPolynomial m n :=
  orbitProduct (R := ParameterRing m n) renameParameters p

theorem spectrumProduct_invariant (p : SpectrumPolynomial m n) :
    (spectrumProduct p).map (renameParameters π) = spectrumProduct p :=
  orbitProduct_invariant (R := ParameterRing m n) renameParameters p
    (fun x y => renameParameters_mul y x) π

theorem spectrumProduct_symmetric (p : SpectrumPolynomial m n) :
    SymmetricSpectrumCoefficients (spectrumProduct p) := by
  intro i a b τ
  have h := congrArg (fun q => spectrumCoefficient q i a b) (spectrumProduct_invariant τ p)
  dsimp only [spectrumCoefficient] at h
  rw [coeff_map] at h
  change ((((spectrumProduct p).coeff i).map
    (mapRingHom (MvPolynomial.rename τ).toRingHom)).coeff a).coeff b = _ at h
  rw [coeff_map] at h
  change ((((spectrumProduct p).coeff i).coeff a).map
    (MvPolynomial.rename τ).toRingHom).coeff b = _ at h
  rw [coeff_map] at h
  exact h

end Vienna15
