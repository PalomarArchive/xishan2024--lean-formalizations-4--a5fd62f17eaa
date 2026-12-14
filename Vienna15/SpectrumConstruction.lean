module

public import Vienna15.SpectrumPermutation
public import Vienna15.OuterSpecialization

@[expose] public section

noncomputable section
open Matrix Polynomial Filter
open scoped Topology Classical
namespace Vienna15

section Orbit
variable {G R : Type} [Fintype G] [CommRing R]
  (ρ : G → R →+* R) (p : Polynomial R)

theorem orbitProduct_monic (hp : p.Monic) : (orbitProduct ρ p).Monic :=
  monic_prod_of_monic _ _ fun i _ => hp.map (ρ i)

theorem orbitProduct_map (f : R →+* ℝ) :
    (orbitProduct ρ p).map f = ∏ τ, p.map (f.comp (ρ τ)) := by
  rw [orbitProduct, Polynomial.map_prod]
  exact Finset.prod_congr rfl fun _ _ => Polynomial.map_map _ _ _

end Orbit

/-- The product over all spectral permutations in Theorem 1. -/
def spectralPolynomial (m n : ℕ) : SpectrumPolynomial m n :=
  spectrumProduct (rationalA m n).charpoly

theorem spectrumProduct_monic {m n : ℕ} (p : SpectrumPolynomial m n) (hp : p.Monic) :
    (spectrumProduct p).Monic := by
  unfold spectrumProduct
  exact orbitProduct_monic (R := ParameterRing m n) (@renameParameters m n) p hp

theorem spectralPolynomial_monic (m n : ℕ) : (spectralPolynomial m n).Monic := by
  unfold spectralPolynomial
  apply spectrumProduct_monic
  exact Matrix.charpoly_monic (rationalA m n)

theorem spectralPolynomial_symmetric (m n : ℕ) :
    SymmetricSpectrumCoefficients (spectralPolynomial m n) :=
  spectrumProduct_symmetric _

variable {m n : ℕ} (s : LocalPair m n → ℝ)

theorem spectralPolynomial_eval (ε η : ℝ) (hη : η ≠ 0) :
    (spectralPolynomial m n).map (parameters s ε η) =
      ∏ π : Equiv.Perm (LocalPair m n), (outerMatrix (s ∘ π) ε η).charpoly := by
  refine (orbitProduct_map (R := ParameterRing m n) renameParameters
    (rationalA m n).charpoly (parameters s ε η)).trans ?_
  apply Finset.prod_congr rfl
  intro π _
  rw [parameters_rename, ← eval_rationalA (s ∘ π) ε η hη,
    Matrix.charpoly_map (rationalA m n) (parameters (s ∘ π) ε η)]

theorem eventual_entries (χ : SpectrumPolynomial m n) (hχ : χ.Monic) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      polynomialSignedEntries (χ.map (parameters s ε η)) = spectralSigns χ s := by
  let l := (List.range (χ.natDegree + 1)).reverse
  filter_upwards [eventually_lex_signs_on_list l (specializeTCoefficient χ s)] with η hη
  filter_upwards [hη] with ε he
  unfold polynomialSignedEntries spectralSigns signedEntries
  rw [hχ.natDegree_map]
  apply List.filterMap_congr
  intro i hi
  have h := List.map_inj_left.mp he i hi
  simp only [Polynomial.coeff_map, parameters_coeff, h]

abbrev SpectrumIndex (m n : ℕ) := OuterIndex m n × Equiv.Perm (LocalPair m n)

def spectralMatrix (ε η : ℝ) : Matrix (SpectrumIndex m n) (SpectrumIndex m n) ℝ :=
  blockDiagonal fun π => outerMatrix (s ∘ π) ε η

theorem spectralMatrix_symm (ε η : ℝ) : (spectralMatrix s ε η).IsSymm :=
  symm_blockDiagonal _ fun π => outerMatrix_symm (s ∘ π) ε η

theorem spectralMatrix_charpoly (ε η : ℝ) (hη : η ≠ 0) :
    (spectralMatrix s ε η).charpoly = (spectralPolynomial m n).map (parameters s ε η) := by
  rw [spectralMatrix, charpoly_blockDiagonal, spectralPolynomial_eval s ε η hη]

theorem eventual_spectral_signature :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      spectralSignCriterion (spectralPolynomial m n) s ↔
        matrixSignature (spectralMatrix s ε η) = 0 := by
  filter_upwards [self_mem_nhdsWithin,
    eventual_entries s _ (spectralPolynomial_monic m n)] with η hη h
  filter_upwards [h] with ε he
  rw [matrixSignature_zero_iff_charpoly_variations _ (spectralMatrix_symm s ε η),
    spectralMatrix_charpoly s ε η (show 0 < η from hη).ne', he]
  rfl

end Vienna15
