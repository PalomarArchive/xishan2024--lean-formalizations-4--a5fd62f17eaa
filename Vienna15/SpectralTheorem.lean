module

public import Vienna15.SpectrumConstruction
public import Vienna15.SamplingCompleteness

@[expose] public section

noncomputable section
open Matrix Filter
open scoped Topology Classical
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ)

def orbitCount (η : ℝ) : ℕ :=
  ∑ π : Equiv.Perm (LocalPair m n), totalOuterCount (s ∘ π) η

theorem spectralMatrix_count_of_nonneg (hs : ∀ i, 0 ≤ s i) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (spectralMatrix s ε η) =
      orbitCount s η * (2 * ((innerT m n).factorial : ℤ)) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ π : Equiv.Perm (LocalPair m n),
      matrixSignature (outerMatrix (s ∘ π) ε η) =
        totalOuterCount (s ∘ π) η * (2 * ((innerT m n).factorial : ℤ)) :=
    eventually_all.mpr fun π => outerMatrix_exact_count_of_nonneg _ (fun i => hs (π i)) η hη
  filter_upwards [h] with ε he
  rw [spectralMatrix, matrixSignature_blockDiagonal _
    (fun π : Equiv.Perm (LocalPair m n) => outerMatrix_symm (s ∘ π) ε η),
    orbitCount, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun π _ => he π

theorem spectralMatrix_exact_count (hs : ProbabilitySpectrum s) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (spectralMatrix s ε η) =
      orbitCount s η * (2 * ((innerT m n).factorial : ℤ)) :=
  spectralMatrix_count_of_nonneg s hs.1 η hη

theorem eventual_orbitCount_zero_iff (hs : ProbabilitySpectrum s) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, orbitCount s η = 0 ↔ AbsolutelySeparable s := by
  by_cases h : AbsolutelySeparable s
  · filter_upwards with η
    refine iff_of_true ?_ h
    unfold orbitCount
    apply Finset.sum_eq_zero
    intro π _
    exact totalOuterCount_zero_of_ase (s ∘ π) (probability_permute s π hs)
      (ase_permute s π h) η
  filter_upwards [eventually_totalOuterCount_pos s hs h] with η hη
  refine iff_of_false ?_ h
  have hh := Finset.single_le_sum (f := fun π : Equiv.Perm (LocalPair m n) => totalOuterCount (s ∘ π) η)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Equiv.refl _))
  rw [show s ∘ ⇑(Equiv.refl (LocalPair m n)) = s from rfl] at hh
  unfold orbitCount
  exact (hη.trans_le hh).ne'

/-- Theorem 1 for the explicit product of characteristic polynomials. -/
theorem absoluteSeparability_iff_signVariations (hs : ProbabilitySpectrum s) :
    AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s := by
  obtain ⟨η,hη,hcount,hcriterion⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).and
      ((eventual_orbitCount_zero_iff s hs).and (eventual_spectral_signature s))).exists
  obtain ⟨ε,he,hc⟩ := (hcriterion.and (spectralMatrix_exact_count s hs η hη)).exists
  have ht : (2 * ((innerT m n).factorial : ℤ)) ≠ 0 :=
    mul_ne_zero (by decide) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [he, hc, mul_eq_zero, or_iff_left ht, Nat.cast_eq_zero, hcount]

theorem theorem1 (m n : ℕ) (_hm : 2 ≤ m) (_hn : 2 ≤ n) :
    (spectralPolynomial m n).Monic ∧ SymmetricSpectrumCoefficients (spectralPolynomial m n) ∧
      ∀ spectrum : LocalPair m n → ℝ, ProbabilitySpectrum spectrum →
        (AbsolutelySeparable spectrum ↔ spectralSignCriterion (spectralPolynomial m n) spectrum) :=
  ⟨spectralPolynomial_monic m n, spectralPolynomial_symmetric m n,
    absoluteSeparability_iff_signVariations⟩

theorem spectrumTheorem : SpectrumTheoremStatement := by
  intro m n hm hn
  exact ⟨spectralPolynomial m n, theorem1 m n hm hn⟩

end Vienna15
