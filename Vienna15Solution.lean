module

public import Vienna15

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

theorem spectralCriterion (m n : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) :
    (spectralPolynomial m n).Monic ∧ SymmetricSpectrumCoefficients (spectralPolynomial m n) ∧
      ∀ s : LocalPair m n → ℝ, ProbabilitySpectrum s →
        (AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s) :=
  theorem1 m n hm hn

theorem schurExpansion (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).IsHomogeneous k ∧ (momentPolynomial m n k).totalDegree = k ∧
      (∀ π : Equiv.Perm (LocalPair m n),
        MvPolynomial.rename π (momentPolynomial m n k) = momentPolynomial m n k) ∧
      (∀ μ : MomentShape m n k, 0 < schurCoefficient m n k μ) ∧
      momentPolynomial m n k =
        ∑ μ : MomentShape m n k, MvPolynomial.C (schurCoefficient m n k μ) *
          μ.schur (LocalPair m n) :=
  momentPolynomial_structure m n k hm hn hk

theorem robustnessCriterion {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    (∃ (X : PairOperator m n) (U : GlobalUnitary m n),
      X ∈ dualWitnesses m n ∧ traceFunctional X (orbitState s U) = robustnessFactor s ∧
      1 + generalizedRobustness (orbitState s U) = robustnessFactor s) ∧
    (robustnessFactor s = 1 ↔ AbsolutelySeparable s) :=
  ⟨robustnessFactor_max s hs,robustnessFactor_eq_one_iff s hs⟩

theorem robustnessThreshold {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
    (r : ℝ) (hr : 0 < r) :
    spectralSignCriterion (spectralPolynomial m n) (r • s) ↔ r * robustnessFactor s ≤ 1 :=
  scaled_spectralSignCriterion s hs hr

theorem productMomentBounds {m n k : ℕ} (hm : 0 < m) (hn : 0 < n) (A : MomentGrid m n k) :
    productSupport (gridGram A) ^ k ≤ (productMoment k (gridMatrix A) : ℝ) ∧
    (productMoment k (gridMatrix A) : ℝ) ≤ momentC m n k * productSupport (gridGram A) ^ k :=
  productMoment_bounds hm hn A

theorem finiteSignSearch {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    ∃ k : ℕ, stoppingTest s k ∧ (∀ j < k, ¬ stoppingTest s j) ∧
      (robustnessFactor s = 1 ∨ (momentFactor m n k : ℝ) < robustnessFactor s ^ k) :=
  ⟨stoppingDegree s hs,stoppingDegree_spec s hs,fun _ => stoppingDegree_min s hs,
    (stoppingDegree_gap s hs).2⟩

theorem momentBounds (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).IsHomogeneous k ∧ (momentPolynomial m n k).totalDegree = k ∧
      (∀ π : Equiv.Perm (LocalPair m n),
        MvPolynomial.rename π (momentPolynomial m n k) = momentPolynomial m n k) ∧
      (∀ μ : MomentShape m n k, 0 < schurCoefficient m n k μ) ∧
      momentPolynomial m n k =
        ∑ μ : MomentShape m n k, MvPolynomial.C (schurCoefficient m n k μ) *
          μ.schur (LocalPair m n) ∧
      momentFactor m n k ≤ growthConstant m n * k ^ growthExponent m n ∧
      ∀ s : LocalPair m n → ℝ, ProbabilitySpectrum s →
        (robustnessFactor s ^ k / momentFactor m n k ≤ evalLambda s (momentPolynomial m n k) ∧
         evalLambda s (momentPolynomial m n k) ≤ robustnessFactor s ^ k) :=
  theorem2 m n k hm hn hk

theorem schurUniqueness {m n k : ℕ} (a : MomentShape m n k → ℚ)
    (ha : momentPolynomial m n k = ∑ μ : MomentShape m n k,
      MvPolynomial.C (a μ) * μ.schur (LocalPair m n)) :
    a = schurCoefficient m n k :=
  momentPolynomial_unique a ha

theorem momentCriteria {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    (AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s) ∧
    (AbsolutelySeparable s ↔ ∀ k : ℕ, 1 ≤ k → evalLambda s (momentPolynomial m n k) ≤ 1) ∧
    (∃ K : ℕ, 1 ≤ K ∧ stoppingTest s K ∧ (∀ j < K, ¬ stoppingTest s j) ∧
      (AbsolutelySeparable s ↔ evalLambda s (momentPolynomial m n K) ≤ 1)) :=
  all_spectral_criteria s hs

theorem localDimensionOne {m n : ℕ} (s : LocalPair m n → ℝ)
    (hs : ProbabilitySpectrum s) (h : m = 1 ∨ n = 1) : AbsolutelySeparable s :=
  absolutelySeparable_of_local_dimension_one s hs h

theorem uniformLogError {m n k : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
    (hk : 1 ≤ k) :
    |Real.log (evalLambda s (momentPolynomial m n k)) / k - Real.log (robustnessFactor s)| ≤
      Real.log (momentFactor m n k) / k :=
  momentPolynomial_log_error s hs hk

end Vienna15
