module

public import Vienna15.ShapeSampling
public import Vienna15.HaarStopping

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical ComplexOrder
namespace Vienna15

variable {m n k : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)

theorem continuous_youngTrace_orbit (μ : MomentShape m n k) (X : PairOperator m n) :
    Continuous (fun U => μ.youngTrace (X * orbitState s U)) := by
  simp only [Shape.youngTrace,wordOperator_mul,← Matrix.mul_assoc]
  exact (continuous_const.matrix_mul (continuous_orbitTensor μ.Box s)).matrix_trace.div_const _

include hs

/-- The Schur sum for one Gaussian grid point equals its orbital moment. -/
theorem schurMoment_eq_haarMoment (A : MomentGrid m n k) :
    evalLambda s (schurMoment A) = haarMoment s (gridGram A) k := by
  apply Complex.ofReal_injective
  rw [schurMoment_haar_sum,haarMoment, ← integral_complex_ofReal]
  have h (μ : MomentShape m n k) (_ : μ ∈ Finset.univ) :
      Integrable (fun U => (μ.hookDimension : ℂ) * μ.youngTrace (gridGram A * orbitState s U))
        (unitaryHaar m n) :=
    (continuous_const.mul (continuous_youngTrace_orbit s μ (gridGram A))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ h]
  apply integral_congr_ae
  filter_upwards with U
  have he : (traceFunctional (gridGram A) (orbitState s U) : ℂ) =
      (gridGram A * orbitState s U).trace := by
    rw [traceFunctional_apply]
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def,← trace_conjTranspose,conjTranspose_mul,(gridGram_psd A).isHermitian.eq,
      (orbitState_psd s hs U).isHermitian.eq,trace_mul_comm]
  rw [Complex.ofReal_pow,he,trace_power_young k (localPair_card m n)]

theorem momentPolynomial_eq_haarGridAverage (k : ℕ) :
    evalLambda s (momentPolynomial m n k) = haarGridAverage s k := by
  rw [momentPolynomial_eval]
  simp only [schurMoment_eq_haarMoment s hs,haarGridAverage,normalizedHaarMoment]

theorem momentPolynomial_bounds (hk : 1 ≤ k) :
    robustnessFactor s ^ k / momentFactor m n k ≤ evalLambda s (momentPolynomial m n k) ∧
    evalLambda s (momentPolynomial m n k) ≤ robustnessFactor s ^ k := by
  have hmn := spectrum_dim_pos s hs
  rw [momentPolynomial_eq_haarGridAverage s hs]
  exact haarGridAverage_bounds s hs (Nat.pos_of_mul_pos_right hmn) (Nat.pos_of_mul_pos_left hmn) hk

theorem momentPolynomial_criterion :
    AbsolutelySeparable s ↔ ∀ k : ℕ, 1 ≤ k → evalLambda s (momentPolynomial m n k) ≤ 1 := by
  have hmn := spectrum_dim_pos s hs
  simp_rw [momentPolynomial_eq_haarGridAverage s hs]
  exact haarGridAverage_criterion s hs (Nat.pos_of_mul_pos_right hmn) (Nat.pos_of_mul_pos_left hmn)

theorem momentPolynomial_stopping :
    AbsolutelySeparable s ↔ evalLambda s (momentPolynomial m n (stoppingDegree s hs)) ≤ 1 := by
  rw [momentPolynomial_eq_haarGridAverage s hs]
  exact haarGridAverage_stopping s hs

theorem momentPolynomial_stopping_criterion :
    ∃ K : ℕ, 1 ≤ K ∧ stoppingTest s K ∧ (∀ j < K, ¬ stoppingTest s j) ∧
      (AbsolutelySeparable s ↔ evalLambda s (momentPolynomial m n K) ≤ 1) :=
  ⟨stoppingDegree s hs,(stoppingDegree_spec s hs).1,stoppingDegree_spec s hs,
    fun _ => stoppingDegree_min s hs,momentPolynomial_stopping s hs⟩

omit hs in
/-- Theorem 2 with the rational polynomial and its explicit Schur expansion. -/
theorem theorem2 (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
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
         evalLambda s (momentPolynomial m n k) ≤ robustnessFactor s ^ k) := by
  obtain ⟨hh,hd,hsym,hpos,he⟩ := momentPolynomial_structure m n k hm hn hk
  exact ⟨hh,hd,hsym,hpos,he,momentFactor_bound (by omega) (by omega) hk,
    fun s hs => momentPolynomial_bounds s hs hk⟩

end Vienna15
