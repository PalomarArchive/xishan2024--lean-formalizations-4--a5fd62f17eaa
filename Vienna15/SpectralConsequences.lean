module

public import Vienna15.SchurUniqueness

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15

variable {m n k : ℕ}

theorem product_of_local_dimension_one (h : m = 1 ∨ n = 1)
    (v : LocalPair m n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) :
    ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a ∧ IsUnitVector b ∧
      productVector a b = v := by
  rcases h with rfl | rfl
  · refine ⟨fun _ => 1,fun j => v (0,j),by simp [IsUnitVector],?_,?_⟩
    · simpa [LocalPair,Fintype.sum_prod_type,Fin.sum_univ_one,IsUnitVector] using hv
    · funext ⟨i,j⟩
      simp [productVector,Subsingleton.elim i 0]
  · refine ⟨fun i => v (i,0),fun _ => 1,?_,by simp [IsUnitVector],?_⟩
    · simpa [LocalPair,Fintype.sum_prod_type,Fin.sum_univ_one,IsUnitVector] using hv
    · funext ⟨i,j⟩
      simp [productVector,Subsingleton.elim j 0]

theorem absolutelySeparable_of_local_dimension_one (s : LocalPair m n → ℝ)
    (hs : ProbabilitySpectrum s) (h : m = 1 ∨ n = 1) : AbsolutelySeparable s := by
  intro U
  let v := fun j i => U.val i j
  let P := fun j => vecMulVec (v j) (star (v j))
  have hv (j : LocalPair m n) : ∑ i, Complex.normSq (v j i) = 1 := by
    have he := congrArg (fun A => A j j) (show U.valᴴ * U.val = 1 from U.property.1)
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_one]
    simp only [mul_apply,conjTranspose_apply,one_apply_eq,Complex.star_def] at he
    simpa only [v,mul_comm _ (U.val _ j),Complex.mul_conj] using he
  have hp (j : LocalPair m n) : P j ∈ separableStates m n := by
    obtain ⟨a,b,ha,hb,he⟩ := product_of_local_dimension_one h (v j) (hv j)
    apply subset_convexHull ℝ
    exact ⟨a,b,ha,hb,by rw [pureProductProjector_eq_vecMulVec,he]⟩
  have he : orbitState s U = ∑ j, s j • P j := by
    ext i l
    rw [orbitState,mul_apply]
    simp only [mul_diagonal,conjTranspose_apply,Matrix.sum_apply,
      Matrix.smul_apply,Complex.real_smul,P,vecMulVec_apply,Pi.star_apply,v]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change orbitState s U ∈ separableStates m n
  rw [he]
  exact (convex_convexHull ℝ _).sum_mem (fun j _ => hs.1 j) hs.2 (fun j _ => hp j)

theorem momentPolynomial_log_error (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
    (hk : 1 ≤ k) :
    |Real.log (evalLambda s (momentPolynomial m n k)) / k - Real.log (robustnessFactor s)| ≤
      Real.log (momentFactor m n k) / k := by
  obtain ⟨hl,hu⟩ := momentPolynomial_bounds s hs hk
  have hmn := spectrum_dim_pos s hs
  have hf : (0 : ℝ) < momentFactor m n k := Nat.cast_pos.mpr
    (momentFactor_pos (Nat.pos_of_mul_pos_right hmn) (Nat.pos_of_mul_pos_left hmn) hk)
  have hr := pow_pos (zero_lt_one.trans_le (one_le_robustnessFactor s hs)) k
  have hlow := Real.log_le_log (div_pos hr hf) hl
  have hupp := Real.log_le_log ((div_pos hr hf).trans_le hl) hu
  rw [Real.log_div hr.ne' hf.ne',Real.log_pow] at hlow
  rw [Real.log_pow] at hupp
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hk').mpr
      (by rwa [mul_comm]))),sub_div' hk'.ne']
  exact div_le_div_of_nonneg_right (by linarith) hk'.le

theorem all_spectral_criteria (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    (AbsolutelySeparable s ↔ spectralSignCriterion (spectralPolynomial m n) s) ∧
    (AbsolutelySeparable s ↔ ∀ k : ℕ, 1 ≤ k → evalLambda s (momentPolynomial m n k) ≤ 1) ∧
    (∃ K : ℕ, 1 ≤ K ∧ stoppingTest s K ∧ (∀ j < K, ¬ stoppingTest s j) ∧
      (AbsolutelySeparable s ↔ evalLambda s (momentPolynomial m n K) ≤ 1)) :=
  ⟨absoluteSeparability_iff_signVariations s hs,momentPolynomial_criterion s hs,
    momentPolynomial_stopping_criterion s hs⟩

end Vienna15
