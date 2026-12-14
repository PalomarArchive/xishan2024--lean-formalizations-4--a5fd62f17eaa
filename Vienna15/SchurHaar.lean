module

public import Vienna15.YoungScalar

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical
namespace Vienna15.Shape

variable {m n d k : ℕ} (μ : Shape d k) (s : LocalPair m n → ℝ)

theorem youngTrace_mean_of_scalar {t : ℂ}
    (ht : μ.youngMatrix (LocalPair m n) * tensorAverage μ.Box s =
      t • μ.youngMatrix (LocalPair m n)) (X : PairOperator m n) :
    (∫ U, μ.youngTrace (X * orbitState s U) ∂unitaryHaar m n) = t * μ.youngTrace X := by
  let Y := μ.youngMatrix (LocalPair m n)
  let T := wordOperator μ.Box X
  let F := orbitTensor μ.Box s
  have hF : Continuous F := continuous_orbitTensor _ _
  have he (U : GlobalUnitary m n) :
      μ.youngTrace (X * orbitState s U) =
        (Yᴴ * Y * T * F U).trace / μ.normalization := by
    rw [youngTrace, wordOperator_mul, ← Matrix.mul_assoc]
    rfl
  simp_rw [he]
  rw [integral_div, ← unitaryMean_trace _ (continuous_const.matrix_mul hF),
    mul_unitaryMean _ _ hF]
  change (Yᴴ * Y * T * tensorAverage μ.Box s).trace / (μ.normalization : ℂ) =
    t * ((Yᴴ * Y * T).trace / (μ.normalization : ℂ))
  have hT : T * tensorAverage μ.Box s = tensorAverage μ.Box s * T :=
    tensorAverage_commute _ _ _
  have hY : Y * tensorAverage μ.Box s = t • Y := ht
  rw [Matrix.mul_assoc, hT, ← Matrix.mul_assoc, Matrix.mul_assoc Yᴴ Y, hY,
    Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul, mul_div_assoc]

theorem youngTrace_orbit (U : GlobalUnitary m n) :
    μ.youngTrace (orbitState s U) = (evalLambda s (μ.schur (LocalPair m n)) : ℂ) :=
  (μ.youngTrace_conj U _).trans (μ.youngTrace_diagonal s)

theorem youngTrace_one (α : Type) [Fintype α] [DecidableEq α] :
    μ.youngTrace (1 : Matrix α α ℂ) =
      (MvPolynomial.eval (fun _ : α => (1 : ℚ)) (μ.schur α) : ℂ) := by
  have h := μ.youngTrace_diagonal (fun _ : α => (1 : ℝ))
  simp only [Complex.ofReal_one, diagonal_one] at h
  rw [h, μ.schur_one]
  simp [schur]

theorem youngTrace_haar (X : PairOperator m n) (hd : Fintype.card (LocalPair m n) = d) :
    (∫ U, μ.youngTrace (X * orbitState s U) ∂unitaryHaar m n) =
      μ.youngTrace X * (evalLambda s (μ.schur (LocalPair m n)) : ℂ) /
        (MvPolynomial.eval (fun _ => (1 : ℚ)) (μ.schur (LocalPair m n)) : ℂ) := by
  obtain ⟨t,ht⟩ := μ.young_tensorAverage_scalar s hd
  have he := μ.youngTrace_mean_of_scalar s ht 1
  simp only [Matrix.one_mul, μ.youngTrace_orbit, integral_const, probReal_univ,
    one_smul, μ.youngTrace_one] at he
  have hn : (MvPolynomial.eval (fun _ => (1 : ℚ)) (μ.schur (LocalPair m n)) : ℂ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (μ.schur_one_pos _ hd).ne'
  rw [μ.youngTrace_mean_of_scalar s ht, he, ← mul_assoc, mul_div_cancel_right₀ _ hn,
    mul_comm]

end Vienna15.Shape

namespace Vienna15
variable {m n k : ℕ}

/-- The orbital integral of each normalized Young trace gives precisely
the two Schur evaluations in the corresponding grid summand. -/
theorem gridSchur_haar (s : LocalPair m n → ℝ) (A : MomentGrid m n k)
    (μ : MomentShape m n k) :
    (μ.hookDimension : ℂ) *
      (∫ U, μ.youngTrace (gridGram A * orbitState s U) ∂unitaryHaar m n) =
    (gridSchurTerm A μ : ℂ) * (evalLambda s (μ.schur (LocalPair m n)) : ℂ) := by
  have he : μ.youngTrace (gridGram A) = (μ.schurGram (gridMatrix A) : ℂ) :=
    μ.youngTrace_gaussian (gridMatrix A)
  rw [μ.youngTrace_haar s _ (localPair_card m n), he, gridSchurTerm, Rat.cast_div, Rat.cast_mul]
  ring

theorem schurMoment_haar_sum (s : LocalPair m n → ℝ) (A : MomentGrid m n k) :
    (evalLambda s (schurMoment A) : ℂ) =
      ∑ μ : MomentShape m n k, (μ.hookDimension : ℂ) *
        (∫ U, μ.youngTrace (gridGram A * orbitState s U) ∂unitaryHaar m n) := by
  rw [schurMoment, map_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro μ _
  rw [gridSchur_haar, map_mul]
  simp only [evalLambda, MvPolynomial.eval₂Hom_C, Rat.coe_castHom, Complex.ofReal_mul,
    Complex.ofReal_ratCast]

end Vienna15
