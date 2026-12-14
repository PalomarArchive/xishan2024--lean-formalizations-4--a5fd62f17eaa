module

public import Vienna15.SchurMomentBounds

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

variable {α : Type} [Fintype α] [DecidableEq α] {d k : ℕ}

/-- Recover a linear combination of Schur values as a trace on tensor space. -/
theorem schur_combination_trace (a : Shape d k → ℚ)
    (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    (wordOperator (Fin k) A * centralCombination (Fin k) α d k
      (fun μ => (a μ : ℂ) / μ.hookDimension)).trace =
      (eval₂Hom (Rat.castHom ℝ) hA.eigenvalues
        (∑ μ : Shape d k, C (a μ) * μ.schur α) : ℝ) := by
  rw [trace_mul_comm,centralCombination_apply,Matrix.sum_mul,Matrix.trace_sum,
    map_sum,Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro μ _
  have hp : (μ.hookDimension : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr μ.hookDimension_pos.ne'
  rw [Matrix.smul_mul,trace_smul,smul_eq_mul,μ.central_trace (Fintype.card_fin k),
    ← mul_assoc,div_mul_cancel₀ _ hp,μ.youngTrace_eigenvalues A hA,map_mul,
    eval₂Hom_C,Rat.coe_castHom,Complex.ofReal_mul,Complex.ofReal_ratCast]

theorem schur_coefficients_unique (ha : Fintype.card α = d) (a b : Shape d k → ℚ)
    (he : (∑ μ : Shape d k, C (a μ) * μ.schur α) =
          ∑ μ : Shape d k, C (b μ) * μ.schur α) : a = b := by
  let c := fun μ => ((a - b) μ : ℂ) / (μ.hookDimension : ℂ)
  let M := centralCombination (Fin k) α d k c
  have hz : M = 0 := by
    refine tensor_trace_separates M (centralCombination_slots c) (tensor_trace_complex M ?_)
    intro A hA
    have hh : (∑ μ : Shape d k, C ((a-b) μ) * μ.schur α) = 0 := by
      simp only [Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,he,sub_self]
    have ht := schur_combination_trace (a-b) A hA
    rw [hh,map_zero,Complex.ofReal_zero] at ht
    exact ht
  funext μ
  have h := centralCombination_mul (I := Fin k) (α := α) c μ
  change M * _ = _ at h
  rw [hz,Matrix.zero_mul,eq_comm,smul_eq_zero] at h
  have h1 := h.resolve_right (μ.central_ne (Fintype.card_fin k) ha)
  have hp : (μ.hookDimension : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr μ.hookDimension_pos.ne'
  exact sub_eq_zero.mp (Rat.cast_injective (α := ℂ) (by
    rw [Rat.cast_zero]
    exact (div_eq_zero_iff.mp h1).resolve_right hp))

theorem momentPolynomial_unique {m n k : ℕ} (a : MomentShape m n k → ℚ)
    (ha : momentPolynomial m n k = ∑ μ : MomentShape m n k,
      C (a μ) * μ.schur (LocalPair m n)) :
    a = schurCoefficient m n k :=
  schur_coefficients_unique (localPair_card m n) a _ ha.symm

end Vienna15
