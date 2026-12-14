module

public import Vienna27B.Catalan
public import Vienna27B.ActualFourier
public import Mathlib.Analysis.Normed.Group.Tannery

@[expose] public section

noncomputable section

open Real Filter Set MeasureTheory
open scoped BigOperators Topology

namespace Vienna27B

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {n d : ℕ}

/-- Frobenius energy at the negative mode -(m+1). -/
def negativePower (F : ℝ → Matrix ι κ ℂ) (m : ℕ) : ℝ :=
  frobeniusSq (arcFourierMatrix F (-((m+1 : ℕ) : ℤ)))

def negativeEnergy (F : ℝ → Matrix ι κ ℂ) : ℝ := ∑' m, negativePower F m

theorem negativePower_eq (F : ℝ → Matrix ι κ ℂ) (m : ℕ) :
    (negativePower F m : ℂ) =
      ∑ i, ∑ j, star (negativeFourierCoefficient unitArcMeasure (fun x => F x i j) m) *
        negativeFourierCoefficient unitArcMeasure (fun x => F x i j) m := by
  have he (f : ℝ → ℂ) : arcFourierCoeff f (-((m+1 : ℕ) : ℤ)) =
      negativeFourierCoefficient unitArcMeasure f m := by
    simp only [arcFourierCoeff, arcCircleMode, neg_neg, Int.cast_natCast, negativeFourierCoefficient]
  simp only [negativePower, frobeniusSq, arcFourierMatrix, he, Complex.star_def,
    Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]

theorem negativePower_summable (F : ℝ → Matrix ι κ ℂ)
    (h : ∀ i j, MemLp (fun x => F x i j) 2 unitArcMeasure) :
    Summable (negativePower F) :=
  (arcFourierMatrix_parseval F h).summable.comp_injective (i := fun m : ℕ => -((m+1 : ℕ) : ℤ))
    (by intro i j hij; dsimp at hij; omega)

theorem negativeEnergy_reference (P : Strategy n d) (j : Fin d) :
    negativeEnergy (steppedReferenceField P j) = 4*n*negativeRate := by
  apply HasSum.tsum_eq
  apply (negativeRate_hasSum.mul_left (4*n : ℝ)).congr_fun
  intro m
  apply Complex.ofReal_injective
  rw [negativePower_eq, negativeFrobeniusCoefficient_steppedReference]
  push_cast
  rfl

theorem matrixAbelEnergy_eq (F : ℝ → Matrix ι κ ℂ) (r : ℝ) :
    matrixAbelEnergy unitArcMeasure F r = ((∑' m : ℕ, r^(m+1) * negativePower F m : ℝ) : ℂ) := by
  simp only [matrixAbelEnergy, Complex.ofReal_tsum, Complex.ofReal_mul, Complex.ofReal_pow,
    negativePower_eq]

theorem matrixAbelEnergy_limit (F : ℝ → Matrix ι κ ℂ)
    (h : ∀ i j, MemLp (fun x => F x i j) 2 unitArcMeasure) :
    Tendsto (matrixAbelEnergy unitArcMeasure F) (𝓝[Iio 1] 1) (𝓝 (negativeEnergy F : ℂ)) := by
  have he : Tendsto (fun r : ℝ => ∑' m : ℕ, r^(m+1)*negativePower F m)
      (𝓝[Iio 1] 1) (𝓝 (negativeEnergy F)) := by
    unfold negativeEnergy
    apply tendsto_tsum_of_dominated_convergence (f := fun r m => r^(m+1)*negativePower F m)
      (negativePower_summable F h).norm
    · intro m
      have ht : Continuous (fun r : ℝ => r^(m+1)*negativePower F m) := by fun_prop
      simpa using (ht.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with r hr h₀
      intro m
      rw [norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (show 0 < r from h₀)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (show 0 < r from h₀).le (show r < 1 from hr).le)
  simp_rw [show matrixAbelEnergy unitArcMeasure F =
    fun r => ((∑' m : ℕ, r^(m+1)*negativePower F m : ℝ) : ℂ) from funext (matrixAbelEnergy_eq F)]
  exact (Complex.continuous_ofReal.tendsto _).comp he

/-- The ordered pair integrals defining K on a particular partition. -/
def partitionLoss (A : OrderedArcs d) (P : Strategy n d) : ℝ :=
  ∑ i : Fin d, ∑ j ∈ Finset.Ioi i, ∫ x in Ioo (0 : ℝ) 1,
    rectangleSectionLength (A.lower i) (A.upper i) (A.lower j) (A.upper j) x *
      (((cos (π*x/2))⁻¹ * (1-(normalizedCorrelation P i j).re) +
        (cos (π*(1-x)/2))⁻¹ * (normalizedCorrelation P i j).im)/2)

theorem negativeEnergy_partition [NeZero d] (hn : 0 < n) (A : OrderedArcs d)
    (P : Strategy n d) :
    negativeEnergy (steppedTransportField A P) / (4*n) - negativeRate = partitionLoss A P := by
  have hu := matrixAbelEnergy_limit (steppedTransportField A P)
    (fun i j => steppedTransportField_entry_memLp A P i j 2)
  have hv := matrixAbelEnergy_limit (steppedReferenceField P 0)
    (fun i j => steppedReferenceField_entry_memLp P 0 i j 2)
  have ht := (Complex.continuous_re.tendsto _).comp ((hu.sub hv).div_const (4*n : ℂ))
  have he := tendsto_nhds_unique ht (tendsto_matrixAbelEnergy_partition_real hn A P 0)
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : ((negativeEnergy (steppedTransportField A P) / (4*n) - negativeRate : ℝ) : ℂ) =
      ((negativeEnergy (steppedTransportField A P) : ℂ) -
        (negativeEnergy (steppedReferenceField P 0) : ℂ)) / (4*n) := by
    rw [negativeEnergy_reference, ← Complex.ofReal_natCast, ← Complex.ofReal_ofNat (n := 4)]
    norm_cast
    push_cast
    field_simp
  rw [← hk, Complex.ofReal_re] at he
  exact he

theorem partitionLoss_nonneg_iff [NeZero d] (hn : 0 < n) (A : OrderedArcs d)
    (P : Strategy n d) :
    0 ≤ partitionLoss A P ↔ 4*n*negativeRate ≤ negativeEnergy (steppedTransportField A P) := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← negativeEnergy_partition hn, sub_nonneg, le_div_iff₀ (by positivity), mul_comm]

end Vienna27B
