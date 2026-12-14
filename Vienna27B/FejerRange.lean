module

public import Vienna27B.FejerKernel

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set Filter

namespace Vienna27B

variable {ι : Type*} [Fintype ι] {A : ℝ → Matrix ι ι ℂ}

def fejerField (N : ℕ) (A : ℝ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  fun i j => fejerScalar N (fun t => A t i j) x

omit [Fintype ι] in
theorem fejerField_poly (N : ℕ) (A : ℝ → Matrix ι ι ℂ) :
    MatrixArc (fejerField N A) 0 := fun _ _ => fejerScalar_poly _ _

def entryMean (A : ℝ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  fun i j => ∫ t, A t i j ∂unitArcMeasure

theorem form_integrable (h : ∀ i j, Integrable (fun t => A t i j) unitArcMeasure) (v : ι → ℂ) :
    Integrable (fun t => star v ⬝ᵥ A t *ᵥ v) unitArcMeasure := by
  simp only [mulVec, dotProduct]
  exact integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun j _ =>
    (h i j).mul_const (v j)).const_mul _

theorem form_entryMean (h : ∀ i j, Integrable (fun t => A t i j) unitArcMeasure) (v : ι → ℂ) :
    star v ⬝ᵥ entryMean A *ᵥ v = ∫ t, star v ⬝ᵥ A t *ᵥ v ∂unitArcMeasure := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ (fun i _ => (integrable_finsetSum _ fun j _ =>
    (h i j).mul_const (v j)).const_mul (star v i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_finsetSum _ (fun j _ => (h i j).mul_const (v j))]
  simp only [entryMean, integral_mul_const]

theorem form_entryMean_bound (h : ∀ i j, Integrable (fun t => A t i j) unitArcMeasure)
    {r : ℝ → ℝ} (hr : Integrable r unitArcMeasure) (hs : ∀ᵐ t ∂unitArcMeasure, StripRange (A t) (r t)) :
    StripRange (entryMean A) (∫ t, r t ∂unitArcMeasure) := by
  intro v
  rw [form_entryMean h v, show (∫ t, star v ⬝ᵥ A t *ᵥ v ∂unitArcMeasure).re =
    ∫ t, (star v ⬝ᵥ A t *ᵥ v).re ∂unitArcMeasure from (integral_re (form_integrable h v)).symm,
    ← integral_mul_const, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hr.mul_const _)
  filter_upwards [hs] with t ht
  rw [Real.norm_eq_abs]
  exact ht v

omit [Fintype ι] in
theorem fejerField_entryMean (ha : ArcL2 A) (hp : ∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0)
    (N : ℕ) (x : ℝ) :
    fejerField N A x = (((1/((N : ℝ)+1) : ℝ) : ℂ)) •
      entryMean (fun t => (fejerWeight N x t : ℂ) • A t) := by
  ext i j : 1
  have hh (m : ℤ) (hm : m ≤ 0) : arcFourierCoeff (fun t => A t i j) m = 0 :=
    congrArg (fun M : Matrix ι ι ℂ => M i j) (hp m hm)
  simp only [fejerField, fejerScalar_integral (ha i j) hh, entryMean, Matrix.smul_apply,
    smul_eq_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_natCast]

theorem fejerField_range (ha : ArcL2 A) (hp : ∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0)
    (hs : ∀ᵐ t ∂unitArcMeasure, StripRange (A t) 1) (N : ℕ) (x : ℝ) :
    StripRange (fejerField N A x) ((1/((N : ℝ)+1))*N) := by
  rw [fejerField_entryMean ha hp]
  refine StripRange.scale ?_ (by positivity)
  rw [← fejerWeight_integral N x]
  apply form_entryMean_bound _ (arc_integrable_of_continuous (fejerWeight_continuous N x))
  · filter_upwards [hs] with t ht
    simpa only [mul_one] using ht.scale (fejerWeight_nonneg N x t)
  · intro i j
    exact fejer_integrable (ha i j) N x

variable [DecidableEq ι]

theorem fejerField_mean (ha : ArcL2 A) (hp : ∀ m : ℤ, m ≤ 0 → arcFourierMatrix A m = 0)
    (hs : ∀ᵐ t ∂unitArcMeasure, StripRange (A t) 1) (N : ℕ) :
    (∫ t, spectralU (fejerField N A t) ∂unitArcMeasure) = Fintype.card ι * stripConstant := by
  have hl : 1/((N : ℝ)+1)*N < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
    linarith
  exact (fejerField_poly N A).spectral_mean (by positivity) hl (fejerField_range ha hp hs N)

end Vienna27B
