module

public import Vienna27B.AnalyticArc

@[expose] public section

noncomputable section

open Complex MeasureTheory Set Filter

namespace Vienna27B

/-- The nonnegative numerator of the Fejér kernel. -/
def fejerWeight (N : ℕ) (x t : ℝ) :=
  ‖∑ i : Fin N, arcCircleMode i.val x * arcCircleMode (-(i.val : ℤ)) t‖^2

theorem fejerWeight_nonneg (N : ℕ) (x t : ℝ) : 0 ≤ fejerWeight N x t := sq_nonneg _

theorem fejerWeight_continuous (N : ℕ) (x : ℝ) : Continuous (fejerWeight N x) := by
  unfold fejerWeight arcCircleMode phase
  fun_prop

theorem fejerWeight_expand (N : ℕ) (x t : ℝ) :
    (fejerWeight N x t : ℂ) =
      ∑ i : Fin N, ∑ j : Fin N, arcCircleMode ((j.val : ℤ)-i.val) x *
        arcCircleMode (-((j.val : ℤ)-i.val)) t := by
  rw [fejerWeight, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, star_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul, arcCircleMode_star, arcCircleMode_star, neg_neg, neg_sub, sub_eq_add_neg,
    sub_eq_add_neg, arcCircleMode_add, arcCircleMode_add]
  ring

theorem fejer_integrable {f : ℝ → ℂ} (hf : MemLp f 2 unitArcMeasure) (N : ℕ) (x : ℝ) :
    Integrable (fun t => (fejerWeight N x t : ℂ)*f t) unitArcMeasure := by
  have he : (fun t => (fejerWeight N x t : ℂ)*f t) =
      fun t => ∑ i : Fin N, ∑ j : Fin N, arcCircleMode ((j.val : ℤ)-i.val) x *
        (arcCircleMode (-((j.val : ℤ)-i.val)) t * f t) := by
    funext t
    simp only [fejerWeight_expand, Finset.sum_mul, mul_assoc]
  rw [he]
  exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
    (arcFourier_integrable hf _).const_mul _

theorem fejer_integral {f : ℝ → ℂ} (hf : MemLp f 2 unitArcMeasure) (N : ℕ) (x : ℝ) :
    (∫ t, (fejerWeight N x t : ℂ)*f t ∂unitArcMeasure) =
      ∑ i : Fin N, ∑ j : Fin N, arcCircleMode ((j.val : ℤ)-i.val) x *
        arcFourierCoeff f ((j.val : ℤ)-i.val) := by
  let g := fun (i j : Fin N) (t : ℝ) => arcCircleMode ((j.val : ℤ)-i.val) x *
    (arcCircleMode (-((j.val : ℤ)-i.val)) t * f t)
  have hi (i j : Fin N) : Integrable (g i j) unitArcMeasure :=
    (arcFourier_integrable hf _).const_mul _
  simp only [fejerWeight_expand, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [g, integral_const_mul, arcFourierCoeff]

theorem fejerWeight_integral (N : ℕ) (x : ℝ) :
    (∫ t, fejerWeight N x t ∂unitArcMeasure) = N := by
  have hf : MemLp (fun _ => (1 : ℂ)) 2 unitArcMeasure := memLp_const _
  have he := fejer_integral hf N x
  simp only [mul_one, arcFourierCoeff, arcCircleMode_integral, neg_eq_zero, sub_eq_zero,
    Int.ofNat_inj, Fin.val_inj, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, sub_self, arcCircleMode_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_complex_ofReal] at he
  exact_mod_cast he

theorem complex_increasing_pairs (N : ℕ) (f : ℕ → ℂ) :
    (∑ i : Fin N, ∑ j : Fin N, if i < j then f (j.val-i.val) else 0) =
      ∑ m ∈ Finset.Ico 1 N, ((N-m : ℕ) : ℂ)*f m := by
  apply Complex.ext
  · simpa only [Complex.re_sum, apply_ite Complex.re, zero_re, Complex.mul_re, natCast_re,
      natCast_im, zero_mul, sub_zero] using sum_increasing_pairs N (fun m => (f m).re)
  · simpa only [Complex.im_sum, apply_ite Complex.im, zero_im, Complex.mul_im, natCast_re,
      natCast_im, zero_mul, add_zero] using sum_increasing_pairs N (fun m => (f m).im)

def fejerWeightCoeff (N m : ℕ) : ℂ := ((N-m : ℕ) : ℂ)/(N+1)

def fejerScalar (N : ℕ) (f : ℝ → ℂ) (x : ℝ) :=
  ∑ m ∈ Finset.Ico 1 N, arcCircleMode m x * (fejerWeightCoeff N m * arcFourierCoeff f m)

theorem fejerScalar_poly (N : ℕ) (f : ℝ → ℂ) : PolyArc (fejerScalar N f) 0 := by
  have h (m : ℕ) (hm : m ∈ Finset.Ico 1 N) :
      PolyArc (fun x => arcCircleMode m x * (fejerWeightCoeff N m * arcFourierCoeff f m)) 0 := by
    simpa only [zero_mul] using (PolyArc.mode (m := m) (Finset.mem_Ico.mp hm).1).mul
      (PolyArc.const (fejerWeightCoeff N m * arcFourierCoeff f m))
  unfold fejerScalar
  simpa only [Finset.sum_const_zero] using (PolyArc.sum _ h)

theorem fejerScalar_integral {f : ℝ → ℂ} (hf : MemLp f 2 unitArcMeasure)
    (hp : ∀ m : ℤ, m ≤ 0 → arcFourierCoeff f m = 0) (N : ℕ) (x : ℝ) :
    fejerScalar N f x = (1/((N : ℂ)+1)) * ∫ t, (fejerWeight N x t : ℂ) * f t ∂unitArcMeasure := by
  let g := fun m : ℕ => arcCircleMode m x * arcFourierCoeff f m
  have he (i j : Fin N) :
      arcCircleMode ((j.val : ℤ)-i.val) x * arcFourierCoeff f ((j.val : ℤ)-i.val) =
      if i < j then g (j.val-i.val) else 0 := by
    by_cases hij : i < j
    · rw [ite_eq_left hij]
      unfold g
      rw [Int.ofNat_sub hij.le]
    · rw [ite_eq_right hij, hp _ (by omega), mul_zero]
  simp_rw [fejer_integral hf, he]
  rw [complex_increasing_pairs N g, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold g fejerWeightCoeff
  ring

end Vienna27B
