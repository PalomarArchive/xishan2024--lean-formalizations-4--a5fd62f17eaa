module

public import Vienna27B.CountLaw

@[expose] public section

noncomputable section

open Real Set MeasureTheory Finset

namespace Vienna27B.RationalCertificate

variable {r : ℕ} {a b z : ℝ}

/-- One of the r+1 boundaries is placed at zero. -/
def cutDensity (T : Fin r → ℝ) :=
  1 + (1/((r : ℝ)+1)) * ((∑ i, boundaryCurvature (T i)) + pairInteraction T)

theorem cutDensity_eq {T : Fin r → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) :
    cutDensity T = circularDensity (Fin.cons (α := fun _ => ℝ) 0 T) := by
  have hq (i : Fin r) : |0-T i| = T i := by
    rw [zero_sub, abs_neg, abs_of_nonneg (hT i).1]
  simp only [cutDensity, circularDensity, pairInteraction, upperPair, Nat.cast_add, Nat.cast_one,
    Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.succ_lt_succ_iff,
    Fin.succ_pos, not_lt_zero, ite_true, ite_false, hq, zero_add]

theorem cutDensity_nonneg {T : Fin r → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) :
    0 ≤ cutDensity T := by
  rw [cutDensity_eq hT]
  apply circularDensity_nonneg
  intro i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j
    simpa using hT j

theorem curvature_eval_integrable (i : Fin r) :
    Integrable (fun T => boundaryCurvature (T i)) (uniformBoundaries r) :=
  uniform_integrable (boundaryCurvature_continuous.comp (continuous_apply i).continuousOn
    (fun _ h => ⟨h.1 i, h.2 i⟩))

theorem cutDensity_integrable (r : ℕ) :
    Integrable (@cutDensity r) (uniformBoundaries r) :=
  (integrable_const _).add (((integrable_finsetSum _ (fun i _ =>
    curvature_eval_integrable i)).add (pairInteraction_integrable r)).const_mul _)

theorem cutDensity_mean (r : ℕ) :
    (∫ T, cutDensity T ∂uniformBoundaries r) = 1 := by
  have hi := integrable_finsetSum Finset.univ (fun i _ => curvature_eval_integrable (r := r) i)
  have he (i : Fin r) : (∫ T, boundaryCurvature (T i) ∂uniformBoundaries r) = 0 := by
    rw [integrate_eval i _ boundaryCurvature_continuous]
    simpa only [unitArcMeasure, intervalIntegral.integral_of_le zero_le_one]
      using boundaryCurvature_integral
  have hsum : Integrable (fun T : Fin r → ℝ => (∑ i, boundaryCurvature (T i)) +
      pairInteraction T) (uniformBoundaries r) := hi.add (pairInteraction_integrable r)
  unfold cutDensity
  rw [integral_add (integrable_const _) (hsum.const_mul _),
    integral_const_mul, integral_add hi (pairInteraction_integrable r),
    integral_finsetSum _ (fun i _ => curvature_eval_integrable i), pairInteraction_mean]
  simp [he]

def cutRow (a b : ℝ) := ∫ t in a..b, boundaryCurvature t

theorem cut_single_generating (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (r : ℕ) :
    (∫ T, countProduct a b z T * (∑ i, boundaryCurvature (T i)) ∂uniformBoundaries r) =
      cutRow a b * (r * (1-(b-a)+(b-a)*z)^(r-1)*(z-1)) := by
  have hi : Integrable boundaryCurvature unitArcMeasure :=
    boundaryCurvature_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hz : (∫ t, boundaryCurvature t ∂unitArcMeasure) = 0 := by
    simpa only [unitArcMeasure, intervalIntegral.integral_of_le zero_le_one]
      using boundaryCurvature_integral
  simp_rw [mul_sum]
  rw [integral_finsetSum _ (fun i _ => countProduct_integrable a b z (curvature_eval_integrable i))]
  simp_rw [fun i => countProduct_single ha hab hb z i boundaryCurvature boundaryCurvature_continuous,
    countWeight_integral ha hab hb z hi, hz, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold cutRow
  ring

theorem cut_pair_generating (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (hr : 1 ≤ r) :
    (∫ T, countProduct a b z T * pairInteraction T ∂uniformBoundaries r) =
      boundaryV (b-a) *
        ((r : ℝ)*(r-1)*(z-1)^2*(1-(b-a)+(b-a)*z)^(r-2)) := by
  rw [weighted_pair_mean ha hab hb, pairGeneratingContribution]
  have ht : r.choose 2 * 2 = r*(r-1) := by
    rw [Nat.choose_two_right]
    exact Nat.div_mul_cancel (Nat.even_mul_pred_self r).two_dvd
  have he : (r.choose 2 : ℝ)*2 = r*((r : ℝ)-1) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hr, Nat.cast_one] using
      (congrArg (fun n : ℕ => (n : ℝ)) ht)
  linear_combination boundaryV (b-a)*(z-1)^2*(1-(b-a)+(b-a)*z)^(r-2) * he

def cutKernel (r k : ℕ) (a b : ℝ) :=
  bernsteinKernel r k (b-a) + (1/((r : ℝ)+1)) *
    (cutRow a b * deriv (bernsteinKernel r k) (b-a) +
      boundaryV (b-a) * deriv (deriv (bernsteinKernel r k)) (b-a))

theorem cut_generating (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (hr : 1 ≤ r) :
    (∫ T, countProduct a b z T * cutDensity T ∂uniformBoundaries r) =
      ∑ k ∈ range (r+1), cutKernel r k a b * z^k := by
  let f (T : Fin r → ℝ) := countProduct a b z T
  let u (T : Fin r → ℝ) := ∑ i, boundaryCurvature (T i)
  have hi : Integrable f (uniformBoundaries r) := by
    simpa [f] using countProduct_integrable a b z
      (integrable_const (μ := uniformBoundaries r) (1 : ℝ))
  have hu : Integrable (fun T => f T * u T) (uniformBoundaries r) :=
    countProduct_integrable a b z (integrable_finsetSum _ fun i _ => curvature_eval_integrable i)
  have hv := countProduct_integrable a b z (pairInteraction_integrable r)
  have hs : Integrable (fun T => f T * u T + f T * pairInteraction T)
      (uniformBoundaries r) := hu.add hv
  have he (T : Fin r → ℝ) : countProduct a b z T * cutDensity T =
      f T + 1/((r : ℝ)+1)*(f T * u T + f T * pairInteraction T) := by
    unfold cutDensity f u
    ring
  have hp (k : ℕ) : cutKernel r k a b * z^k =
      bernsteinKernel r k (b-a)*z^k + 1/((r : ℝ)+1) *
        (cutRow a b * (deriv (bernsteinKernel r k) (b-a)*z^k) +
          boundaryV (b-a) * (deriv (deriv (bernsteinKernel r k)) (b-a)*z^k)) := by
    unfold cutKernel
    ring
  simp_rw [he,hp]
  rw [integral_add hi (hs.const_mul _), integral_const_mul, integral_add hu hv]
  unfold f u
  rw [countProduct_mean ha hab hb, cut_single_generating ha hab hb, cut_pair_generating ha hab hb _ hr,
    sum_add_distrib, bernstein_generating, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    first_generating, second_generating hr]

theorem cutCount_law (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hr : 1 ≤ r)
    {k : ℕ} (hk : k ≤ r) :
    (∫ T in countEvent a b r k, cutDensity T ∂uniformBoundaries r) = cutKernel r k a b := by
  refine coefficients_unique (d := r) (f := fun m =>
    ∫ T in countEvent a b r m, cutDensity T ∂uniformBoundaries r)
    (g := fun m => cutKernel r m a b) ?_ hk
  intro z
  rw [← integrate_count (cutDensity_integrable r) a b z]
  exact cut_generating ha hab hb z hr

end Vienna27B.RationalCertificate
