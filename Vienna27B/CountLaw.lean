module

public import Vienna27B.ArcGenerating
public import Vienna27B.CountPolynomial
public import Vienna27B.BoundaryDensity

@[expose] public section

noncomputable section

open Finset MeasureTheory Set Real

namespace Vienna27B.RationalCertificate

variable {d : ℕ} {a b z : ℝ}

theorem upperPair_constant (d : ℕ) (x : ℝ) :
    upperPair (fun _ _ : Fin d => x) = (d.choose 2 : ℝ)*x := by
  have h := sum_pair_split (fun i j : Fin d => x - if i = j then x else 0)
    (by intro i j; by_cases he : i = j <;> simp [he,Ne.symm]) (by intro i; simp)
  have he (i j : Fin d) :
      (if i < j then x - if i = j then x else 0 else 0) = if i < j then x else 0 := by
    split
    next h => simp [h.ne]
    next => rfl
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    sum_ite_eq, Finset.mem_univ, ite_true] at h
  have hc : (d.choose 2 : ℝ)*2 = d*((d : ℝ)-1) := by
    have ht : d.choose 2 * 2 = d*(d-1) := by
      rw [Nat.choose_two_right]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self d).two_dvd
    by_cases hd : 1 ≤ d
    · exact_mod_cast (by
        simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hd, Nat.cast_one] using
          (congrArg (fun n : ℕ => (n : ℝ)) ht) : (d.choose 2 : ℝ)*2 = d*((d : ℝ)-1))
    · have : d = 0 := by omega
      simp [this]
  simp only [upperPair]
  linarith [congrArg (fun a => a*x) hc]

theorem weighted_pair_mean (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (d : ℕ) :
    (∫ T, countProduct a b z T * pairInteraction T ∂uniformBoundaries d) =
      (d.choose 2 : ℝ) * pairGeneratingContribution (boundaryV (b-a)) z (b-a) d := by
  let f (i j : Fin d) (T : Fin d → ℝ) :=
    countProduct a b z T * (if i < j then interaction (T i) (T j) else 0)
  have hi (i j : Fin d) : Integrable (f i j) (uniformBoundaries d) := by
    apply countProduct_integrable
    by_cases h : i < j
    · simp only [h, ite_true]
      exact uniform_integrable (pair_kernel_continuous i j)
    · simp [h]
  have he (i j : Fin d) : (∫ T, f i j T ∂uniformBoundaries d) =
      if i < j then pairGeneratingContribution (boundaryV (b-a)) z (b-a) d else 0 := by
    by_cases h : i < j
    · simp only [f,h,ite_true]
      exact countProduct_pair ha hab hb z h.ne
    · simp [f,h]
  have hs (T : Fin d → ℝ) :
      countProduct a b z T * pairInteraction T = ∑ i, ∑ j, f i j T := by
    simp only [f,interaction,pairInteraction,upperPair,mul_sum]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  exact upperPair_constant d _

theorem density_integrable (d : ℕ) :
    Integrable (@circularDensity d) (uniformBoundaries d) :=
  (integrable_const _).add ((pairInteraction_integrable d).const_mul _)

theorem density_generating (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (hd : 2 ≤ d) :
    (∫ T, countProduct a b z T * circularDensity T ∂uniformBoundaries d) =
      ∑ k ∈ range (d+1), countKernel d k (b-a) * z^k := by
  have he (T : Fin d → ℝ) : countProduct a b z T * circularDensity T =
      countProduct a b z T + 1/(d : ℝ) * (countProduct a b z T * pairInteraction T) := by
    rw [circularDensity, pairInteraction]
    ring
  have hi : Integrable (fun T : Fin d → ℝ => countProduct a b z T) (uniformBoundaries d) := by
    simpa using countProduct_integrable a b z
      (integrable_const (μ := uniformBoundaries d) (1 : ℝ))
  simp_rw [he]
  rw [integral_add hi ((countProduct_integrable a b z (pairInteraction_integrable d)).const_mul _),
    countProduct_mean ha hab hb, integral_const_mul, weighted_pair_mean ha hab hb,
    countKernel_generating hd, ← mul_assoc, one_div, inv_mul_eq_div,
    boundary_pair_generating_factor hd]

theorem arcCount_le (a b : ℝ) (T : Fin d → ℝ) : arcCount a b T ≤ d := by
  simpa [arcCount] using Finset.card_filter_le Finset.univ (fun i => T i ∈ Ioc a b)

theorem arcCount_measurable (a b : ℝ) (d : ℕ) :
    Measurable (fun T : Fin d → ℝ => arcCount a b T) := by
  have he (T : Fin d → ℝ) :
      arcCount a b T = ∑ i, if T i ∈ Ioc a b then (1 : ℕ) else 0 := by
    simp [arcCount]
  simp_rw [he]
  exact Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite ((measurable_pi_apply i) measurableSet_Ioc) measurable_const measurable_const

def countEvent (a b : ℝ) (d m : ℕ) := {T : Fin d → ℝ | arcCount a b T = m}

theorem countEvent_measurable (a b : ℝ) (d m : ℕ) : MeasurableSet (countEvent a b d m) :=
  measurableSet_eq_fun (arcCount_measurable a b d) measurable_const

theorem integrate_count {g : (Fin d → ℝ) → ℝ} (hg : Integrable g (uniformBoundaries d))
    (a b z : ℝ) :
    (∫ T, countProduct a b z T * g T ∂uniformBoundaries d) =
      ∑ m ∈ range (d+1), (∫ T in countEvent a b d m, g T ∂uniformBoundaries d) * z^m := by
  let f (m : ℕ) (T : Fin d → ℝ) := (countEvent a b d m).indicator g T * z^m
  have he (T : Fin d → ℝ) : countProduct a b z T * g T = ∑ m ∈ range (d+1), f m T := by
    have ht : arcCount a b T ∈ range (d+1) := mem_range.mpr (Nat.lt_succ_of_le (arcCount_le _ _ _))
    rw [countProduct_eq, sum_eq_single_of_mem (arcCount a b T) ht]
    · unfold f
      rw [indicator_of_mem (show T ∈ countEvent a b d (arcCount a b T) from rfl), mul_comm]
    · intro m _ hm
      simp [f, indicator_of_notMem (show T ∉ countEvent a b d m from Ne.symm hm)]
  have hi (m : ℕ) : Integrable (f m) (uniformBoundaries d) :=
    (hg.indicator (countEvent_measurable _ _ _ _)).mul_const _
  simp_rw [he]
  rw [integral_finsetSum _ (fun m _ => hi m)]
  exact sum_congr rfl fun m _ => by
    unfold f
    rw [integral_mul_const, integral_indicator (countEvent_measurable _ _ _ _)]

/-- The count probability under the corrected density for a fixed arc (a,b]. -/
theorem arcCount_law (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hd : 2 ≤ d)
    {m : ℕ} (hm : m ≤ d) :
    (∫ T in countEvent a b d m, circularDensity T ∂uniformBoundaries d) =
      countKernel d m (b-a) := by
  refine coefficients_unique (d := d) (f := fun k =>
    ∫ T in countEvent a b d k, circularDensity T ∂uniformBoundaries d)
    (g := fun k => countKernel d k (b-a)) ?_ hm
  intro z
  rw [← integrate_count (density_integrable d) a b z]
  exact density_generating ha hab hb z hd

theorem countKernel_nonneg (hd : 2 ≤ d) {m : ℕ} (hm : m ≤ d) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 ≤ countKernel d m x := by
  let : NeZero d := ⟨by omega⟩
  have h := arcCount_law le_rfl hx.1 hx.2 hd hm
  rw [sub_zero] at h
  rw [← h]
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae (uniformBoundaries_mem d)] with T hT
  exact circularDensity_nonneg hT

end Vienna27B.RationalCertificate
