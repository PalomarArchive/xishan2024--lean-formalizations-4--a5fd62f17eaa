module

public import Vienna27B.UniformBoundaries

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory

namespace Vienna27B.RationalCertificate

variable {d : ℕ} {a b z s : ℝ}

def countWeight (a b z t : ℝ) := if t ∈ Ioc a b then z else 1

def countProduct (a b z : ℝ) (T : Fin d → ℝ) := ∏ i, countWeight a b z (T i)

def arcCount (a b : ℝ) (T : Fin d → ℝ) := (Finset.univ.filter fun i => T i ∈ Ioc a b).card

theorem countProduct_eq (a b z : ℝ) (T : Fin d → ℝ) :
    countProduct a b z T = z^(arcCount a b T) := by
  rw [countProduct, arcCount, ← Finset.prod_const, Finset.prod_filter]
  rfl

theorem countWeight_measurable (a b z : ℝ) : Measurable (countWeight a b z) :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem countWeight_bound (a b z t : ℝ) : ‖countWeight a b z t‖ ≤ max ‖z‖ 1 := by
  unfold countWeight
  split <;> simp

theorem countProduct_measurable (a b z : ℝ) :
    Measurable (fun T : Fin d → ℝ => countProduct a b z T) := by
  unfold countProduct
  exact Finset.measurable_fun_prod _ fun i _ =>
    (countWeight_measurable a b z).comp (measurable_pi_apply i)

theorem countProduct_bound (a b z : ℝ) (T : Fin d → ℝ) :
    ‖countProduct a b z T‖ ≤ (max ‖z‖ 1)^d := by
  rw [countProduct, norm_prod]
  simpa using Finset.prod_le_prod₀ (s := Finset.univ)
    (f := fun i => ‖countWeight a b z (T i)‖) (g := fun _ => max ‖z‖ 1)
    (fun _ _ => norm_nonneg _) (fun i _ => countWeight_bound a b z (T i))

theorem countProduct_integrable (a b z : ℝ) {g : (Fin d → ℝ) → ℝ}
    (hg : Integrable g (uniformBoundaries d)) :
    Integrable (fun T => countProduct a b z T * g T) (uniformBoundaries d) :=
  hg.bdd_mul (countProduct_measurable a b z).aestronglyMeasurable
    (.of_forall (countProduct_bound a b z))

theorem countWeight_integral (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (z : ℝ) {g : ℝ → ℝ} (hg : Integrable g unitArcMeasure) :
    (∫ t, countWeight a b z t * g t ∂unitArcMeasure) =
      (∫ t, g t ∂unitArcMeasure) + (z-1)*(∫ t in a..b, g t) := by
  have he (t : ℝ) : countWeight a b z t * g t = g t + (z-1)*(Ioc a b).indicator g t := by
    by_cases h : t ∈ Ioc a b
    · rw [countWeight, ite_eq_left h, indicator_of_mem h]; ring
    · simp [h,countWeight]
  simp_rw [he]
  rw [integral_add hg ((hg.indicator measurableSet_Ioc).const_mul _), integral_const_mul,
    integral_indicator measurableSet_Ioc, unitArcMeasure,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc ha hb), intervalIntegral.integral_of_le hab]

theorem countWeight_mean (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) :
    (∫ t, countWeight a b z t ∂unitArcMeasure) = 1-(b-a)+(b-a)*z := by
  have h := countWeight_integral ha hab hb z (integrable_const (1 : ℝ))
  simp only [mul_one, intervalIntegral.integral_const, smul_eq_mul, integral_const,
    probReal_univ] at h
  rw [h]
  ring

theorem countProduct_mean (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) (d : ℕ) :
    (∫ T, countProduct a b z T ∂uniformBoundaries d) = (1-(b-a)+(b-a)*z)^d := by
  unfold uniformBoundaries countProduct
  rw [integral_fintype_prod_eq_pow, Fintype.card_fin, countWeight_mean ha hab hb]

def interaction (s t : ℝ) := boundaryCurvature |s-t|

theorem interaction_integrable :
    Integrable (Function.uncurry interaction) (unitArcMeasure.prod unitArcMeasure) := by
  have hc : ContinuousOn (Function.uncurry interaction) (Icc (0 : ℝ × ℝ) 1) := by
    refine boundaryCurvature_continuous.comp (f := fun p : ℝ × ℝ => |p.1-p.2|) (by fun_prop) ?_
    intro p hp
    have ha : p.1 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.1, hp.2.1⟩
    have hb : p.2 ∈ Icc (0 : ℝ) 1 := ⟨hp.1.2, hp.2.2⟩
    exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [ha.1,hb.2], by linarith [ha.2,hb.1]⟩⟩
  have hm : ∀ᵐ p ∂unitArcMeasure.prod unitArcMeasure, p ∈ Icc (0 : ℝ × ℝ) 1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae unitArc_mem,
      Measure.quasiMeasurePreserving_snd.ae unitArc_mem] with p hp hq
    exact ⟨⟨hp.1,hq.1⟩,⟨hp.2,hq.2⟩⟩
  have hi := hc.integrableOn_compact (μ := unitArcMeasure.prod unitArcMeasure) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem weight_pair_mean (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ) :
    (∫ s, countWeight a b z s * (∫ t, countWeight a b z t * interaction s t
      ∂unitArcMeasure) ∂unitArcMeasure) = 2*boundaryV (b-a)*(z-1)^2 := by
  let W := countWeight a b z
  let G (s : ℝ) := ∫ t, W t * interaction s t ∂unitArcMeasure
  have hi : Integrable (Function.uncurry (fun s t => W t * interaction s t))
      (unitArcMeasure.prod unitArcMeasure) :=
    interaction_integrable.bdd_mul
      ((countWeight_measurable a b z).comp measurable_snd).aestronglyMeasurable
      (.of_forall fun p => countWeight_bound a b z p.2)
  have hg : Integrable G unitArcMeasure := hi.integral_prod_left
  have hzero : (∫ s, G s ∂unitArcMeasure) = 0 := by
    unfold G
    rw [integral_integral_swap hi]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [unitArc_mem] with t ht
    have hz : (∫ s, interaction s t ∂unitArcMeasure) = 0 := by
      simp_rw [interaction, abs_sub_comm _ t]
      simpa only [unitArcMeasure, intervalIntegral.integral_of_le zero_le_one]
        using arcInteraction_zero ht
    rw [integral_const_mul, hz, mul_zero, Pi.zero_apply]
  have harc : (∫ s in a..b, G s) = (z-1)*(2*boundaryV (b-a)) := by
    rw [← arcInteraction_square ha hab hb, ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro s hs
    have hu : s ∈ Icc (0 : ℝ) 1 := ⟨ha.trans hs.1, hs.2.trans hb⟩
    have hf : Integrable (interaction s) unitArcMeasure :=
      (arcInteraction_continuous le_rfl le_rfl hu).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hz : (∫ t, interaction s t ∂unitArcMeasure) = 0 := by
      simpa only [interaction, unitArcMeasure, intervalIntegral.integral_of_le zero_le_one]
        using arcInteraction_zero hu
    change (∫ t, countWeight a b z t * interaction s t ∂unitArcMeasure) =
      (z-1)*(∫ t in a..b, interaction s t)
    rw [countWeight_integral ha hab hb z hf, hz, zero_add]
  change (∫ s, countWeight a b z s * G s ∂unitArcMeasure) = _
  rw [countWeight_integral ha hab hb z hg, hzero, harc]
  ring

theorem countProduct_insert (a b z : ℝ) (i : Fin (d+1)) (s : ℝ) (U : Fin d → ℝ) :
    countProduct a b z (i.insertNth (α := fun _ => ℝ) s U) =
      countWeight a b z s * countProduct a b z U := by
  rw [countProduct, Fin.prod_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, countProduct]

theorem countProduct_single (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ)
    (i : Fin d) (g : ℝ → ℝ) (hg : ContinuousOn g (Icc (0 : ℝ) 1)) :
    (∫ T, countProduct a b z T * g (T i) ∂uniformBoundaries d) =
      (∫ t, countWeight a b z t * g t ∂unitArcMeasure) * (1-(b-a)+(b-a)*z)^(d-1) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hc : ContinuousOn (fun T : Fin (d+1) → ℝ => g (T i)) (Icc 0 1) :=
      hg.comp (continuous_apply i).continuousOn (fun T hT => ⟨hT.1 i,hT.2 i⟩)
    rw [integrate_coordinate i _ (countProduct_integrable a b z (uniform_integrable hc))]
    simp only [countProduct_insert, Fin.insertNth_apply_same, integral_mul_const, integral_const_mul,
      countProduct_mean ha hab hb, Nat.add_sub_cancel]
    simp_rw [mul_right_comm _ ((1-(b-a)+(b-a)*z)^d), integral_mul_const]

theorem countProduct_pair (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (z : ℝ)
    {i j : Fin d} (hij : i ≠ j) :
    (∫ T, countProduct a b z T * interaction (T i) (T j) ∂uniformBoundaries d) =
      2*boundaryV (b-a)*(z-1)^2*(1-(b-a)+(b-a)*z)^(d-2) := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [integrate_coordinate i _ (countProduct_integrable a b z
      (g := fun T => interaction (T i) (T (i.succAbove k)))
      (uniform_integrable (pair_kernel_continuous i (i.succAbove k)))),
      ← weight_pair_mean ha hab hb z, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [unitArc_mem] with s hs
    simp only [countProduct_insert, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove,
      mul_assoc, integral_const_mul]
    rw [countProduct_single ha hab hb z k (interaction s)
      (arcInteraction_continuous le_rfl le_rfl hs), show d+1-2=d-1 by omega]

end Vienna27B.RationalCertificate
