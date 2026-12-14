module

public import Vienna27B.ArcSections

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Finset

namespace Vienna27B.RationalCertificate

variable {r m : ℕ} {x : ℝ}

theorem arcCount_joint {α : Type*} [MeasurableSpace α] {a b : α → ℝ} {T : α → Fin r → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hT : Measurable T) :
    Measurable (fun p => arcCount (a p) (b p) (T p)) := by
  have he (p : α) : arcCount (a p) (b p) (T p) =
      ∑ i, if T p i ∈ Ioc (a p) (b p) then (1 : ℕ) else 0 := by simp [arcCount]
  simp_rw [he]
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_lt ha (hT.eval (a := i))).inter (measurableSet_le hT.eval hb)

theorem sectionMass_measurable (r m : ℕ) :
    Measurable (fun p : (Fin r → ℝ) × ℝ => sectionMass p.1 m p.2) := by
  let f := fun p : ((Fin r → ℝ) × ℝ) × ℝ =>
    if p.2 ∈ Ioc (0 : ℝ) (1-p.1.2) then
      if arcCount p.2 (p.2+p.1.2) p.1.1 = m then (1 : ℝ) else 0
    else 0
  have hf : Measurable f := by
    refine Measurable.ite ?_ (Measurable.ite ?_ measurable_const measurable_const) measurable_const
    · exact (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_const.sub measurable_fst.snd))
    · exact measurableSet_eq_fun (arcCount_joint measurable_snd
        (measurable_snd.add measurable_fst.snd) measurable_fst.fst) measurable_const
  have he : (fun p : (Fin r → ℝ) × ℝ => sectionMass p.1 m p.2) =
      (fun p => ∫ s : ℝ, f (p,s)) := by
    funext p
    rw [sectionMass, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    by_cases h : s ∈ Ioc (0 : ℝ) (1-p.2)
    · rw [indicator_of_mem h]
      exact (ite_eq_left h).symm
    · rw [indicator_of_notMem h]
      exact (ite_eq_right h).symm
  rw [he]
  exact (hf.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem sectionMass_mean (hr : 1 ≤ r) (hm : m ≤ r) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ T, cutDensity T * sectionMass T m x ∂uniformBoundaries r) =
      ((r : ℝ)+1-m)/(r+1) * countKernel (r+1) m x := by
  let g := fun (T : Fin r → ℝ) (s : ℝ) =>
    if arcCount s (s+x) T = m then (1 : ℝ) else 0
  have hg : Measurable (Function.uncurry g) :=
    Measurable.ite (measurableSet_eq_fun (arcCount_joint measurable_snd
      (measurable_snd.add measurable_const) measurable_fst) measurable_const)
      measurable_const measurable_const
  have hi : Integrable (Function.uncurry (fun T s => cutDensity T * g T s))
      ((uniformBoundaries r).prod (volume.restrict (Ioc 0 (1-x)))) := by
    apply ((cutDensity_integrable r).comp_fst _).mul_bdd (c := 1) hg.aestronglyMeasurable
    filter_upwards with p
    change ‖g p.1 p.2‖ ≤ 1
    unfold g
    split <;> simp
  rw [← cutCount_average hr hm hx, intervalIntegral.integral_of_le (sub_nonneg.mpr hx.2)]
  unfold sectionMass
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [← integral_indicator (countEvent_measurable _ _ _ _)]
  refine integral_congr_ae (Eventually.of_forall fun T => ?_)
  by_cases h : arcCount s (s+x) T = m
  · rw [indicator_of_mem (show T ∈ countEvent s (s+x) r m from h)]
    simp [g, h]
  · rw [indicator_of_notMem (show T ∉ countEvent s (s+x) r m from h)]
    simp [g, h]

theorem section_weight_integrable (hm : 1 ≤ m) (r : ℕ)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, min x (1-x) * ‖f x‖ ≤ C) :
    Integrable (Function.uncurry (fun T x => cutDensity T * (sectionMass T m x * f x)))
      ((uniformBoundaries r).prod (volume.restrict (Ioo 0 1))) := by
  have h := (cutDensity_integrable r).comp_fst (volume.restrict (Ioo (0 : ℝ) 1))
  apply h.mul_bdd (c := ((r : ℝ)+1)^2 * C)
    (((sectionMass_measurable r m).mul (hf.comp measurable_snd)).aestronglyMeasurable)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (uniformBoundaries_mem r),
    Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioo (a := (0 : ℝ)) (b := 1)))] with p hT hx
  change ‖sectionMass p.1 m p.2 * f p.2‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_right (sectionMass_bound hT hx hm) (norm_nonneg _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hC _ hx) (sq_nonneg _))

theorem section_weight_mean (hr : 1 ≤ r) (hm : 1 ≤ m) (hm' : m ≤ r)
    {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x ∈ Ioo (0 : ℝ) 1, min x (1-x) * ‖f x‖ ≤ C) :
    (∫ T, cutDensity T * (∫ x in Ioo (0 : ℝ) 1, sectionMass T m x * f x) ∂uniformBoundaries r) =
      ((r : ℝ)+1-m)/(r+1) * ∫ x in Ioo (0 : ℝ) 1, f x * countKernel (r+1) m x := by
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap (section_weight_integrable hm r hf hC)]
  refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  simp_rw [← mul_assoc, integral_mul_const, sectionMass_mean hr hm' (Ioo_subset_Icc_self hx)]
  ring

end Vienna27B.RationalCertificate
