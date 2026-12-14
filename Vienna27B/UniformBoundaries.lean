module

public import Vienna27B.ArcMoments
public import Vienna27B.PartitionEnergy
public import Mathlib.MeasureTheory.Integral.Pi

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory

namespace Vienna27B.RationalCertificate

instance : IsProbabilityMeasure unitArcMeasure := ⟨by simp [unitArcMeasure, volume_Ioc]⟩

def uniformBoundaries (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ => unitArcMeasure)

instance (d : ℕ) : IsProbabilityMeasure (uniformBoundaries d) := by
  unfold uniformBoundaries
  infer_instance

variable {d : ℕ}

theorem unitArc_mem : ∀ᵐ x ∂unitArcMeasure, x ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
  exact ⟨hx.1.le, hx.2⟩

theorem uniformBoundaries_mem (d : ℕ) :
    ∀ᵐ T ∂uniformBoundaries d, ∀ i, T i ∈ Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (α := fun _ : Fin d => ℝ)
    (fun _ => unitArcMeasure) i).quasiMeasurePreserving.ae unitArc_mem

theorem uniform_integrable {f : (Fin d → ℝ) → ℝ} (h : ContinuousOn f (Icc 0 1)) :
    Integrable f (uniformBoundaries d) := by
  have hm : ∀ᵐ T ∂uniformBoundaries d, T ∈ Icc 0 1 := by
    filter_upwards [uniformBoundaries_mem d] with T hT
    exact ⟨fun i => (hT i).1, fun i => (hT i).2⟩
  have hi := h.integrableOn_compact (μ := uniformBoundaries d) isCompact_Icc
  rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem hm] at hi

theorem integrate_coordinate (i : Fin (d+1)) (f : (Fin (d+1) → ℝ) → ℝ)
    (hf : Integrable f (uniformBoundaries (d+1))) :
    (∫ T, f T ∂uniformBoundaries (d+1)) =
      ∫ t, ∫ U, f (i.insertNth (α := fun _ => ℝ) t U) ∂uniformBoundaries d ∂unitArcMeasure := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℝ) i
  have he : MeasurePreserving e.symm (unitArcMeasure.prod (uniformBoundaries d))
      (uniformBoundaries (d+1)) :=
    (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => unitArcMeasure) i).symm
  have hi := (he.integrable_comp hf.aestronglyMeasurable).mpr hf
  rw [← he.integral_comp' f]
  exact integral_prod _ hi

theorem pair_kernel_continuous (i j : Fin d) :
    ContinuousOn (fun T : Fin d → ℝ => boundaryCurvature |T i - T j|) (Icc 0 1) := by
  refine boundaryCurvature_continuous.comp (by fun_prop) ?_
  intro T hT
  have ht (k : Fin d) : T k ∈ Icc (0 : ℝ) 1 := ⟨hT.1 k,hT.2 k⟩
  exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(ht i).1,(ht j).2],
    by linarith [(ht i).2,(ht j).1]⟩⟩

theorem integrate_eval (i : Fin d) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0 : ℝ) 1)) :
    (∫ T, f (T i) ∂uniformBoundaries d) = ∫ t, f t ∂unitArcMeasure := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    have hc : ContinuousOn (fun T : Fin (d+1) → ℝ => f (T i)) (Icc 0 1) :=
      hf.comp (continuous_apply i).continuousOn (fun T hT => ⟨hT.1 i,hT.2 i⟩)
    rw [integrate_coordinate i _ (uniform_integrable hc)]
    simp

theorem pair_kernel_mean {i j : Fin d} (hij : i ≠ j) :
    (∫ T, boundaryCurvature |T i - T j| ∂uniformBoundaries d) = 0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ d =>
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
    rw [integrate_coordinate i _ (uniform_integrable (pair_kernel_continuous i (i.succAbove k)))]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [unitArc_mem] with s hs
    simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    rw [integrate_eval k (fun t => boundaryCurvature |s-t|) (arcInteraction_continuous le_rfl le_rfl hs)]
    simpa only [unitArcMeasure, Pi.zero_apply, intervalIntegral.integral_of_le zero_le_one] using arcInteraction_zero hs

def pairInteraction (T : Fin d → ℝ) :=
  upperPair fun i j => boundaryCurvature |T i - T j|

theorem pairInteraction_integrable (d : ℕ) :
    Integrable (@pairInteraction d) (uniformBoundaries d) := by
  unfold pairInteraction upperPair
  apply integrable_finsetSum
  intro i _
  apply integrable_finsetSum
  intro j _
  by_cases h : i < j
  · simp only [h, ite_true]
    exact uniform_integrable (pair_kernel_continuous i j)
  · simp [h]

theorem pairInteraction_mean (d : ℕ) :
    (∫ T, pairInteraction T ∂uniformBoundaries d) = 0 := by
  let f (i j : Fin d) (T : Fin d → ℝ) :=
    if i < j then boundaryCurvature |T i - T j| else 0
  have hi (i j : Fin d) : Integrable (f i j) (uniformBoundaries d) := by
    by_cases h : i < j
    · simp only [f, h, ite_true]
      exact uniform_integrable (pair_kernel_continuous i j)
    · simp [f,h]
  have he (i j : Fin d) : (∫ T, f i j T ∂uniformBoundaries d) = 0 := by
    by_cases h : i < j
    · simpa [f,h] using pair_kernel_mean h.ne
    · simp [f,h]
  change (∫ T, ∑ i, ∑ j, f i j T ∂uniformBoundaries d) = 0
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hi _ j), he]
  simp

theorem circularDensity_mean (d : ℕ) :
    (∫ T, circularDensity T ∂uniformBoundaries d) = 1 := by
  change (∫ T, 1 + 1/(d : ℝ) * pairInteraction T ∂uniformBoundaries d) = 1
  rw [integral_add (integrable_const _) ((pairInteraction_integrable d).const_mul _),
    integral_const_mul, pairInteraction_mean]
  simp

end Vienna27B.RationalCertificate
