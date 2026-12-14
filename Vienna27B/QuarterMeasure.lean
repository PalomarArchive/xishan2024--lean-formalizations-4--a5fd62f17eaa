module

public import Vienna27B.FrobeniusLimit

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace Vienna27B

def quarterParam (k : Fin 4) (t : ℝ) : ℝ := (k.val + t)/4

def quarterInterval (k : Fin 4) : Set ℝ := Ioc (k.val/4 : ℝ) ((k.val+1)/4 : ℝ)

theorem quarterParam_embedding (k : Fin 4) : MeasurableEmbedding (quarterParam k) := by
  have he : quarterParam k = fun t : ℝ => (4:ℝ)⁻¹ * (k.val + t) := by
    ext t
    unfold quarterParam
    ring
  rw [he]
  exact ((Homeomorph.addLeft (k.val : ℝ)).trans
    (Homeomorph.mulLeft₀ (4:ℝ)⁻¹ (by norm_num))).measurableEmbedding

theorem quarter_preimage (k : Fin 4) :
    quarterParam k ⁻¹' quarterInterval k = Ioc (0 : ℝ) 1 := by
  ext t
  simp only [mem_preimage, quarterInterval, quarterParam, mem_Ioc]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

def quarterMeasure (k : Fin 4) : Measure ℝ :=
  (4:ℝ≥0∞)⁻¹ • Measure.map (quarterParam k) unitArcMeasure

theorem quarterMeasure_eq (k : Fin 4) :
    quarterMeasure k = volume.restrict (quarterInterval k) := by
  have he : quarterParam k = (fun t : ℝ => (4:ℝ)⁻¹ * t) ∘ (fun t : ℝ => k.val + t) := by
    ext t
    simp only [quarterParam, Function.comp_apply]
    ring
  have hmap : Measure.map (quarterParam k) volume = (4 : ℝ≥0∞) • (volume : Measure ℝ) := by
    rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), map_add_left_eq_self,
      Real.map_volume_mul_left (by norm_num)]
    norm_num
  unfold quarterMeasure unitArcMeasure
  rw [← quarter_preimage k, ← Measure.restrict_map (quarterParam_embedding k).measurable
    (show MeasurableSet (quarterInterval k) from measurableSet_Ioc), hmap, Measure.restrict_smul,
    smul_smul, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_smul]

theorem unitArcMeasure_quarters : unitArcMeasure = ∑ k, quarterMeasure k := by
  have ha {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
      volume.restrict (Ioc a b) + volume.restrict (Ioc b c) = volume.restrict (Ioc a c) := by
    rw [← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
      Ioc_union_Ioc_eq_Ioc hab hbc]
  rw [Fin.sum_univ_four]
  norm_num [quarterMeasure_eq, quarterInterval, unitArcMeasure]
  rw [ha (by norm_num) (by norm_num), ha (by norm_num) (by norm_num), ha (by norm_num) (by norm_num)]

theorem ae_of_quarters {p : ℝ → Prop} (h : ∀ k, ∀ᵐ t ∂unitArcMeasure, p (quarterParam k t)) :
    ∀ᵐ t ∂unitArcMeasure, p t := by
  have ha (k : Fin 4) : ∀ᵐ t ∂quarterMeasure k, p t := by
    have he : ∀ᵐ t ∂Measure.map (quarterParam k) unitArcMeasure, p t :=
      (quarterParam_embedding k).ae_map_iff.mpr (h k)
    rw [ae_iff] at he ⊢
    simp [quarterMeasure, Measure.smul_apply, he]
  rw [unitArcMeasure_quarters, Fin.sum_univ_four]
  exact ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr ⟨ae_add_measure_iff.mpr
    ⟨ha _,ha _⟩,ha _⟩,ha _⟩

variable {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}

theorem memLp_of_quarters {p : ℝ≥0∞}
    (h : ∀ k, MemLp (f ∘ quarterParam k) p unitArcMeasure) :
    MemLp f p unitArcMeasure := by
  have ha (k : Fin 4) : MemLp f p (quarterMeasure k) :=
    ((quarterParam_embedding k).memLp_map_measure_iff.mpr (h k)).smul_measure (by norm_num)
  rw [unitArcMeasure_quarters, Fin.sum_univ_four]
  exact (((ha _).add_measure (ha _)).add_measure (ha _)).add_measure (ha _)

theorem integrable_quarter_iff (k : Fin 4) :
    Integrable f (quarterMeasure k) ↔ Integrable (f ∘ quarterParam k) unitArcMeasure := by
  rw [quarterMeasure, integrable_smul_measure (by norm_num) (by norm_num),
    (quarterParam_embedding k).integrable_map_iff]

theorem integrable_quarters_iff :
    Integrable f unitArcMeasure ↔ ∀ k, Integrable (f ∘ quarterParam k) unitArcMeasure := by
  conv_lhs => rw [unitArcMeasure_quarters, integrable_finsetSum_measure]
  simp [integrable_quarter_iff]

theorem integral_quarters [NormedSpace ℝ E] (h : Integrable f unitArcMeasure) :
    (∫ t, f t ∂unitArcMeasure) =
    (4 : ℝ)⁻¹ • ∑ k, ∫ t, f (quarterParam k t) ∂unitArcMeasure := by
  have hi := h
  rw [unitArcMeasure_quarters, integrable_finsetSum_measure] at hi
  conv_lhs => rw [unitArcMeasure_quarters, integral_finsetSum_measure hi]
  simp only [quarterMeasure, integral_smul_measure, ENNReal.toReal_inv,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(quarterParam_embedding k).integral_map f]
  norm_num

end Vienna27B
