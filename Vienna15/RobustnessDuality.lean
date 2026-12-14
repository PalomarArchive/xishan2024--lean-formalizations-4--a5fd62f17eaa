module

public import Vienna15.PositiveWitness

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder Pointwise Matrix.Norms.Elementwise
namespace Vienna15
variable {m n : ℕ}

def ProductBound (X : PairOperator m n) (c : ℝ) : Prop :=
  ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
    traceFunctional X (pureProductProjector a b) ≤ c

def SeparableMajorant (ρ : PairOperator m n) (t : ℝ) : Prop :=
  ∃ σ ∈ separableStates m n, (t • σ - ρ).PosSemidef

theorem psd_trace_nonneg {X Y : PairOperator m n} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ traceFunctional X Y := by
  obtain ⟨Z,hz,rfl⟩ := psd_exists_hermitian_square X hx
  have h := (hy.conjTranspose_mul_mul_same Z).trace_nonneg
  rw [hz, trace_mul_cycle] at h
  exact (Complex.nonneg_iff.mp h).1

theorem psd_cone_closed (m n : ℕ) : IsClosed {X : PairOperator m n | X.PosSemidef} := by
  simp only [posSemidef_iff_dotProduct_mulVec, ofPred_and, ofPred_forall]
  apply IsClosed.inter
  · exact isClosed_eq continuous_id.matrix_conjTranspose continuous_id
  apply isClosed_iInter
  intro v
  have hc : Continuous (fun X : PairOperator m n => star v ⬝ᵥ X *ᵥ v) :=
    continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)
  simp only [Complex.nonneg_iff, ofPred_and]
  exact (isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
    (isClosed_eq continuous_const (Complex.continuous_im.comp hc))

theorem psd_cone_convex (m n : ℕ) : Convex ℝ {X : PairOperator m n | X.PosSemidef} := by
  intro X hX Y hY a b ha hb _
  exact (PosSemidef.smul hX ha).add (PosSemidef.smul hY hb)

theorem separator_positive (ρ : PairOperator m n) (f : PairOperator m n →L[ℝ] ℝ)
    (v : ℝ) (hv : ∀ B ∈ ρ +ᵥ {Y : PairOperator m n | Y.PosSemidef}, v < f B)
    (X : PairOperator m n) (hx : Xᴴ = X)
    (he : ∀ A : PairOperator m n, Aᴴ = A → f A = traceFunctional X A) :
    X.PosSemidef := by
  have hρ : v < f ρ :=
    hv _ (mem_vadd_set.mpr ⟨0,PosSemidef.zero,add_zero _⟩)
  have hpos (Y : PairOperator m n) (hy : Y.PosSemidef) : 0 ≤ f Y := by
    by_contra! h
    let a := (v - f ρ) / f Y
    have ha : 0 ≤ a := div_nonneg_of_nonpos (sub_nonpos.mpr hρ.le) h.le
    have hh := hv (ρ + a • Y) (mem_vadd_set.mpr ⟨_,hy.smul ha,rfl⟩)
    rw [map_add, map_smul, smul_eq_mul, show a * f Y = v - f ρ from div_mul_cancel₀ _ h.ne] at hh
    linarith
  apply PosSemidef.of_dotProduct_mulVec_nonneg hx
  intro x
  have hy := posSemidef_vecMulVec_self_star x
  have hh := hpos _ hy
  rw [he _ hy.isHermitian, traceFunctional_apply, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm] at hh
  exact RCLike.nonneg_iff.mpr ⟨hh, IsHermitian.im_star_dotProduct_mulVec_self hx x⟩

/-- Separation of the scaled separable set from the positive cone translated by ρ. -/
theorem separator_of_no_majorant (ρ : PairOperator m n) (hρ : ρ.IsHermitian)
    (t : ℝ) (ht : 0 < t) (h : ¬ SeparableMajorant ρ t) :
    ∃ (X : PairOperator m n) (c : ℝ), X.PosSemidef ∧ ProductBound X c ∧
      t * c < traceFunctional X ρ := by
  have hd : Disjoint (t • separableStates m n)
      (ρ +ᵥ {Y : PairOperator m n | Y.PosSemidef}) := by
    rw [Set.disjoint_left]
    intro M hM hM'
    obtain ⟨σ,hσ,rfl⟩ := mem_smul_set.mp hM
    obtain ⟨Y,hY,he⟩ := mem_vadd_set.mp hM'
    change ρ + Y = _ at he
    apply h
    refine ⟨σ,hσ,?_⟩
    rwa [← he, add_sub_cancel_left]
  let : LocallyConvexSpace ℝ (PairOperator m n) := by exact NormedSpace.toLocallyConvexSpace
  obtain ⟨f,u,v,hu,huv,hv⟩ := geometric_hahn_banach_compact_closed
    ((show Convex ℝ (separableStates m n) from convex_convexHull ℝ _).smul t)
    ((compact_separableStates m n).smul t) ((psd_cone_convex m n).vadd ρ)
    ((psd_cone_closed m n).vadd ρ) hd
  obtain ⟨X,hx,he⟩ := linear_eq_hermitian_trace_on_hermitians f.toLinearMap
  change ∀ A : PairOperator m n, Aᴴ = A → f A = traceFunctional X A at he
  refine ⟨X,u / t,separator_positive ρ f v hv X hx he,?_,?_⟩
  · intro a b ha hb
    have hh := hu _ (mem_smul_set.mpr ⟨pureProductProjector a b,
      subset_convexHull ℝ _ ⟨a,b,ha,hb,rfl⟩,rfl⟩)
    rw [map_smul, smul_eq_mul, he _ (pureProductProjector_conjTranspose a b)] at hh
    exact (le_div_iff₀' ht).mpr hh.le
  · rw [mul_div_cancel₀ _ ht.ne', ← he ρ hρ]
    exact huv.trans (hv _ (mem_vadd_set.mpr ⟨0,PosSemidef.zero,add_zero _⟩))

theorem SeparableMajorant.bound {ρ : PairOperator m n} {t : ℝ}
    (h : SeparableMajorant ρ t) (ht : 0 ≤ t)
    {X : PairOperator m n} {c : ℝ} (hx : X.PosSemidef) (hc : ProductBound X c) :
    traceFunctional X ρ ≤ t * c := by
  obtain ⟨σ,hσ,hp⟩ := h
  have hh := psd_trace_nonneg hx hp
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (separable_le_of_product_le (traceFunctional X) c hc hσ) ht)

theorem separableMajorant_iff (ρ : PairOperator m n) (hρ : ρ.IsHermitian)
    (t : ℝ) (ht : 0 < t) :
    SeparableMajorant ρ t ↔
      ∀ (X : PairOperator m n) (c : ℝ), X.PosSemidef → ProductBound X c →
        traceFunctional X ρ ≤ t * c := by
  refine ⟨fun h _ _ hx hc => h.bound ht.le hx hc, fun h => ?_⟩
  by_contra hn
  obtain ⟨X,c,hx,hc,hlt⟩ := separator_of_no_majorant ρ hρ t ht hn
  exact hlt.not_ge (h X c hx hc)

end Vienna15
