module

public import Vienna15.HomogeneousEntries
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open MeasureTheory
open scoped Classical ComplexConjugate
namespace Vienna15

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [BorelSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_normSq_continuous (f : C(X, ℂ)) :
    (∫ x, Complex.normSq (f x) ∂μ) = ‖ContinuousMap.toLp 2 μ ℂ f‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow]
  simp_rw [← Complex.mul_conj]
  rw [← MeasureTheory.ContinuousMap.inner_toLp, inner_self_eq_norm_sq_to_K]
  rfl

/-- On a finite span there is a point where the squared norm of the
evaluation functional is at most the number of generators. -/
theorem exists_evaluation_bound [μ.IsOpenPosMeasure] {ι : Type} [Fintype ι] (p : ι → C(X, ℂ)) :
    ∃ x : X, ∀ f ∈ Submodule.span ℂ (Set.range p),
      Complex.normSq (f x) ≤ Fintype.card ι * (∫ y, Complex.normSq (f y) ∂μ) := by
  let V := Submodule.span ℂ (Set.range p)
  let : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range p)
  let T := (ContinuousMap.toLp (E := ℂ) 2 μ ℂ).toLinearMap
  have hi : Function.Injective T := ContinuousMap.toLp_injective μ
  let W := V.map T
  let N := Module.finrank ℂ W
  have hd : N ≤ Fintype.card ι :=
    (Submodule.finrank_map_le T V).trans (finrank_range_le_card p)
  let b := stdOrthonormalBasis ℂ W
  have hl (i : Fin N) : ∃ g : C(X, ℂ), T g = (b i).val := by
    obtain ⟨g,_,he⟩ := Submodule.mem_map.mp (b i).property
    exact ⟨g,he⟩
  choose g hg using hl
  have hmass (i : Fin N) : (∫ y, Complex.normSq (g i y) ∂μ) = 1 := by
    rw [integral_normSq_continuous]
    change ‖T (g i)‖ ^ 2 = 1
    rw [hg]
    change ‖b i‖ ^ 2 = 1
    rw [b.norm_eq_one, one_pow]
  have hint (i : Fin N) : Integrable (fun y => Complex.normSq (g i y)) μ :=
    (Complex.continuous_normSq.comp (g i).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  obtain ⟨x,hx⟩ := exists_le_integral
    (integrable_finsetSum Finset.univ (fun i _ => hint i))
  rw [integral_finsetSum _ (fun i _ => hint i)] at hx
  simp only [hmass, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hx
  refine ⟨x,fun f hf => ?_⟩
  let v : W := ⟨T f,Submodule.mem_map.mpr ⟨f,hf,rfl⟩⟩
  let a := (b.repr v).ofLp
  have he : ∑ i, a i • g i = f := by
    apply hi
    rw [map_sum]
    simp only [map_smul, hg]
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      congrArg (fun z : W => z.val) (b.sum_repr v)
  have ha : (∑ i, Complex.normSq (a i)) = (∫ y, Complex.normSq (f y) ∂μ) := by
    simp only [Complex.normSq_eq_norm_sq, a, ← EuclideanSpace.norm_sq_eq,
      LinearIsometryEquiv.norm_map]
    simp only [← Complex.normSq_eq_norm_sq, integral_normSq_continuous]
    rfl
  have hcs := complex_sum_bound (fun i => star (g i x)) a
  simp only [Complex.star_def, starRingEnd_self_apply, Complex.normSq_conj] at hcs
  have he' : ∑ i, g i x * a i = f x := by
    simpa only [ContinuousMap.sum_apply,ContinuousMap.smul_apply, smul_eq_mul,
      mul_comm] using congrArg (fun z : C(X, ℂ) => z x) he
  rw [he', ha] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_right (hx.trans (Nat.cast_le.mpr hd))
    (integral_nonneg fun _ => Complex.normSq_nonneg _))

end Vienna15
