module

public import Vienna15.RobustnessDuality
public import Vienna15.UnitBallWitness

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Vienna15
variable {m n : ℕ}

theorem separable_trace {σ : PairOperator m n} (hσ : σ ∈ separableStates m n) :
    σ.trace = 1 := by
  let f := Matrix.traceLinearMap (α := ℝ) (R := ℂ) (n := LocalPair m n)
  have hc : Convex ℝ (f ⁻¹' {1}) := (convex_singleton (1 : ℂ)).linear_preimage f
  suffices σ ∈ f ⁻¹' {1} from this
  apply convexHull_min _ hc hσ
  rintro _ ⟨a,b,ha,hb,rfl⟩
  exact pureProductProjector_trace_one a b ha hb

theorem basisVector_unit {k : ℕ} (i : Fin k) :
    IsUnitVector (Pi.single i (1 : ℂ)) := by
  simp [IsUnitVector, Pi.single_apply, apply_ite Complex.normSq]

theorem basis_projector_score (X : PairOperator m n) (i : LocalPair m n) :
    traceFunctional X (pureProductProjector (Pi.single i.1 1) (Pi.single i.2 1)) =
      (X i i).re := by
  have he : productVector (Pi.single i.1 1) (Pi.single i.2 1) = Pi.single i 1 := by
    funext j
    by_cases h : j.1 = i.1 <;> simp [productVector, Pi.single_apply, Prod.ext_iff, h]
  have hstar : star (Pi.single i 1 : LocalPair m n → ℂ) = Pi.single i 1 := by
    funext j
    simp [Pi.single_apply]
  rw [traceFunctional_product, he, hstar, single_dotProduct, mulVec_single]
  simp

theorem ProductBound.trace_le {X : PairOperator m n} {c : ℝ} (hc : ProductBound X c) :
    X.trace.re ≤ (↑(m*n) : ℝ) * c := by
  have hh (i : LocalPair m n) : (X i i).re ≤ c := by
    rw [← basis_projector_score X i]
    exact hc _ _ (basisVector_unit i.1) (basisVector_unit i.2)
  rw [Matrix.trace, Complex.re_sum]
  refine (Finset.sum_le_sum (fun i _ => hh i)).trans ?_
  simp [LocalPair]

theorem ProductBound.pos_of_ne_zero {X : PairOperator m n} {c : ℝ}
    (hc : ProductBound X c) (hx : X.PosSemidef) (hne : X ≠ 0) : 0 < c := by
  have ht := Complex.nonneg_iff.mp hx.trace_nonneg
  have hpos : 0 < X.trace.re := ht.1.lt_of_ne fun h =>
    hne (hx.trace_eq_zero_iff.mp (Complex.ext h.symm ht.2.symm))
  by_contra! h
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (by positivity) h))
    (hpos.trans_le hc.trace_le)

abbrev GlobalUnitary (m n : ℕ) := Matrix.unitaryGroup (LocalPair m n) ℂ

def orbitState (s : LocalPair m n → ℝ) (U : GlobalUnitary m n) : PairOperator m n :=
  U.val * Matrix.diagonal (fun i => (s i : ℂ)) * U.valᴴ

variable (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) (U : GlobalUnitary m n)

include hs in
theorem spectrum_dim_pos : 0 < m * n := by
  by_contra! h
  have he : Fintype.card (LocalPair m n) = 0 := by simp [LocalPair, Nat.eq_zero_of_le_zero h]
  let _ := Fintype.card_eq_zero_iff.mp he
  simpa using hs.2

include hs in
theorem orbitState_psd : (orbitState s U).PosSemidef := by
  apply PosSemidef.mul_mul_conjTranspose_same
  exact posSemidef_diagonal_iff.mpr fun i => RCLike.ofReal_nonneg.mpr (hs.1 i)

include hs in
theorem orbitState_le_identity : ((1 : PairOperator m n) - orbitState s U).PosSemidef := by
  have hd : ((1 : PairOperator m n) - diagonal (fun i => (s i : ℂ))).PosSemidef := by
    rw [← diagonal_one, diagonal_sub]
    apply posSemidef_diagonal_iff.mpr
    intro i
    have hi : s i ≤ 1 := (Finset.single_le_sum (fun j _ => hs.1 j)
      (Finset.mem_univ i)).trans_eq hs.2
    simpa using (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr hi)
  have h := hd.mul_mul_conjTranspose_same U.val
  have hu : U.val * U.valᴴ = 1 := mem_unitaryGroup_iff.mp U.property
  rwa [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hu] at h

include hs in
theorem orbitState_expectation_le_trace {X : PairOperator m n} (hx : X.PosSemidef) :
    traceFunctional X (orbitState s U) ≤ X.trace.re := by
  have h := psd_trace_nonneg hx (orbitState_le_identity s hs U)
  rw [map_sub, sub_nonneg, traceFunctional_apply X 1, Matrix.mul_one] at h
  exact h

include hs in
theorem orbitState_dimension_majorant : SeparableMajorant (orbitState s U) (↑(m*n)) := by
  have hp : (0 : ℝ) < ↑(m*n) := Nat.cast_pos.mpr (spectrum_dim_pos s hs)
  apply (separableMajorant_iff _ (orbitState_psd s hs U).isHermitian _ hp).mpr
  exact fun _ _ hx hc => (orbitState_expectation_le_trace s hs U hx).trans hc.trace_le

end Vienna15
