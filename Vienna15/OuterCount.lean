module

public import Vienna15.WeightDegree
public import Vienna15.InnerSpecialization

@[expose] public section

noncomputable section
open Matrix MvPolynomial Filter
open scoped Topology Classical
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ)

theorem eval_witnessMatrix (z : WitnessCoordinate m n → ℝ) {ε : ℝ} (he : ε ≠ 0) :
    (witnessMatrix s ε).map (MvPolynomial.eval z) = innerMatrix s (unpackWitness z) ε := by
  rw [← eval_formalH s z ε he, witnessMatrix, Matrix.map_map]
  exact congrArg (fun f : EpsilonRing m n →+* ℝ => (formalH m n).map f) (eval_atEpsilon s ε z)

theorem eval_outerWeight (z : WitnessCoordinate m n → ℝ) {ε : ℝ} (he : ε ≠ 0) :
    (outerWeight s ε).map (MvPolynomial.eval z) =
      tensorWeight (1 - matrixMass (unpackWitness z)) (innerMatrix s (unpackWitness z) ε)
        (innerT m n) := by
  rw [outerWeight, map_tensorWeight, eval_ballWeight, eval_witnessMatrix s z he]

theorem eventually_weight_indicator_of_nonneg (hs : ∀ i, 0 ≤ s i)
    (z : WitnessCoordinate m n → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature ((outerWeight s ε).map (MvPolynomial.eval z)) =
      if z ∈ omegaSet s then 2 * ((innerT m n).factorial : ℤ) else 0 := by
  have hg : ∀ᶠ ε : ℝ in 𝓝[>] 0, (matrixMass (unpackWitness z) < 1 ∧
      matrixSignature (innerMatrix s (unpackWitness z) ε) = 0) ↔ z ∈ omegaSet s := by
    by_cases h : matrixMass (unpackWitness z) < 1
    · filter_upwards [eventually_innerMatrix_zero_iff_of_nonneg s (unpackWitness z) hs h.le] with ε he
      exact and_congr_right fun _ => he
    · exact Eventually.of_forall fun _ => iff_of_false (fun hh => h hh.1) (fun hh => h hh.1)
  filter_upwards [self_mem_nhdsWithin, hg] with ε he h
  have he' : 0 < ε := he
  obtain ⟨h0,hT⟩ := innerMatrix_signature_bounds s (unpackWitness z) ε he'
  rw [eval_outerWeight s z he'.ne', tensorWeight_indicator _ _
    (innerMatrix_symm s (unpackWitness z) ε) _ h0 hT]
  simp only [sub_pos, h]

theorem eventually_weight_indicator (hs : ProbabilitySpectrum s)
    (z : WitnessCoordinate m n → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature ((outerWeight s ε).map (MvPolynomial.eval z)) =
      if z ∈ omegaSet s then 2 * ((innerT m n).factorial : ℤ) else 0 :=
  eventually_weight_indicator_of_nonneg s hs.1 z

def outerCount (g : GIndex m n) (η : ℝ) : ℕ :=
  letI := outerPointFintype s g η
  (Finset.univ.filter fun x : OuterRoot s g η => x.val ∈ omegaSet s).card

theorem outerCount_pos_iff (g : GIndex m n) (η : ℝ) :
    0 < outerCount s g η ↔ ∃ x : OuterRoot s g η, x.val ∈ omegaSet s := by
  simp [outerCount, Finset.card_pos, Finset.Nonempty]

theorem outerBlock_exact_count_of_nonneg (hs : ∀ i, 0 ≤ s i) (g : GIndex m n)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (outerBlock s g ε η) =
      outerCount s g η * (2 * ((innerT m n).factorial : ℤ)) := by
  let _ := outerPointFintype s g η
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : OuterRoot s g η,
      matrixSignature ((outerWeight s ε).map (MvPolynomial.eval x.val)) =
        if x.val ∈ omegaSet s then 2 * ((innerT m n).factorial : ℤ) else 0 :=
    eventually_all.mpr (fun x => eventually_weight_indicator_of_nonneg s hs x.val)
  filter_upwards [h] with ε hε
  rw [outerBlock_signature s g ε η hη]
  simp_rw [hε]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

theorem outerBlock_exact_count (hs : ProbabilitySpectrum s) (g : GIndex m n)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (outerBlock s g ε η) =
      outerCount s g η * (2 * ((innerT m n).factorial : ℤ)) :=
  outerBlock_exact_count_of_nonneg s hs.1 g η hη

end Vienna15
