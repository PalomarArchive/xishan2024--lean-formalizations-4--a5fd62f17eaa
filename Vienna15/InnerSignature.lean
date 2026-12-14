module

public import Vienna15.HermiteLocalSum
public import Vienna15.Signs

@[expose] public section

noncomputable section

open QuadraticMap

namespace Vienna15

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem diagonal_toQuadraticForm (w : ι → ℝ) :
    (Matrix.diagonal w).toQuadraticForm' = weightedSumSquares ℝ w := by
  ext v
  simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', Matrix.mulVec_diagonal, dotProduct, weightedSumSquares_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem matrixSignature_diagonal (w : ι → ℝ) :
    matrixSignature (Matrix.diagonal w) = ∑ i, coeffSign (w i) := by
  classical
  rw [matrixSignature, diagonal_toQuadraticForm, QuadraticForm.sigPos_weightedSumSquares,
    QuadraticForm.sigNeg_weightedSumSquares]
  have h (x : ℝ) : coeffSign x = (if 0 < x then (1 : ℤ) else 0) - (if x < 0 then 1 else 0) := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [coeffSign, hx, not_lt_of_ge hx.le]
    · simp [coeffSign]
    · simp [coeffSign, hx, not_lt_of_ge hx.le]
  simp_rw [h, Finset.sum_sub_distrib]
  congr 1 <;>
    simp [Set.ncard_eq_toFinset_card']

theorem coeffSign_add_one_nonneg (x : ℝ) : 0 ≤ 1 + coeffSign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [coeffSign, hx, not_lt_of_ge hx.le]
  · simp [coeffSign]
  · simp [coeffSign, hx]

omit [DecidableEq ι] in
/-- The exact inner count vanishes when each sampled value exceeds the cutoff,
and is positive as soon as one sample is at or below it. -/
theorem inner_count_zero_iff (ε : ℝ) (F : ι → ℝ) :
    (∑ i, (1 + coeffSign (ε - F i))) = 0 ↔ ∀ i, ε < F i := by
  classical
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => coeffSign_add_one_nonneg _)]
  simp only [Finset.mem_univ, true_implies]
  apply forall_congr'
  intro i
  rcases lt_trichotomy (ε - F i) 0 with h | h | h
  · simp [coeffSign, h, not_lt_of_ge h.le, sub_neg.mp h]
  · have he := sub_eq_zero.mp h
    simp [he, coeffSign]
  · simp [coeffSign, h, not_lt_of_ge (sub_pos.mp h).le]


variable {σ : Type*} [Fintype σ]

/-- The two inner diagonal weights, allowing any positive normalization of
the first block. -/
def innerWeights (c ε : ℝ) (F : MvPolynomial σ ℝ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial σ ℝ) :=
  Matrix.diagonal ![MvPolynomial.C c, MvPolynomial.C ε - F]

omit [Fintype σ] in
theorem innerWeights_evaluation (c ε : ℝ) (F : MvPolynomial σ ℝ) (x : σ → ℝ) :
    (Matrix.of fun i j => MvPolynomial.eval x (innerWeights c ε F i j)) =
      Matrix.diagonal ![c, ε - MvPolynomial.eval x F] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [innerWeights]

/-- The actual two-block Hermite form vanishes in signature exactly when
all stationary values are strictly above the cutoff. -/
theorem innerHermite_signature_zero_iff {q : ℕ} (tail : σ → MvPolynomial σ ℝ)
    (hdeg : ∀ i, (tail i).totalDegree < q) [Fintype (StationaryPoint q tail)]
    (e : Module.Basis ι ℝ ((MvPolynomial σ ℝ) ⧸ stationaryIdeal q tail))
    (F : MvPolynomial σ ℝ) (ε c : ℝ) (hc : 0 < c) :
    matrixSignature (weightedHermite e (Matrix.of fun i j =>
      Ideal.Quotient.mk (stationaryIdeal q tail) (innerWeights c ε F i j))) = 0 ↔
      ∀ x : StationaryPoint q tail, ε < MvPolynomial.eval x.val F := by
  rw [weightedHermite_sum_stationary_points q tail hdeg e]
  simp_rw [innerWeights_evaluation, matrixSignature_diagonal, Fin.sum_univ_two]
  have hc' : coeffSign c = 1 := by simp [coeffSign, hc]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hc']
  exact inner_count_zero_iff ε (fun x : StationaryPoint q tail => MvPolynomial.eval x.val F)

end Vienna15
