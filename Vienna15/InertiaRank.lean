module

public import Vienna15.ContinuousInertia
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public section

noncomputable section

open Matrix Polynomial

namespace Vienna15

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quadratic_radical_eq_matrix_ker (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    M.toQuadraticForm'.radical = LinearMap.ker M.mulVecLin := by
  rw [QuadraticMap.radical_eq_ker_associated, Matrix.toQuadraticForm',
    QuadraticMap.associated_left_inverse]
  · ext x
    simp only [LinearMap.mem_ker]
    constructor
    · intro hx
      funext i
      have hh := DFunLike.congr_fun hx (Pi.single i 1)
      rw [LinearMap.zero_apply, Matrix.toLinearMap₂'_apply'] at hh
      have hm : (Pi.single i (1 : ℝ)) ⬝ᵥ (M *ᵥ x) = 0 := by
        rw [← dotProduct_transpose_mulVec M x (Pi.single i (1 : ℝ)), hM]
        exact hh
      simpa [Matrix.mulVecLin_apply] using hm
    · intro hx
      apply LinearMap.ext
      intro y
      change (M.toLinearMap₂' ℝ) x y = 0
      rw [Matrix.toLinearMap₂'_apply', ← hM, dotProduct_transpose_mulVec]
      change M *ᵥ x = 0 at hx
      rw [hx, dotProduct_zero]
  · intro x y
    simp only [Matrix.toLinearMap₂'_apply']
    rw [dotProduct_mulVec, ← vecMul_transpose, hM, dotProduct_comm]

private theorem natTrailingDegree_prod_linear (w : ι → ℝ) :
    (∏ i, (X - C (w i))).natTrailingDegree = Fintype.card {i // w i = 0} := by
  classical
  have h (s : Finset ι) : (∏ i ∈ s, (X - C (w i))).natTrailingDegree =
      (s.filter fun i => w i = 0).card := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, natTrailingDegree_mul
        (monic_X_sub_C (w i)).ne_zero ((monic_prod_of_monic s (fun j => X - C (w j)) (fun j _ => monic_X_sub_C (w j))).ne_zero), ih]
      by_cases hw : w i = 0
      · rw [Finset.filter_insert, ite_eq_left hw, Finset.card_insert_of_notMem (fun hx => hi (Finset.mem_filter.mp hx).1)]
        simp [hw, Nat.add_comm]
      · rw [Finset.filter_insert, ite_eq_right hw, natTrailingDegree_eq_zero_of_constantCoeff_ne_zero]
        · simp
        · simp [hw]
  rw [h Finset.univ, Fintype.card_subtype]

theorem charpoly_lowest_degree_eq_radical (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    M.charpoly.natTrailingDegree = Module.finrank ℝ M.toQuadraticForm'.radical := by
  have hh : M.IsHermitian := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial] using congrFun (congrFun hM i) j
  have hc : M.charpoly = ∏ i, (X - C (hh.eigenvalues i)) := by
    simpa using hh.charpoly_eq
  rw [hc, natTrailingDegree_prod_linear, quadratic_radical_eq_matrix_ker M hM]
  have hdim := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + Module.finrank ℝ M.mulVecLin.ker = _ at hdim
  rw [hh.rank_eq_card_non_zero_eigs, Module.finrank_pi_fintype] at hdim
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hdim
  have hh' := Fintype.card_subtype_compl (fun i => hh.eigenvalues i = 0)
  have hle := Fintype.card_subtype_le (fun i => hh.eigenvalues i = 0)
  rw [hh'] at hdim
  exact (Nat.add_left_cancel (hdim.trans (Nat.sub_add_cancel hle).symm)).symm


/-- The least nonzero characteristic coefficient controls the constant-rank
inertia along a continuous family of real symmetric matrices. -/
theorem symmetric_inertia_constant_of_trailing {E : Type*} [TopologicalSpace E]
    [PreconnectedSpace E] (M : E → Matrix ι ι ℝ)
    (hc : ∀ i j, Continuous (fun a => M a i j))
    (hs : ∀ a, (M a).IsSymm)
    (hdeg : ∀ a b, (M a).charpoly.natTrailingDegree = (M b).charpoly.natTrailingDegree)
    (a b : E) :
    sigPos (M a).toQuadraticForm' = sigPos (M b).toQuadraticForm' ∧
    sigNeg (M a).toQuadraticForm' = sigNeg (M b).toQuadraticForm' := by
  apply inertia_constant_on_connected_parameter (fun x => (M x).toQuadraticForm') _ _ a b
  · simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.mulVec, dotProduct]
    apply continuous_finsetSum
    intro i _
    apply Continuous.mul ((continuous_apply i).comp continuous_snd)
    apply continuous_finsetSum
    intro j _
    exact ((hc i j).comp continuous_fst).mul ((continuous_apply j).comp continuous_snd)
  · intro a b
    rw [← charpoly_lowest_degree_eq_radical (M a) (hs a),
      ← charpoly_lowest_degree_eq_radical (M b) (hs b)]
    exact hdeg a b

end Vienna15
