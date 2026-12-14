module

public import Vienna15.PositiveWitness
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Vienna15

/-- Squared Euclidean norm in the real/imaginary matrix coordinates. -/
def matrixMass {m n : ℕ} (Z : PairOperator m n) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (Z i j)

theorem matrixMass_nonneg {m n : ℕ} (Z : PairOperator m n) : 0 ≤ matrixMass Z := by
  unfold matrixMass
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem matrixMass_smul {m n : ℕ} (r : ℝ) (Z : PairOperator m n) :
    matrixMass (r • Z) = r^2 * matrixMass Z := by
  simp only [matrixMass, Matrix.smul_apply, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, ← Finset.mul_sum, pow_two]

theorem witnessGram_smul {m n : ℕ} (r : ℝ) (Z : PairOperator m n) :
    (r • Z) * (r • Z)ᴴ = r^2 • (Z * Zᴴ) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

theorem witnessDualGram_smul {m n : ℕ} (r : ℝ) (Z : PairOperator m n) :
    (r • Z)ᴴ * (r • Z) = r^2 • (Zᴴ * Z) := by
  rw [conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_two]

theorem traceFunctional_smul_left {m n : ℕ} (r : ℝ) (H X : PairOperator m n) :
    traceFunctional (r • H) X = r * traceFunctional H X := by
  simp only [traceFunctional_apply, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

theorem spectralWitnessValue_smul {m n : ℕ} (r : ℝ) (spectrum : LocalPair m n → ℝ)
    (Z : PairOperator m n) :
    spectralWitnessValue spectrum (r • Z) = r^2 * spectralWitnessValue spectrum Z := by
  unfold spectralWitnessValue
  rw [witnessDualGram_smul]
  simp only [Matrix.mul_smul, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]

/-- The strict witness can be placed inside the open unit ball of the paper's
real matrix coordinates using an explicit positive factor. -/
theorem strict_unit_ball_witness_of_not_absolutelySeparable {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum)
    (h : ¬ AbsolutelySeparable spectrum) :
    ∃ (Z : PairOperator m n) (c : ℝ), matrixMass Z < 1 ∧
      (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
        traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧
      c < spectralWitnessValue spectrum Z := by
  obtain ⟨Z,c,hprod,horb⟩ := strict_gram_witness_of_not_absolutelySeparable spectrum hs h
  let r : ℝ := (matrixMass Z + 1)⁻¹
  have hm : 0 ≤ matrixMass Z := matrixMass_nonneg Z
  have hr : 0 < r := inv_pos.mpr (by linarith)
  have hr2 : 0 < r^2 := by positivity
  refine ⟨r • Z,r^2*c,?_,?_,?_⟩
  · rw [matrixMass_smul]
    change (matrixMass Z + 1)⁻¹ ^ 2 * matrixMass Z < 1
    rw [inv_pow, inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  · intro a b ha hb
    rw [witnessGram_smul, traceFunctional_smul_left]
    exact mul_lt_mul_of_pos_left (hprod a b ha hb) hr2
  · rw [spectralWitnessValue_smul]
    exact mul_lt_mul_of_pos_left horb hr2

end Vienna15
