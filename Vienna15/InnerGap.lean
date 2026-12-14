module
public import Vienna15.InnerCoercivity
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open Matrix MvPolynomial
namespace Vienna15

theorem pureProductProjector_real_scale {m n : ℕ}
    (r s : ℝ) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    pureProductProjector (fun i => (r : ℂ)*a i) (fun j => (s : ℂ)*b j) =
      (r^2*s^2) • pureProductProjector a b := by
  ext i j
  simp [pureProductProjector, Matrix.smul_apply, Complex.real_smul, Complex.conj_ofReal]
  ring

private theorem normalizedVector_isUnit {k : ℕ} (a : Fin k → ℂ)
    (h : 0 < ∑ i, Complex.normSq (a i)) :
    IsUnitVector (fun i => a i / (Real.sqrt (∑ j, Complex.normSq (a j)) : ℂ)) := by
  unfold IsUnitVector
  simp only [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, Real.sq_sqrt h.le,
    ← Finset.sum_div]
  exact div_self h.ne'

theorem gram_score_le_unit_bound {m n : ℕ}
    (Z : PairOperator m n) (c : ℝ)
    (hc : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
      traceFunctional (Z * Zᴴ) (pureProductProjector a b) ≤ c)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    traceFunctional (Z * Zᴴ) (pureProductProjector a b) ≤
      c * ((∑ i, Complex.normSq (a i)) * ∑ j, Complex.normSq (b j)) := by
  let u := ∑ i, Complex.normSq (a i)
  let w := ∑ j, Complex.normSq (b j)
  change _ ≤ c * (u*w)
  have hu : 0 ≤ u := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (a i))
  have hw : 0 ≤ w := Finset.sum_nonneg (fun i _ => Complex.normSq_nonneg (b i))
  rcases eq_or_lt_of_le hu with h | h
  · have hb := traceFunctional_gram_product_bound Z a b
    change _ ≤ matrixMass Z * (u*w) at hb
    rw [← h] at hb ⊢
    simpa using hb
  rcases eq_or_lt_of_le hw with g | g
  · have hb := traceFunctional_gram_product_bound Z a b
    change _ ≤ matrixMass Z * (u*w) at hb
    rw [← g] at hb ⊢
    simpa using hb
  let r := Real.sqrt u
  let s := Real.sqrt w
  let A := fun i => a i / (r : ℂ)
  let B := fun j => b j / (s : ℂ)
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h).ne'
  have hs : (s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 g).ne'
  have hA : (fun i => (r : ℂ) * A i) = a := by
    funext i
    exact mul_div_cancel₀ _ hr
  have hB : (fun j => (s : ℂ) * B j) = b := by
    funext j
    exact mul_div_cancel₀ _ hs
  have H := pureProductProjector_real_scale r s A B
  rw [hA,hB] at H
  have he : r^2*s^2 = u*w := by dsimp only [r,s]; rw [Real.sq_sqrt hu, Real.sq_sqrt hw]
  rw [H, he, map_smul]
  change (u*w) * traceFunctional (Z*Zᴴ) (pureProductProjector A B) ≤ c*(u*w)
  rw [mul_comm c]
  exact mul_le_mul_of_nonneg_left (hc _ _ (normalizedVector_isUnit a h)
    (normalizedVector_isUnit b g)) (mul_nonneg hu hw)

theorem concreteInner_positive_gap {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n) (c : ℝ)
    (hc : ∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
      traceFunctional (Z * Zᴴ) (pureProductProjector a b) ≤ c)
    (hgap : c < spectralWitnessValue spectrum Z) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ MvPolynomial.eval x (concreteInnerPolynomial spectrum Z) := by
  refine ⟨min 1 (spectralWitnessValue spectrum Z - c)/4,
    div_pos (lt_min (by norm_num) (sub_pos.mpr hgap)) (by norm_num), ?_⟩
  intro x
  let a := productCoordinateLeft x
  let b := productCoordinateRight x
  have hx : packProductCoordinates a b = x := packProductCoordinates_left_right x
  rw [← hx, eval_concreteInnerPolynomial]
  exact (innerValue_leadingGap (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (a i))
    (Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (b i)) hgap
    (by simpa only [mul_assoc] using gram_score_le_unit_bound Z c hc a b)).2

end Vienna15
