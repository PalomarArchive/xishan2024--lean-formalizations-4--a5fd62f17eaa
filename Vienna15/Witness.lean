module

public import Vienna15.Signs
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! A scalar estimate in the inner Hermite stage. It explicitly preserves
witnesses at the equality boundary and gives the positive branch a uniform gap. -/

namespace Vienna15

noncomputable section

/-- The four terms of the inner polynomial, in squared norms and a product score. -/
def innerValue (u w p score : ℝ) : ℝ := (u - 1)^2 + (w - 1)^2 + p * u * w - score

/-- Strict separation from the maximum product score has a strictly positive
uniform lower bound over all vectors. No existence of a global minimizer is
needed in this direction. -/
theorem innerValue_leadingGap {u w p h score : ℝ}
    (hu : 0 ≤ u) (hw : 0 ≤ w) (hgap : h < p) (hscore : score ≤ h * u * w) :
    0 < min 1 (p - h) / 4 ∧ min 1 (p - h) / 4 ≤ innerValue u w p score := by
  have hd : 0 < p - h := sub_pos.mpr hgap
  constructor
  · exact div_pos (lt_min (by norm_num) hd) (by norm_num)
  · have hg : (p - h) * (u * w) ≤ p * u * w - score := by
      nlinarith only [hscore]
    have hprod : 0 ≤ (p - h) * (u * w) := mul_nonneg hd.le (mul_nonneg hu hw)
    have hmin1 : min 1 (p - h) / 4 ≤ 1 / 4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hmin2 : min 1 (p - h) / 4 ≤ (p - h) / 4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    by_cases hu' : 1 / 2 ≤ u
    · by_cases hw' : 1 / 2 ≤ w
      · have hp : 1 / 4 ≤ u * w := by
          nlinarith [mul_le_mul hu' hw' (by norm_num : (0 : ℝ) ≤ 1 / 2) hu]
        have hm := mul_le_mul_of_nonneg_left hp hd.le
        unfold innerValue
        nlinarith only [hm, hg, hmin2, sq_nonneg (u - 1), sq_nonneg (w - 1)]
      · have hs : 1 / 4 ≤ (w - 1)^2 := by
          nlinarith [sq_nonneg (w - 1 / 2), le_of_not_ge hw']
        unfold innerValue
        nlinarith only [hs, hprod, hg, hmin1, sq_nonneg (u - 1)]
    · have hs : 1 / 4 ≤ (u - 1)^2 := by
        nlinarith [sq_nonneg (u - 1 / 2), le_of_not_ge hu']
      unfold innerValue
      nlinarith only [hs, hprod, hg, hmin1, sq_nonneg (w - 1)]

/-- At a maximizing unit product, including the case p = h, the sextic
perturbation still gives a value strictly below the Hermite weight cutoff ε. -/
theorem perturbedInnerValue_lt_cutoff {p h ε sextic : ℝ}
    (hph : p ≤ h) (hε : 0 < ε) (hs : sextic ≤ 2) :
    innerValue 1 1 p h + ε / 6 * sextic < ε := by
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ ε / 6 by positivity)
  unfold innerValue
  nlinarith only [hh, hph, hε]

end

end Vienna15
