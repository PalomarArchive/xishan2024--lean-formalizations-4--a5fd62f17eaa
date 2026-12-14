module

public import Vienna27B.SeriesMargin

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Vienna27B

variable {d : ℕ} [NeZero d]

theorem cyclicSkew_value (e : ℕ → ℝ) (a b : Fin d) (h : b-a ≠ 0) :
    cyclicSkew (fun k : Fin d => e k.val) a b = coefficientSkew d e (b-a).val := by
  rw [cyclicSkew, ← neg_sub b a, opposite_val h, coefficientSkew]

/-- The two sums defining ℓ_m are the contributions from the two open arcs. -/
theorem cyclicSkew_incidence_eq (e : ℕ → ℝ) (i j : Fin d) (hij : i < j) :
    curlIncidence (cyclicSkew (fun k : Fin d => e k.val)) i j =
      incidentTriangleWeight d e (j-i).val := by
  let t := cyclicSkew (fun k : Fin d => e k.val)
  let a := coefficientSkew d e
  let m := (j-i).val
  let f (l : ℕ) := if l = 0 ∨ l = m then (0 : ℝ)
    else if l < m then |a l + a (m-l) - a m| else |a m + a (l-m) - a l|
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr
    (fun h => (sub_ne_zero.mpr hij.ne.symm) (Fin.ext h))
  have hu : m < d := (j-i).isLt
  have hx (k : Fin d) : |edgeCurl t i j k| = f (k-i).val := by
    by_cases hi : k = i
    · subst k
      simp [edgeCurl, t, cyclicSkew_anti, f, cyclicSkew]
    by_cases hj : k = j
    · subst k
      simp [edgeCurl, t, f, m, cyclicSkew]
    have hi' : (k-i).val ≠ 0 := fun h => (sub_ne_zero.mpr hi) (Fin.ext h)
    have hj' : (k-i).val ≠ m := fun h => hj ((Equiv.subRight i).injective (Fin.ext h))
    unfold f
    rw [edgeCurl, ite_eq_right (not_or.mpr ⟨hi',hj'⟩)]
    rw [show t i j = a m from cyclicSkew_value e _ _ (sub_ne_zero.mpr hij.ne.symm),
        show t i k = a (k-i).val from cyclicSkew_value e _ _ (sub_ne_zero.mpr hi)]
    split
    next h =>
      have hv : (j-k).val = m-(k-i).val := by
        rw [← sub_sub_sub_cancel_right j k i, Fin.sub_val_of_le (show k-i ≤ j-i from h.le)]
      rw [show t j k = -t k j from cyclicSkew_anti _ _ _,
        show t k j = a (j-k).val from cyclicSkew_value e _ _ (sub_ne_zero.mpr (Ne.symm hj)), hv]
      rw [← abs_neg (a (k-i).val + a (m-(k-i).val) - a m)]
      congr 1
      ring
    next h =>
      have hv : (k-j).val = (k-i).val-m := by
        rw [← sub_sub_sub_cancel_right k j i, Fin.sub_val_of_le (show j-i ≤ k-i from le_of_not_gt h)]
      rw [show t j k = a (k-j).val from cyclicSkew_value e _ _ (sub_ne_zero.mpr hj), hv]
  change (∑ k, |edgeCurl t i j k|) = _
  rw [show (∑ k, |edgeCurl t i j k|) = ∑ k : Fin d, f k.val from
        Fintype.sum_equiv (Equiv.subRight i) _ _ hx, Fin.sum_univ_eq_sum_range f,
      ← sum_range_add_sum_Ico f (show 1 ≤ d by omega),
      ← sum_Ico_consecutive f (show 1 ≤ m+1 by omega) hu,
      sum_Ico_succ_top hm]
  have hz : (∑ k ∈ range 1, f k) = 0 := by simp [f]
  rw [hz, zero_add, show f m = 0 by simp [f], add_zero]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro l hl
    obtain ⟨hl,hl'⟩ := mem_Ico.mp hl
    exact (ite_eq_right (by omega : ¬ (l = 0 ∨ l = m))).trans (ite_eq_left hl')
  · apply sum_congr rfl
    intro l hl
    obtain ⟨hl,hl'⟩ := mem_Ico.mp hl
    exact (ite_eq_right (by omega : ¬ (l = 0 ∨ l = m))).trans (ite_eq_right (by omega : ¬l < m))

theorem cyclicSkew_of_margin (e : ℕ → ℝ) (s : Fin d → ℝ)
    (hm : ∀ k, 1 ≤ k → k < d → 1 / 8 < ((d : ℝ) + 1) * coefficientMargin d e k)
    (hs : ∀ x : Fin d, x ≠ 0 → 1/(3*((d : ℝ)+1)) ≤ s x)
    (i j : Fin d) (hij : i < j) :
    1 / (8 * ((d : ℝ)+1)) ≤ e (j-i).val + s (j-i) -
      2 / (d : ℝ) * curlIncidence (cyclicSkew (fun k : Fin d => e k.val)) i j := by
  have hn : j-i ≠ 0 := sub_ne_zero.mpr hij.ne.symm
  have hk := hm (j-i).val (Nat.one_le_iff_ne_zero.mpr (fun h => hn (Fin.ext h))) (j-i).isLt
  rw [mul_comm] at hk
  have hu := (div_lt_iff₀ (by positivity : 0 < (d : ℝ)+1)).mpr hk
  rw [coefficientMargin] at hu
  rw [cyclicSkew_incidence_eq e i j hij, div_mul_eq_div_div, div_mul_eq_mul_div]
  linarith [hs (j-i) hn]

theorem cyclicSkew_small_margin (hd : 2 ≤ d) (hu : d < 96) (s : Fin d → ℝ)
    (hs : ∀ x : Fin d, x ≠ 0 → 1/(3*((d : ℝ)+1)) ≤ s x)
    (i j : Fin d) (hij : i < j) :
    1 / (8 * ((d : ℝ)+1)) ≤ RationalCertificate.seriesError d (j-i).val + s (j-i) -
      2 / (d : ℝ) * curlIncidence
        (cyclicSkew (fun k : Fin d => RationalCertificate.seriesError d k.val)) i j :=
  cyclicSkew_of_margin _ s (fun _ hk hkd => lt_trans (by norm_num)
    (RationalCertificate.smallDimension_margin hd hu hk hkd)) hs i j hij

end Vienna27B
