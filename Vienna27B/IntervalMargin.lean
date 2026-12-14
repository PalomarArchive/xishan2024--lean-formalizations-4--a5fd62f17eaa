module

public import Vienna27B.CheckedRows
public import Vienna27B.Coboundary
public import Vienna27B.Attainment

@[expose] public section

noncomputable section

open Finset
open scoped BigOperators

namespace Vienna27B.RationalCertificate

variable {d m : ℕ} {e : ℕ → ℝ}

def Encloses (d : ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ k, 1 ≤ k → k < d →
    |(unitScale : ℝ) * e k - ((part posNum d k : ℝ) - part negNum d k)| ≤ radius d

theorem scale_pos : (0 : ℝ) < unitScale := by norm_num [unitScale]

theorem cast_total (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, sum_range_succ]

theorem partList_get (f : ℕ → ℕ → ℕ → ℕ) (h : m < d) :
    (partList f d).getD m 0 = part f d m := by
  simp [partList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]

private theorem cast_dist (a b : ℕ) : (dist a b : ℝ) = |(a : ℝ) - b| := by
  unfold dist
  rcases le_total b a with h|h
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h,
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h,
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h))]
    ring

theorem Encloses.skew (he : Encloses d e) (hm : 1 ≤ m) (hu : m < d) :
    |(unitScale : ℝ) * coefficientSkew d e m -
      ((skewPos d m : ℝ) - skewPos d (d-m))| ≤ 2 * (radius d : ℝ) := by
  have h : d-m < d := by omega
  unfold coefficientSkew skewPos
  simp only [Nat.sub_sub_self hu.le, partList_get _ h, partList_get _ hu, Nat.cast_add, mul_sub]
  have h₁ := abs_le.mp (he m hm hu)
  have h₂ := abs_le.mp (he (d-m) (by omega) h)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Encloses.triangle (he : Encloses d e) {i j k : ℕ}
    (hi : 1 ≤ i) (hi' : i < d) (hj : 1 ≤ j) (hj' : j < d)
    (hk : 1 ≤ k) (hk' : k < d) :
    (unitScale : ℝ) * |coefficientSkew d e i + coefficientSkew d e j -
      coefficientSkew d e k| ≤ tri d i j k := by
  rw [← abs_of_pos scale_pos, ← abs_mul, mul_sub, mul_add, tri, Nat.cast_add, cast_dist]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have h₁ := abs_le.mp (he.skew hi hi')
  have h₂ := abs_le.mp (he.skew hj hj')
  have h₃ := abs_le.mp (he.skew hk hk')
  generalize hx : (skewPos d i : ℝ) + skewPos d j + skewPos d (d-k) -
    ((skewPos d (d-i) : ℝ) + skewPos d (d-j) + skewPos d k) = x at *
  have h₄ := le_abs_self x
  have h₅ := neg_le_abs x
  apply abs_le.mpr
  constructor <;> linarith

theorem Encloses.incident (he : Encloses d e) (hm : 1 ≤ m) (hu : m < d) :
    (unitScale : ℝ) * incidentTriangleWeight d e m ≤ incidence d m := by
  unfold incidence incidentTriangleWeight
  dsimp only
  rw [mul_add, Nat.cast_add, cast_total, cast_total, sum_Ico_eq_sum_range,
    sum_Ico_eq_sum_range, mul_sum, mul_sum, show d - (m+1) = d-m-1 by omega]
  apply add_le_add
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [Nat.add_comm 1]
    exact he.triangle (by omega) (by omega) (by omega) (by omega) hm hu
  · apply sum_le_sum
    intro i hi
    have := mem_range.mp hi
    rw [show m+1+i-m = i+1 by omega, show m+1+i = m+(i+1) by omega]
    exact he.triangle hm hu (by omega) (by omega) (by omega) (by omega)

private theorem triangle_sum_bound (hm : 1 ≤ m) (hu : m < d) (e : ℕ → ℝ) :
    incidentTriangleWeight d e m ≤
      (d : ℝ)*|coefficientSkew d e m| + 2 * ∑ k ∈ Ico 1 d, |coefficientSkew d e k| := by
  let t := coefficientSkew d e
  have hleft : (∑ i ∈ Ico 1 m, |t (m-i)|) = ∑ i ∈ Ico 1 m, |t i| := by
    apply sum_nbij' (fun i => m-i) (fun i => m-i)
    all_goals intro i hi; obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    all_goals first | rfl | (rw [mem_Ico]; omega) | omega
  have hright : (∑ i ∈ Ico (m+1) d, |t (i-m)|) = ∑ i ∈ Ico (m+1) d, |t i| := by
    apply sum_nbij' (fun i => d+m-i) (fun i => d+m-i)
    all_goals intro i hi; obtain ⟨h₁,h₂⟩ := mem_Ico.mp hi
    all_goals try rw [mem_Ico]; omega
    all_goals try omega
    dsimp [t, coefficientSkew]
    rw [show d-(i-m) = d+m-i by omega, show d-(d+m-i) = i-m by omega,
        abs_sub_comm]
  have hsplit : (∑ i ∈ Ico 1 m, |t i|) + |t m| + (∑ i ∈ Ico (m+1) d, |t i|) =
      ∑ i ∈ Ico 1 d, |t i| := by
    rw [← sum_Ico_succ_top hm, sum_Ico_consecutive _ (by omega) hu]
  have htri (i j k) : |t i + t j - t k| ≤ |t i| + |t j| + |t k| :=
    (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
  calc
    _ ≤ (∑ i ∈ Ico 1 m, (|t i| + |t (m-i)| + |t m|)) +
        ∑ i ∈ Ico (m+1) d, (|t m| + |t (i-m)| + |t i|) :=
      add_le_add (sum_le_sum fun i _ => htri _ _ _) (sum_le_sum fun i _ => htri _ _ _)
    _ ≤ _ := by
      simp only [sum_add_distrib, hleft, hright, sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_sub (show m+1 ≤ d by omega),
        Nat.cast_add, Nat.cast_one]
      change _ ≤ (d : ℝ)*|t m| + 2 * ∑ i ∈ Ico 1 d, |t i|
      rw [← hsplit]
      linarith [abs_nonneg (t m)]

private theorem Encloses.absolute (he : Encloses d e) (hm : 1 ≤ m) (hu : m < d) :
    (unitScale : ℝ)*|coefficientSkew d e m| ≤
      ((dist (skewPos d m) (skewPos d (d-m)) + 2*radius d : ℕ) : ℝ) := by
  rw [← abs_of_pos scale_pos, ← abs_mul, Nat.cast_add, cast_dist, Nat.cast_mul, Nat.cast_ofNat]
  have h := he.skew hm hu
  generalize hx : (skewPos d m : ℝ) - skewPos d (d-m) = x at *
  exact abs_le.mpr ⟨by linarith [abs_le.mp h, neg_le_abs x],
    by linarith [abs_le.mp h, le_abs_self x]⟩

theorem Encloses.charge_bound (he : Encloses d e) (hm : 1 ≤ m) (hu : m < d) :
    (unitScale : ℝ)*incidentTriangleWeight d e m ≤ charge d m := by
  unfold charge
  split
  · exact he.incident hm hu
  · apply (mul_le_mul_of_nonneg_left (triangle_sum_bound hm hu e) scale_pos.le).trans
    rw [mul_add, mul_left_comm _ (d : ℝ), mul_left_comm _ (2 : ℝ),
      Nat.cast_add, Nat.cast_mul, Nat.cast_mul 2, Nat.cast_ofNat, skewSum,
      cast_total, sum_Ico_eq_sum_range, mul_sum]
    refine add_le_add (mul_le_mul_of_nonneg_left (he.absolute hm hu) (by positivity))
      (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num))
    intro i hi
    have := mem_range.mp hi
    rw [Nat.add_comm 1]
    exact he.absolute (by omega) (by omega)

theorem checked_margin (hd : 2 ≤ d) (hd' : d < 96) (hm : 1 ≤ m) (hu : m < d)
    (he : Encloses d e) :
    2176119 / 10000000 < ((d : ℝ)+1) * coefficientMargin d e m := by
  have h := checked hd hd' hm hu
  rw [bound, Nat.blt_eq, partList_get _ hu, partList_get _ hu] at h
  have hc : (3 : ℝ)*(2176119*d*unitScale + 10000000*((d : ℝ)+1)*
      (d*((part negNum d m : ℝ) + radius d) + 2*charge d m)) <
      10000000*(d : ℝ)*(unitScale + 3*((d : ℝ)+1)*part posNum d m) := by
    exact_mod_cast h
  have ha := (abs_le.mp (he m hm hu)).1
  have hb := he.charge_bound hm hu
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hp : (0 : ℝ) < (d : ℝ)+1 := by positivity
  have hs := scale_pos
  unfold coefficientMargin
  have hbase : ((d : ℝ)+1) * (1/(3*((d : ℝ)+1))) = 1/3 := by field_simp
  rw [mul_sub, mul_add, hbase, ← mul_div_assoc]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 30000000 * unitScale * (d : ℝ) by positivity)
  rw [mul_sub, mul_assoc (30000000 * (unitScale : ℝ)) (d : ℝ)
    (_ / (d : ℝ)), mul_div_cancel₀ _ hd0.ne']
  linear_combination hc + 30000000 * (d+1 : ℝ) * d * ha + 60000000 * (d+1 : ℝ) * hb

end Vienna27B.RationalCertificate
