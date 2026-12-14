module

public import Vienna27B.CurvatureGrid
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section

open Real Set Finset

namespace Vienna27B.RationalCertificate

variable {d : ℕ} [NeZero d]

/-- Distance along the positive arc of an ordered configuration. -/
def forwardGap (T : Fin d → ℝ) (k i : Fin d) : ℝ :=
  (k.val : ℝ)/d + (T (i+k) - ((i+k).val : ℝ)/d) - (T i - (i.val : ℝ)/d)

theorem forwardGap_sum (T : Fin d → ℝ) (k : Fin d) :
    ∑ i, forwardGap T k i = (k.val : ℝ) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  let g (i : Fin d) := T i - (i.val : ℝ)/d
  have h : (∑ i, g (i+k)) = ∑ i, g i := Equiv.sum_comp (Equiv.addRight k) g
  simp only [forwardGap, sum_sub_distrib, sum_add_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  simp only [g, sum_sub_distrib] at h
  rw [mul_div_cancel₀ _ hd]
  linarith

theorem forwardGap_formula (T : Fin d → ℝ) (k i : Fin d) :
    forwardGap T k i = T (i+k) - T i + if i+k < i then 1 else 0 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  unfold forwardGap
  split
  next h =>
    have he : (↑(i+k).val : ℝ) = (i.val : ℝ)+k.val-d := by
      rw [← Nat.cast_add, ← Nat.cast_sub (show d ≤ i.val+k.val by
        rw [Fin.lt_def, Fin.val_add_eq_ite] at h; split at h <;> omega)]
      congr 1
      rw [Fin.lt_def, Fin.val_add_eq_ite] at h
      rw [Fin.val_add_eq_ite]
      split at h <;> split <;> omega
    rw [he]
    field_simp
    ring
  next h =>
    have he : (↑(i+k).val : ℝ) = (i.val : ℝ)+k.val := by
      rw [← Nat.cast_add]
      congr 1
      rw [Fin.lt_def, Fin.val_add_eq_ite] at h
      rw [Fin.val_add_eq_ite]
      split at h <;> split <;> omega
    rw [he]
    ring

theorem forwardGap_range {T : Fin d → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1)
    (ho : Monotone T) (k i : Fin d) :
    forwardGap T k i ∈ Icc (0 : ℝ) 1 ∧
    boundaryCurvature (forwardGap T k i) = boundaryCurvature |T i - T (i+k)| := by
  rw [forwardGap_formula]
  split
  next h =>
    have he := ho h.le
    have hh : T i - T (i+k) ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith, by linarith [(hT i).2, (hT (i+k)).1]⟩
    rw [abs_of_nonneg hh.1, show T (i+k)-T i+1 = 1-(T i-T (i+k)) by ring,
      boundaryCurvature_complement hh]
    exact ⟨⟨by linarith [hh.2], by linarith [hh.1]⟩, rfl⟩
  next h =>
    have he := ho (le_of_not_gt h)
    rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub, add_zero]
    exact ⟨⟨sub_nonneg.mpr he, by linarith [(hT (i+k)).2, (hT i).1]⟩, rfl⟩

theorem curvature_gap_lower {T : Fin d → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1)
    (ho : Monotone T) (k : Fin d) :
    (d : ℝ)*boundaryCurvature ((k.val : ℝ)/d) ≤
      ∑ i, boundaryCurvature |T i - T (i+k)| := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h := boundaryCurvature_convex.map_sum_le (t := univ)
    (p := forwardGap T k) (w := fun _ => (1 : ℝ)/d) (fun _ _ => by positivity)
    (by simp [hd.ne']) (fun i _ => (forwardGap_range hT ho k i).1)
  simp only [smul_eq_mul, ← mul_sum, forwardGap_sum, (fun i => (forwardGap_range hT ho k i).2)] at h
  rw [one_div, inv_mul_eq_div, inv_mul_eq_div] at h
  exact (le_div_iff₀' hd).mp h

theorem curvature_pairs_nonneg {T : Fin d → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) :
    0 ≤ ∑ i, ∑ j, boundaryCurvature |T i - T j| := by
  let e := Tuple.sort T
  let U := T ∘ e
  have ho : Monotone U := Tuple.monotone_sort T
  have hu : ∀ i, U i ∈ Icc (0 : ℝ) 1 := fun i => hT (e i)
  have h := sum_le_sum (s := univ) (fun k _ => curvature_gap_lower hu ho k)
  rw [← mul_sum, sum_comm (f := fun k i => boundaryCurvature |U i - U (i+k)|)] at h
  have he : (∑ i, ∑ k, boundaryCurvature |U i - U (i+k)|) =
      ∑ i, ∑ j, boundaryCurvature |T i - T j| := by
    refine Fintype.sum_equiv e _ _ fun i => ?_
    exact ((Equiv.addLeft i).trans e).sum_comp (fun j => boundaryCurvature |T (e i) - T j|)
  rw [← he]
  exact (mul_nonneg (Nat.cast_nonneg _) (curvature_grid d)).trans h

/-- Density relative to independent uniform boundaries on the circle. -/
def circularDensity (T : Fin d → ℝ) : ℝ :=
  1 + (1/(d : ℝ)) * upperPair (fun i j => boundaryCurvature |T i - T j|)

omit [NeZero d] in
theorem curvature_pair_split (T : Fin d → ℝ) :
    (∑ i, ∑ j, boundaryCurvature |T i - T j|) =
      (d : ℝ)*boundaryCurvature 0 + 2 * upperPair (fun i j => boundaryCurvature |T i - T j|) := by
  let f (i j : Fin d) := boundaryCurvature |T i - T j| -
    if i = j then boundaryCurvature 0 else 0
  have hs (i j : Fin d) : f i j = f j i := by
    by_cases h : i = j
    · subst j
      rfl
    · simp only [f, h, Ne.symm h, ite_false, abs_sub_comm (T i) (T j)]
  have h := sum_pair_split f hs (by intro i; simp [f])
  have ht (i j : Fin d) : (if i < j then f i j else 0) =
      if i < j then boundaryCurvature |T i - T j| else 0 := by
    split
    next h => simp [f,h.ne]
    next => rfl
  simp only [ht] at h
  simp only [f, sum_sub_distrib, sum_ite_eq, Finset.mem_univ, ite_true, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h
  simp only [upperPair]
  linarith

theorem circularDensity_nonneg {T : Fin d → ℝ} (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) :
    0 ≤ circularDensity T := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h := curvature_pairs_nonneg hT
  rw [curvature_pair_split] at h
  have hc : boundaryCurvature 0 ≤ 2 := by
    rw [boundaryCurvature, zero_sub, centeredCurvature_neg half_mem]
    exact centeredCurvature_half_le
  rw [circularDensity, one_div, inv_mul_eq_div]
  field_simp
  linarith [mul_le_mul_of_nonneg_left hc hd.le]

end Vienna27B.RationalCertificate
