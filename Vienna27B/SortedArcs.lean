module

public import Vienna27B.CutAverage

@[expose] public section

noncomputable section

open Set Filter MeasureTheory

namespace Vienna27B.RationalCertificate

variable {r : ℕ} {T : Fin r → ℝ}

def boundaryIndex (T : Fin r → ℝ) (s : ℝ) : Fin (r+1) :=
  ⟨(Finset.univ.filter (fun i => T i < s)).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le _ _).trans (by simp))⟩

theorem boundaryIndex_sort (T : Fin r → ℝ) (s : ℝ) :
    boundaryIndex (T ∘ Tuple.sort T) s = boundaryIndex T s := by
  apply Fin.ext
  simp only [boundaryIndex, Finset.card_filter]
  exact Equiv.sum_comp (Tuple.sort T) (fun i => if T i < s then (1 : ℕ) else 0)

def lowerBound (T : Fin r → ℝ) (i : Fin (r+1)) :=
  if h : 0 < i.val then T ⟨i.val-1, by omega⟩ else 0

def upperBound (T : Fin r → ℝ) (i : Fin (r+1)) :=
  if h : i.val < r then T ⟨i.val,h⟩ else 1

theorem bounds_ordered (ho : Monotone T) (i j : Fin (r+1)) (hij : i < j) :
    upperBound T i ≤ lowerBound T j := by
  have hi : i.val < r := by omega
  have hj : 0 < j.val := by omega
  rw [upperBound, lowerBound, dite_eq_left hi, dite_eq_left hj]
  exact ho (Fin.mk_le_mk.mpr (by omega))

theorem index_mem (ho : Monotone T) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ∈ Ioc (lowerBound T (boundaryIndex T s)) (upperBound T (boundaryIndex T s)) := by
  let i := boundaryIndex T s
  let F := Finset.univ.filter (fun j => T j < s)
  have hi : i.val = F.card := rfl
  change lowerBound T i < s ∧ s ≤ upperBound T i
  constructor
  · unfold lowerBound
    split
    next h =>
      let j : Fin r := ⟨i.val-1, by omega⟩
      change T j < s
      by_contra! hn
      have hsub : F ⊆ Finset.Iio j := by
        intro k hk
        rw [Finset.mem_Iio]
        exact lt_of_not_ge fun h => (Finset.mem_filter.mp hk).2.not_ge (hn.trans (ho h))
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iio] at hc
      change F.card ≤ i.val-1 at hc
      omega
    next => exact hs.1
  · unfold upperBound
    split
    next h =>
      let j : Fin r := ⟨i.val,h⟩
      change s ≤ T j
      by_contra! hn
      have hsub : Finset.Iic j ⊆ F := fun k hk =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_le_of_lt (ho (Finset.mem_Iic.mp hk)) hn⟩
      have hc := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hc
      change i.val+1 ≤ F.card at hc
      omega
    next => exact hs.2

def orderedOfMonotone (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) (ho : Monotone T) :
    OrderedArcs (r+1) where
  lower := lowerBound T
  upper := upperBound T
  lower_nonneg := by
    intro i
    unfold lowerBound
    split
    · exact (hT _).1
    · exact le_rfl
  upper_le_one := by
    intro i
    unfold upperBound
    split
    · exact (hT _).2
    · exact le_rfl
  ordered := bounds_ordered ho
  cover := by
    intro s hs
    have h := index_mem ho hs
    refine ⟨_, h, ?_⟩
    intro i hi
    rcases lt_trichotomy i (boundaryIndex T s) with hlt|he|hgt
    · exact False.elim (h.1.not_ge (hi.2.trans (bounds_ordered ho _ _ hlt)))
    · exact he
    · exact False.elim (hi.1.not_ge (h.2.trans (bounds_ordered ho _ _ hgt)))

def cutPartition (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) : OrderedArcs (r+1) :=
  orderedOfMonotone (T := T ∘ Tuple.sort T) (fun i => hT (Tuple.sort T i)) (Tuple.monotone_sort T)

theorem cutPartition_mem (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) {s : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) :
    s ∈ (cutPartition hT).interval (boundaryIndex T s) := by
  rw [← boundaryIndex_sort T s]
  exact index_mem (Tuple.monotone_sort T) hs

theorem index_arcCount (T : Fin r → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ᵐ s : ℝ, (boundaryIndex T s).val + arcCount s (s+x) T = (boundaryIndex T (s+x)).val := by
  have h₁ : ∀ᵐ s : ℝ, ∀ i, s ≠ T i := ae_all_iff.mpr (fun i => by simp [ae_iff])
  have h₂ : ∀ᵐ s : ℝ, ∀ i, s ≠ T i - x := ae_all_iff.mpr (fun i => by simp [ae_iff])
  filter_upwards [h₁,h₂] with s hs ht
  simp only [boundaryIndex, arcCount, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : T i < s
  · have hn : T i ∉ Ioc s (s+x) := fun he => (lt_asymm h he.1)
    simp [h,hn, show T i < s+x by linarith]
  by_cases hh : T i < s+x
  · have hi : T i ∈ Ioc s (s+x) := ⟨lt_of_le_of_ne (le_of_not_gt h) (hs i), hh.le⟩
    simp [h,hh,hi]
  · have hn : T i ∉ Ioc s (s+x) := fun he => ht i (by linarith [he.2])
    simp [hn,h,hh]

end Vienna27B.RationalCertificate
