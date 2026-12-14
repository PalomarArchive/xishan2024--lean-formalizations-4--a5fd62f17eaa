module

public import Vienna27B.SortedArcs

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Finset

namespace Vienna27B.RationalCertificate

variable {r m : ℕ} {x : ℝ} {T : Fin r → ℝ}

def sectionMass (T : Fin r → ℝ) (m : ℕ) (x : ℝ) :=
  ∫ s in Ioc (0 : ℝ) (1-x), if arcCount s (s+x) T = m then (1 : ℝ) else 0

def sectionSet (A : OrderedArcs (r+1)) (i j : Fin (r+1)) (x : ℝ) :=
  Ioc (A.lower i) (A.upper i) ∩ Ioc (A.lower j-x) (A.upper j-x)

theorem sectionSet_mem {A : OrderedArcs (r+1)} {i j : Fin (r+1)} {s x : ℝ} :
    s ∈ sectionSet A i j x ↔ s ∈ A.interval i ∧ s+x ∈ A.interval j := by
  simp only [sectionSet, OrderedArcs.interval, mem_inter_iff, Set.mem_Ioc, sub_lt_iff_lt_add,
    le_sub_iff_add_le]

theorem sectionSet_measurable (A : OrderedArcs (r+1)) (i j : Fin (r+1)) (x : ℝ) :
    MeasurableSet (sectionSet A i j x) :=
  measurableSet_Ioc.inter measurableSet_Ioc

theorem sectionSet_subset (A : OrderedArcs (r+1)) (i j : Fin (r+1)) (x : ℝ) :
    sectionSet A i j x ⊆ Ioc 0 (1-x) := by
  intro s hs
  obtain ⟨h₁,h₂⟩ := sectionSet_mem.mp hs
  exact ⟨(A.interval_subset i h₁).1, le_sub_iff_add_le.mpr (A.interval_subset j h₂).2⟩

def arcLength (A : OrderedArcs (r+1)) (i j : Fin (r+1)) (x : ℝ) :=
  rectangleSectionLength (A.lower i) (A.upper i) (A.lower j) (A.upper j) x

def cellIndicator (A : OrderedArcs (r+1)) (m : ℕ) (x : ℝ) (i j : Fin (r+1)) (s : ℝ) :=
  (sectionSet A i j x).indicator (fun _ => if i.val + m = j.val then (1 : ℝ) else 0) s

theorem cellIndicator_integrable (A : OrderedArcs (r+1)) (m : ℕ) (x : ℝ) (i j : Fin (r+1)) :
    IntegrableOn (cellIndicator A m x i j) (Ioc 0 (1-x)) :=
  by
    unfold cellIndicator
    exact (show Integrable (fun _ : ℝ => if i.val + m = j.val then (1 : ℝ) else 0)
      (volume.restrict (Ioc 0 (1-x))) from integrable_const _).indicator
      (sectionSet_measurable A i j x)

theorem cellIndicator_integral (A : OrderedArcs (r+1)) (m : ℕ) (x : ℝ) (i j : Fin (r+1)) :
    (∫ s in Ioc (0 : ℝ) (1-x), cellIndicator A m x i j s) =
      if i.val+m = j.val then arcLength A i j x else 0 := by
  unfold cellIndicator
  rw [integral_indicator (sectionSet_measurable A i j x),
    Measure.restrict_restrict_of_subset (sectionSet_subset _ _ _ _), setIntegral_const,
    Measure.real, sectionSet, rectangleSection_realVolume, smul_eq_mul]
  simp only [arcLength, mul_ite, mul_one, mul_zero]

theorem sectionMass_eq (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) (m : ℕ) :
    sectionMass T m x =
      ∑ i : Fin (r+1), ∑ j : Fin (r+1),
        if i.val+m = j.val then arcLength (cutPartition hT) i j x else 0 := by
  let A := cutPartition hT
  have ht : sectionMass T m x =
      ∫ s in Ioc (0 : ℝ) (1-x), ∑ i, ∑ j, cellIndicator A m x i j s := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc,
      ae_restrict_of_ae (index_arcCount T hx.1.le)] with s hs he
    have hi : s ∈ A.interval (boundaryIndex T s) :=
      cutPartition_mem hT ⟨hs.1, by linarith [hs.2,hx.1]⟩
    have hj : s+x ∈ A.interval (boundaryIndex T (s+x)) :=
      cutPartition_mem hT ⟨by linarith [hs.1,hx.1], by linarith [hs.2]⟩
    rw [sum_eq_single (boundaryIndex T s)]
    · rw [sum_eq_single (boundaryIndex T (s+x))]
      · unfold cellIndicator
        rw [indicator_of_mem (sectionSet_mem.mpr ⟨hi,hj⟩), ← he]
        simp [Nat.add_left_cancel_iff,eq_comm]
      · intro j _ hj'
        exact indicator_of_notMem (fun h => hj' (A.mem_interval_unique (sectionSet_mem.mp h).2 hj)) _
      · simp
    · intro i _ hi'
      exact sum_eq_zero fun j _ =>
        indicator_of_notMem (fun h => hi' (A.mem_interval_unique (sectionSet_mem.mp h).1 hi)) _
    · simp
  rw [ht, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    cellIndicator_integrable A m x i j))]
  simp_rw [integral_finsetSum _ (fun j _ => cellIndicator_integrable A m x _ j),
    cellIndicator_integral]
  rfl

theorem sectionMass_bound (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (hm : 1 ≤ m) : ‖sectionMass T m x‖ ≤ ((r : ℝ)+1)^2 * min x (1-x) := by
  let A := cutPartition hT
  rw [sectionMass_eq hT hx, Real.norm_eq_abs]
  have hp : 0 ≤ min x (1-x) := le_min hx.1.le (sub_nonneg.mpr hx.2.le)
  calc
    _ ≤ ∑ i : Fin (r+1), ∑ j : Fin (r+1), |if i.val+m = j.val then arcLength A i j x else 0| :=
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin (r+1), ∑ _j : Fin (r+1), min x (1-x) := by
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      split
      next h =>
        have hij : i < j := by omega
        rw [arcLength, abs_of_nonneg (rectangleSectionLength_nonneg ..)]
        exact rectangleSectionLength_le (A.lower_nonneg i) (A.ordered i j hij)
          (A.upper_le_one j) hx.1.le hx.2.le
      next => simpa using hp
    _ = _ := by simp [pow_two,mul_assoc]

end Vienna27B.RationalCertificate
