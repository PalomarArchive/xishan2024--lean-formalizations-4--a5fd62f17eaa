module

public import Vienna27B.SectionScore
public import Vienna27B.SectionExpectation

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory Finset

namespace Vienna27B

open RationalCertificate

variable {r n d m : ℕ} {T : Fin r → ℝ}

theorem sum_by_separation (d : ℕ) (f : ℕ → Fin d → Fin d → ℝ) :
    (∑ m ∈ Finset.Ico 1 d, ∑ i, ∑ j, if i.val+m = j.val then f m i j else 0) =
      ∑ i, ∑ j ∈ Finset.Ioi i, f (j.val-i.val) i j := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, show Finset.Ioi i = Finset.univ.filter (fun j => i < j) by ext; simp,
    sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i < j
  · rw [ite_eq_left h, sum_eq_single_of_mem (j.val-i.val)
      (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)]
    · rw [ite_eq_left (by omega)]
    · intro k _ hne
      rw [ite_eq_right (by omega)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun k hk => ite_eq_right ?_
    have := (Finset.mem_Ico.mp hk).1
    omega

theorem arcLength_score_integrable (A : OrderedArcs (r+1)) {i j : Fin (r+1)}
    (hij : i < j) (z : ℂ) :
    IntegrableOn (fun x => arcLength A i j x * sectionScore z x) (Ioo (0 : ℝ) 1) := by
  have hm : Measurable (arcLength A i j) := (continuous_rectangleSectionLength ..).measurable
  refine (integrable_const ((‖1-z.re‖ + ‖z.im‖)/2)).mono'
    ((hm.mul (sectionScore_measurable z)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
  rw [norm_mul, arcLength, Real.norm_eq_abs, abs_of_nonneg (rectangleSectionLength_nonneg ..)]
  exact (mul_le_mul_of_nonneg_right (rectangleSectionLength_le (A.lower_nonneg i)
    (A.ordered i j hij) (A.upper_le_one j) hx.1.le hx.2.le) (norm_nonneg _)).trans
      (sectionScore_bound z x hx)

theorem section_integral_eq (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1) (hm : 1 ≤ m) (z : ℂ) :
    (∫ x in Ioo (0 : ℝ) 1, sectionMass T m x * sectionScore z x) =
      ∑ i, ∑ j, if i.val+m = j.val then
        ∫ x in Ioo (0 : ℝ) 1, arcLength (cutPartition hT) i j x * sectionScore z x
        else 0 := by
  let A := cutPartition hT
  let f := fun (i j : Fin (r+1)) (x : ℝ) =>
    if i.val+m = j.val then arcLength A i j x * sectionScore z x else 0
  have hi (i j : Fin (r+1)) : IntegrableOn (f i j) (Ioo (0 : ℝ) 1) := by
    unfold f
    by_cases h : i.val+m = j.val
    · simp only [h, ite_true]
      exact arcLength_score_integrable A (by omega) z
    · simp only [h, ite_false]
      exact integrable_zero _ _ _
  have he : (∫ x in Ioo (0 : ℝ) 1, sectionMass T m x * sectionScore z x) =
      ∫ x in Ioo (0 : ℝ) 1, ∑ i, ∑ j, f i j x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    simp only [sectionMass_eq hT hx, sum_mul, ite_mul, zero_mul, f, A]
  rw [he, integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i.val+m = j.val <;> simp [f, h, A]

def separationCorrelation [NeZero d] (P : Strategy n d) (m : ℕ) :=
  normalizedCorrelation P 0 (Fin.ofNat d m)

theorem separationCorrelation_eq [NeZero d] (hd : 2 ≤ d) (P : Strategy n d)
    {i j : Fin d} (h : i < j) :
    separationCorrelation P (j.val-i.val) = normalizedCorrelation P i j := by
  rw [separationCorrelation, normalizedCorrelation_sub hd P h.le, ← Fin.sub_val_of_le h.le,
    Fin.ofNat_val_eq_self]

def sectionLoss (T : Fin r → ℝ) (P : Strategy n (r+1)) (m : ℕ) :=
  ∫ x in Ioo (0 : ℝ) 1, sectionMass T m x * sectionScore (separationCorrelation P m) x

theorem sectionLoss_sum (hr : 1 ≤ r) (hT : ∀ i, T i ∈ Icc (0 : ℝ) 1)
    (P : Strategy n (r+1)) :
    (∑ m ∈ Finset.Ico 1 (r+1), sectionLoss T P m) = partitionLoss (cutPartition hT) P := by
  let f := fun m (i j : Fin (r+1)) =>
    ∫ x in Ioo (0 : ℝ) 1, arcLength (cutPartition hT) i j x *
      sectionScore (separationCorrelation P m) x
  refine Eq.trans ?_ ((sum_by_separation (r+1) f).trans ?_)
  · exact sum_congr rfl fun m hm => section_integral_eq hT (Finset.mem_Ico.mp hm).1 _
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
    simp only [f, separationCorrelation_eq (by omega : 2 ≤ r+1) P (Finset.mem_Ioi.mp hj),
      arcLength, sectionScore, sigma, one_div]

end Vienna27B
