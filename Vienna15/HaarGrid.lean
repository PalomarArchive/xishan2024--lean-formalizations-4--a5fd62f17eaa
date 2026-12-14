module

public import Vienna15.HaarMoment
public import Vienna15.ProductMomentUpper

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace Vienna15

variable {m n k : ℕ}

def normalizedHaarMoment (s : LocalPair m n → ℝ) (A : MomentGrid m n k) : ℝ :=
  haarMoment s (gridGram A) k / (productMoment k (gridMatrix A) : ℝ)

def haarGridAverage (s : LocalPair m n → ℝ) (k : ℕ) : ℝ :=
  (∑ A : MomentGrid m n k, normalizedHaarMoment s A) / gridSize (m*n) k

theorem grid_productMoment_pos (A : MomentGrid m n k) :
    (0 : ℝ) < productMoment k (gridMatrix A) := by
  exact_mod_cast productMoment_pos k _ (gridMatrix_ne_zero A)

variable (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)

include hs

theorem normalizedHaarMoment_nonneg (A : MomentGrid m n k) : 0 ≤ normalizedHaarMoment s A :=
  div_nonneg (haarMoment_nonneg s hs _ (gridGram_psd A) k) (grid_productMoment_pos A).le

theorem normalizedHaarMoment_le (hm : 0 < m) (hn : 0 < n) (A : MomentGrid m n k) :
    normalizedHaarMoment s A ≤ robustnessFactor s ^ k := by
  obtain ⟨hc,a,b,ha,hb,he⟩ := productSupport_max hm hn (gridGram A)
  have h0 : 0 ≤ productSupport (gridGram A) := by
    rw [← he]
    exact psd_trace_nonneg (gridGram_psd A)
      (posSemidef_vecMulVec_self_star (productVector a b))
  have ht := haarMoment_le s hs _ (gridGram_psd A) k
    (fun U => orbit_expectation_bound s hs U (gridGram_psd A) hc h0)
  rw [mul_pow] at ht
  exact (div_le_iff₀ (grid_productMoment_pos A)).mpr
    (ht.trans (mul_le_mul_of_nonneg_left (productMoment_bounds hm hn A).1
      (pow_nonneg (zero_le_one.trans (one_le_robustnessFactor s hs)) _)))

theorem haarGridAverage_upper (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    haarGridAverage s k ≤ robustnessFactor s ^ k := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun A _ =>
    normalizedHaarMoment_le (k := k) s hs hm hn A
  rw [Finset.sum_const, Finset.card_univ, momentGrid_card, nsmul_eq_mul] at h
  exact (div_le_iff₀' (Nat.cast_pos.mpr (gridSize_pos (Nat.mul_pos hm hn) hk))).mpr h

theorem exists_large_normalizedHaarMoment (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    ∃ A : MomentGrid m n k, robustnessFactor s ^ k ≤
      (4 * (momentB m n k : ℝ) * momentC m n k) * normalizedHaarMoment s A := by
  obtain ⟨A,U,c,hc,hA,hr⟩ := grid_ratio_lower s hs hk
  have ht := haarMoment_pointwise s hs _ (gridGram_psd A) U k
  have hd := productMoment_upper hm hn A hA
  have hpos := grid_productMoment_pos A
  refine ⟨A,?_⟩
  rw [normalizedHaarMoment, ← mul_div_assoc, le_div_iff₀ hpos]
  calc
    _ ≤ robustnessFactor s ^ k * (momentC m n k * c^k) :=
      mul_le_mul_of_nonneg_left hd (pow_nonneg (zero_le_one.trans
        (one_le_robustnessFactor s hs)) k)
    _ = momentC m n k * (robustnessFactor s ^ k * c^k) := by ring
    _ ≤ momentC m n k * (4 * (momentB m n k * haarMoment s (gridGram A) k)) :=
      mul_le_mul_of_nonneg_left (hr.trans (mul_le_mul_of_nonneg_left ht (by norm_num)))
        (Nat.cast_nonneg _)
    _ = _ := by ring

theorem haarGridAverage_lower (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    robustnessFactor s ^ k / momentFactor m n k ≤ haarGridAverage s k := by
  obtain ⟨A,hA⟩ := exists_large_normalizedHaarMoment s hs hm hn hk
  have hsum := Finset.single_le_sum (f := normalizedHaarMoment (k := k) s)
    (fun Z _ => normalizedHaarMoment_nonneg s hs Z) (Finset.mem_univ A)
  have hgrid : (0 : ℝ) < gridSize (m*n) k :=
    Nat.cast_pos.mpr (gridSize_pos (Nat.mul_pos hm hn) hk)
  rw [haarGridAverage, div_le_div_iff₀
    (Nat.cast_pos.mpr (momentFactor_pos hm hn hk)) hgrid, momentFactor]
  push_cast
  refine (mul_le_mul_of_nonneg_right (hA.trans
    (mul_le_mul_of_nonneg_left hsum (by positivity))) hgrid.le).trans_eq ?_
  ring

theorem haarGridAverage_bounds (hm : 0 < m) (hn : 0 < n) (hk : 1 ≤ k) :
    robustnessFactor s ^ k / momentFactor m n k ≤ haarGridAverage s k ∧
    haarGridAverage s k ≤ robustnessFactor s ^ k :=
  ⟨haarGridAverage_lower s hs hm hn hk,haarGridAverage_upper s hs hm hn hk⟩

end Vienna15
