module

public import Vienna15.HaarGridCriterion
public import Vienna15.StoppingSigns

@[expose] public section

noncomputable section
namespace Vienna15

variable {m n : ℕ}

theorem haarGridAverage_stopping (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) :
    AbsolutelySeparable s ↔ haarGridAverage s (stoppingDegree s hs) ≤ 1 := by
  have hmn := spectrum_dim_pos s hs
  have hm : 0 < m := Nat.pos_of_mul_pos_right hmn
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn
  obtain ⟨hk,hg⟩ := stoppingDegree_gap s hs
  refine ⟨fun h => (haarGridAverage_criterion s hs hm hn).mp h _ hk,fun h => ?_⟩
  rcases hg with he | hlt
  · exact (robustnessFactor_eq_one_iff s hs).mp he
  · have hgt := (one_lt_div (Nat.cast_pos.mpr (momentFactor_pos hm hn hk))).mpr hlt
    exact (h.not_gt (hgt.trans_le (haarGridAverage_lower s hs hm hn hk))).elim

end Vienna15
