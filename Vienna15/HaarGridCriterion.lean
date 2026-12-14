module

public import Vienna15.HaarGrid

@[expose] public section

noncomputable section
open Filter
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
  (hm : 0 < m) (hn : 0 < n)

include hs hm hn

theorem eventually_haarGridAverage_gt_one (h : ¬ AbsolutelySeparable s) :
    ∀ᶠ k : ℕ in atTop, 1 < haarGridAverage s k := by
  have hr : 1 < robustnessFactor s := lt_of_le_of_ne (one_le_robustnessFactor s hs)
    (fun he => h ((robustnessFactor_eq_one_iff s hs).mp he.symm))
  filter_upwards [eventual_momentFactor_lt_pow hm hn hr,eventually_ge_atTop 1] with k hk hpos
  apply lt_of_lt_of_le _ (haarGridAverage_lower s hs hm hn hpos)
  rwa [one_lt_div (Nat.cast_pos.mpr (momentFactor_pos hm hn hpos))]

theorem haarGridAverage_criterion :
    AbsolutelySeparable s ↔ ∀ k : ℕ, 1 ≤ k → haarGridAverage s k ≤ 1 := by
  constructor
  · intro h k hk
    have ht := haarGridAverage_upper s hs hm hn hk
    rwa [(robustnessFactor_eq_one_iff s hs).mpr h, one_pow] at ht
  · intro h
    by_contra hnsep
    obtain ⟨k,hk,ht⟩ := ((eventually_ge_atTop 1).and
      (eventually_haarGridAverage_gt_one s hs hm hn hnsep)).exists
    exact (h k hk).not_gt ht

end Vienna15
