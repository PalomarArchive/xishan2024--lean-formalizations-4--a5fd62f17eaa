module

public import Vienna27B.LargeSeries
public import Vienna27B.Rigidity

@[expose] public section

noncomputable section

open scoped BigOperators

namespace Vienna27B

open RationalCertificate

/-- Equation (9), with the errors expanded as in (11). -/
def partitionEstimate {n d : ℕ} [NeZero d] (P : Strategy n d) : Prop :=
  ∃ s : Fin d → ℝ, (∀ j k : Fin d, s (j-k) = s (k-j)) ∧
    (∀ m : Fin d, m ≠ 0 → 1/(3*((d : ℝ)+1)) ≤ s m) ∧
    weightedFiniteLoss P (fun m => seriesError d m.val + s m) /
      (2 * (d : ℝ)^2) ≤ scaledBellGap P

theorem uniform_cost_of_partitionEstimate {n d : ℕ} [NeZero d] (hn : 0 < n)
    (hd : 2 ≤ d) (P : Strategy n d) (h : partitionEstimate P) :
    (1 / (8 * (d : ℝ)^2 * (d + 1))) *
      (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
        scaledBellGap P := by
  obtain ⟨s, hs, hb, hP⟩ := h
  exact uniform_cost_of_partition_margin hn P (fun m => seriesError d m.val) s hs hP
    (cyclicSkew_of_margin _ _ (fun _ hm hk => series_margin hd hm hk) hb)

theorem theoremOne_of_partitionEstimate
    (h : ∀ {n d : ℕ} [NeZero d], 0 < n → 2 ≤ d → ∀ P : Strategy n d,
      partitionEstimate P) : TheoremOne := by
  apply theoremOne_of_uniform_cost
  intro n d hn hd P
  let : NeZero d := ⟨by omega⟩
  exact uniform_cost_of_partitionEstimate hn hd P (h hn hd P)

end Vienna27B
