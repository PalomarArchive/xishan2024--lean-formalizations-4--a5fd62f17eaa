module

public import Vienna15.ScaledWitness
public import Vienna15.SpectralTheorem

@[expose] public section

noncomputable section
open Filter Matrix
open scoped Topology Classical
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ)

variable (hs : ProbabilitySpectrum s) {r : ℝ} (hr : 0 < r)

include hs hr

theorem eventual_scaled_orbitCount_zero :
    ∀ᶠ η : ℝ in 𝓝[>] 0, orbitCount (r • s) η = 0 ↔ r * robustnessFactor s ≤ 1 := by
  by_cases h : r * robustnessFactor s ≤ 1
  · filter_upwards with η
    refine iff_of_true ?_ h
    apply Finset.sum_eq_zero
    intro π _
    by_contra hn
    obtain ⟨g,x,hx⟩ := (totalOuterCount_pos ((r • s) ∘ π) η).mp (Nat.pos_of_ne_zero hn)
    exact h.not_gt (lt_of_permuted_scaled_omega s hs hr π ⟨x.val,hx⟩)
  have h0 : ∀ i, 0 ≤ (r • s) i := fun i => mul_nonneg hr.le (hs.1 i)
  filter_upwards [eventually_totalOuterCount_pos_of_nonneg _ h0
    (scaled_omega_of_lt s hs (lt_of_not_ge h))] with η hη
  refine iff_of_false ?_ h
  have hh := Finset.single_le_sum (f := fun π : Equiv.Perm (LocalPair m n) =>
    totalOuterCount ((r • s) ∘ π) η) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Equiv.refl _))
  exact (hη.trans_le hh).ne'

/-- The same symmetric characteristic polynomial compares the robustness
factor with any strictly positive threshold. -/
theorem scaled_spectralSignCriterion :
    spectralSignCriterion (spectralPolynomial m n) (r • s) ↔ r * robustnessFactor s ≤ 1 := by
  obtain ⟨η,hη,hcount,hcriterion⟩ := ((eventually_mem_set.mpr
    (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).and
      ((eventual_scaled_orbitCount_zero s hs hr).and
        (eventual_spectral_signature (r • s)))).exists
  have h0 : ∀ i, 0 ≤ (r • s) i := fun i => mul_nonneg hr.le (hs.1 i)
  obtain ⟨ε,he,hc⟩ := (hcriterion.and (spectralMatrix_count_of_nonneg _ h0 η hη)).exists
  have ht : (2 * ((innerT m n).factorial : ℤ)) ≠ 0 :=
    mul_ne_zero (by decide) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [he, hc, mul_eq_zero, or_iff_left ht, Nat.cast_eq_zero, hcount]

end Vienna15
