module

public import Vienna15.RobustnessSigns
public import Vienna15.MomentGrowth

@[expose] public section

noncomputable section
open Filter
open scoped Classical
namespace Vienna15

variable {m n k : ℕ}

def margin (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem margin_pos (j : ℕ) : 0 < margin j := by unfold margin; positivity

theorem integer_margin_test (m n j k : ℕ) :
    momentFactor m n k * (j+1)^k < (j+2)^k ↔
      (momentFactor m n k : ℝ) < (1 + margin j)^k := by
  have he : 1 + margin j = ((j : ℝ) + 2) / ((j : ℝ) + 1) := by
    unfold margin
    field_simp
    ring
  rw [he, div_pow, lt_div_iff₀ (by positivity)]
  norm_cast

variable (s : LocalPair m n → ℝ)

/-- Each candidate degree requires only integer arithmetic and the signs
of the symmetric polynomial coefficients at rational multiples of the spectrum. -/
def stoppingTest (k : ℕ) : Prop :=
  1 ≤ k ∧ (spectralSignCriterion (spectralPolynomial m n) s ∨
    ∃ j ≤ k, ¬ spectralSignCriterion (spectralPolynomial m n) ((1 + margin j)⁻¹ • s) ∧
      momentFactor m n k * (j+1)^k < (j+2)^k)

variable (hs : ProbabilitySpectrum s)

include hs in
theorem margin_test_iff (j : ℕ) :
    (¬ spectralSignCriterion (spectralPolynomial m n) ((1 + margin j)⁻¹ • s)) ↔
      1 + margin j < robustnessFactor s := by
  have hp := add_pos zero_lt_one (margin_pos j)
  rw [scaled_spectralSignCriterion s hs (inv_pos.mpr hp), inv_mul_le_iff₀ hp, mul_one, not_le]

include hs in
theorem exists_stoppingTest : ∃ k, stoppingTest s k := by
  by_cases h : AbsolutelySeparable s
  · exact ⟨1,le_rfl,Or.inl ((absoluteSeparability_iff_signVariations s hs).mp h)⟩
  have hr : 1 < robustnessFactor s := lt_of_le_of_ne (one_le_robustnessFactor s hs)
    (fun he => h ((robustnessFactor_eq_one_iff s hs).mp he.symm))
  obtain ⟨j,hj⟩ := exists_nat_one_div_lt (sub_pos.mpr hr)
  have hg : 1 + margin j < robustnessFactor s := by unfold margin; linarith
  have hmn := spectrum_dim_pos s hs
  have hm : 0 < m := Nat.pos_of_mul_pos_right hmn
  have hn : 0 < n := Nat.pos_of_mul_pos_left hmn
  have hpow := eventual_momentFactor_lt_pow hm hn (lt_add_of_pos_right 1 (margin_pos j))
  obtain ⟨k,hk,hjk,ht⟩ := ((eventually_ge_atTop 1).and ((eventually_ge_atTop j).and hpow)).exists
  exact ⟨k,hk,Or.inr ⟨j,hjk,(margin_test_iff s hs j).mpr hg,
    (integer_margin_test m n j k).mpr ht⟩⟩

/-- First successful candidate in the search by natural degree. -/
def stoppingDegree (hs : ProbabilitySpectrum s) : ℕ :=
  Nat.find (exists_stoppingTest s hs)

include hs

theorem stoppingDegree_spec : stoppingTest s (stoppingDegree s hs) :=
  Nat.find_spec (exists_stoppingTest s hs)

theorem stoppingDegree_min {k : ℕ} (hk : k < stoppingDegree s hs) : ¬ stoppingTest s k :=
  Nat.find_min (exists_stoppingTest s hs) hk

theorem stoppingDegree_gap :
    1 ≤ stoppingDegree s hs ∧
    (robustnessFactor s = 1 ∨
      (momentFactor m n (stoppingDegree s hs) : ℝ) < robustnessFactor s ^ stoppingDegree s hs) := by
  obtain ⟨hk,hh⟩ := stoppingDegree_spec s hs
  refine ⟨hk,?_⟩
  rcases hh with h | ⟨j,_,hj,he⟩
  · exact Or.inl ((robustnessFactor_eq_one_iff s hs).mpr
      ((absoluteSeparability_iff_signVariations s hs).mpr h))
  · exact Or.inr (((integer_margin_test _ _ _ _).mp he).trans_le
      (pow_le_pow_left₀ (add_pos zero_lt_one (margin_pos j)).le
        ((margin_test_iff s hs j).mp hj).le _))

end Vienna15
