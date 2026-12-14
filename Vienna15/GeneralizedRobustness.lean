module

public import Vienna15.RobustnessBounds

@[expose] public section

noncomputable section
open Matrix Set
open scoped ComplexOrder
namespace Vienna15

variable {m n : ℕ}

def noiseAmounts (ρ : PairOperator m n) : Set ℝ :=
  {r | 0 ≤ r ∧ ∃ τ : PairOperator m n, τ.PosSemidef ∧ τ.trace = 1 ∧
    ∃ σ ∈ separableStates m n, ρ + r • τ = (1 + r) • σ}

def generalizedRobustness (ρ : PairOperator m n) := sInf (noiseAmounts ρ)

theorem majorant_one_iff (ρ : PairOperator m n) (hρ : ρ.trace = 1) :
    SeparableMajorant ρ 1 ↔ ρ ∈ separableStates m n := by
  constructor
  · rintro ⟨σ,hσ,h⟩
    rw [one_smul] at h
    have he := h.trace_eq_zero_iff.mp (by rw [trace_sub, separable_trace hσ, hρ, sub_self])
    rwa [← sub_eq_zero.mp he]
  · intro h
    exact ⟨ρ,h,by rw [one_smul, sub_self]; exact PosSemidef.zero⟩

theorem noiseAmounts_iff (ρ : PairOperator m n) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) (r : ℝ) :
    r ∈ noiseAmounts ρ ↔ 0 ≤ r ∧ SeparableMajorant ρ (1 + r) := by
  constructor
  · rintro ⟨hr,τ,ht,_,σ,hσ,he⟩
    exact ⟨hr,σ,hσ,by rw [← he, add_sub_cancel_left]; exact ht.smul hr⟩
  rintro ⟨hr,h⟩
  refine ⟨hr,?_⟩
  rcases hr.eq_or_lt with h0 | hp
  · subst r
    rw [add_zero, majorant_one_iff ρ htr] at h
    exact ⟨ρ,hρ,htr,ρ,h,by simp⟩
  obtain ⟨σ,hσ,hd⟩ := h
  refine ⟨r⁻¹ • ((1 + r) • σ - ρ),hd.smul (inv_nonneg.mpr hr),?_,σ,hσ,?_⟩
  · rw [trace_smul, trace_sub, trace_smul, separable_trace hσ, htr,
      Complex.real_smul, Complex.real_smul, mul_one, Complex.ofReal_add, Complex.ofReal_one,
      add_sub_cancel_left, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hp.ne')]
  · rw [smul_inv_smul₀ hp.ne', add_sub_cancel]

theorem noiseAmounts_closed (ρ : PairOperator m n) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : IsClosed (noiseAmounts ρ) := by
  have he : noiseAmounts ρ = {r : ℝ | 0 ≤ r ∧
      ∀ (X : PairOperator m n) (c : ℝ), X.PosSemidef → ProductBound X c →
        traceFunctional X ρ ≤ (1 + r) * c} := by
    ext r
    rw [noiseAmounts_iff ρ hρ htr]
    exact and_congr_right fun hr =>
      separableMajorant_iff ρ hρ.isHermitian _ (by linarith)
  rw [he, ofPred_and]
  apply IsClosed.inter (isClosed_le continuous_const continuous_id)
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro X
  apply isClosed_iInter
  intro c
  apply isClosed_iInter
  intro _
  apply isClosed_iInter
  intro _
  exact isClosed_le continuous_const ((continuous_const.add continuous_id).mul continuous_const)

theorem generalizedRobustness_nonneg (ρ : PairOperator m n) : 0 ≤ generalizedRobustness ρ :=
  Real.sInf_nonneg fun _ h => h.1

theorem robustness_le_of_majorant {ρ : PairOperator m n} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) {t : ℝ} (ht : 1 ≤ t) (h : SeparableMajorant ρ t) :
    1 + generalizedRobustness ρ ≤ t := by
  have hh : t - 1 ∈ noiseAmounts ρ := (noiseAmounts_iff ρ hρ htr _).mpr
    ⟨sub_nonneg.mpr ht, by rwa [add_sub_cancel]⟩
  exact (le_sub_iff_add_le'.mp (csInf_le (show BddBelow (noiseAmounts ρ) from
    ⟨0, fun _ h => h.1⟩) hh))

variable (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) (U : GlobalUnitary m n)

def robustnessFactor :=
  1 + sSup (Set.range fun V : GlobalUnitary m n => generalizedRobustness (orbitState s V))

include hs in
theorem orbit_noise_nonempty : (noiseAmounts (orbitState s U)).Nonempty :=
  ⟨(↑(m*n) : ℝ) - 1, (noiseAmounts_iff _ (orbitState_psd s hs U) (orbit_trace_one s hs U) _).mpr
    ⟨sub_nonneg.mpr (by exact_mod_cast spectrum_dim_pos s hs),
      by rw [add_sub_cancel]; exact orbitState_dimension_majorant s hs U⟩⟩

include hs in
theorem orbit_optimal_majorant : SeparableMajorant (orbitState s U)
    (1 + generalizedRobustness (orbitState s U)) := by
  have hρ := orbitState_psd s hs U
  have ht : (orbitState s U).trace = 1 := orbit_trace_one s hs U
  exact ((noiseAmounts_iff _ hρ ht _).mp ((noiseAmounts_closed _ hρ ht).csInf_mem
    (orbit_noise_nonempty s hs U) ⟨0,fun _ h => h.1⟩)).2

include hs in
theorem orbit_robustness_le_dim :
    1 + generalizedRobustness (orbitState s U) ≤ (↑(m*n) : ℝ) :=
  robustness_le_of_majorant (orbitState_psd s hs U) (orbit_trace_one s hs U)
    (by exact_mod_cast spectrum_dim_pos s hs) (orbitState_dimension_majorant s hs U)

include hs in
theorem orbit_robustness_le_factor :
    1 + generalizedRobustness (orbitState s U) ≤ robustnessFactor s := by
  unfold robustnessFactor
  apply add_le_add_right
  refine le_csSup ⟨(↑(m*n) : ℝ),?_⟩ ⟨U,rfl⟩
  rintro _ ⟨V,rfl⟩
  linarith [orbit_robustness_le_dim s hs V]

include hs in
theorem one_le_robustnessFactor : 1 ≤ robustnessFactor s :=
  (le_add_of_nonneg_right (generalizedRobustness_nonneg _)).trans
    (orbit_robustness_le_factor s hs 1)

theorem robustnessFactor_le {t : ℝ}
    (h : ∀ V : GlobalUnitary m n, 1 + generalizedRobustness (orbitState s V) ≤ t) :
    robustnessFactor s ≤ t := by
  unfold robustnessFactor
  rw [← le_sub_iff_add_le']
  apply csSup_le (range_nonempty _)
  rintro _ ⟨V,rfl⟩
  exact le_sub_iff_add_le'.mpr (h V)

include hs in
theorem robustnessFactor_eq_one_iff : robustnessFactor s = 1 ↔ AbsolutelySeparable s := by
  constructor
  · intro h V
    have he := le_antisymm ((orbit_robustness_le_factor s hs V).trans_eq h)
      (le_add_of_nonneg_right (generalizedRobustness_nonneg _))
    have hm := orbit_optimal_majorant s hs V
    rw [he] at hm
    exact (majorant_one_iff (orbitState s V) (orbit_trace_one s hs V)).mp hm
  · intro h
    refine le_antisymm (robustnessFactor_le s fun V => ?_) (one_le_robustnessFactor s hs)
    exact robustness_le_of_majorant (orbitState_psd s hs V) (orbit_trace_one s hs V)
      le_rfl ((majorant_one_iff _ (orbit_trace_one s hs V)).mpr (h V))

end Vienna15
