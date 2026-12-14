module

public import Vienna27B.StripIntegral

@[expose] public section

noncomputable section

open Complex Set Filter Polynomial
open scoped Real Topology ContinuousMap

namespace Vienna27B

theorem contraction_of_reciprocal {c : ℝ} (hc : 0 < c) {w : ℂ} (hw : c ≤ w⁻¹.re) :
    ‖1 - c*w‖ < 1 := by
  have hw' : w ≠ 0 := by
    intro h
    rw [h, inv_zero, zero_re] at hw
    exact hc.not_ge hw
  have hp := Complex.normSq_pos.mpr hw'
  rw [Complex.inv_re, le_div_iff₀ hp] at hw
  apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_mul,
    Complex.normSq_ofReal, one_mul, Complex.conj_re, Complex.mul_re, ofReal_re, ofReal_im]
  nlinarith [mul_le_mul_of_nonneg_left hw hc.le, mul_pos hc (lt_of_lt_of_le (mul_pos hc hp) hw)]

variable {K : Set ℂ} [CompactSpace K]

theorem exp_apply_on (g : C(K,ℂ)) (z : K) :
    (NormedSpace.exp g) z = Complex.exp (g z) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ z)
    (ContinuousMap.evalCLM ℂ z).continuous g

theorem secant_polynomial_approximation (hne : K.Nonempty) (hk : ∀ z ∈ K, |z.re| < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℂ[X], ∀ z ∈ K, ‖stripSec z - p.eval z‖ < ε := by
  have hc : ContinuousOn stripSec K :=
    continuousOn_of_forall_continuousAt fun z hz => stripSec_continuous (hk z hz)
  have hpos (z : ℂ) (hz : z ∈ K) : 0 < (stripSec z).re := strip_secant_real_pos _ (hk z hz)
  obtain ⟨z₀,hz₀,hmin⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).exists_isMinOn
    hne (continuous_re.comp_continuousOn hc)
  let c := (stripSec z₀).re
  have hcp : 0 < c := hpos _ hz₀
  let x : C(K,ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  let S := (aeval (R := ℂ) x).range
  let T := S.topologicalClosure
  have hT : IsClosed (T : Set C(K,ℂ)) := S.isClosed_topologicalClosure
  have hx : x ∈ T := S.le_topologicalClosure (show x ∈ S from ⟨X, aeval_X x⟩)
  let w := ((π : ℂ)/2*I) • x
  have hw : w ∈ T := T.smul_mem hx _
  let g := (1/2 : ℂ) • (NormedSpace.exp w + NormedSpace.exp (-w))
  have hg : g ∈ T := T.smul_mem (T.add_mem (NormedSpace.exp_mem (R := ℂ) hT hw)
    (NormedSpace.exp_mem (R := ℂ) hT (T.neg_mem hw))) _
  have hge (z : K) : g z = cos ((π : ℂ)*z.val/2) := by
    simp only [g, ContinuousMap.smul_apply, smul_eq_mul, ContinuousMap.add_apply,
      exp_apply_on, ContinuousMap.neg_apply, w, x, ContinuousMap.coe_mk, cos, neg_mul]
    ring_nf
  let f : C(K,ℂ) := 1 - (c : ℂ) • g
  have hf : f ∈ T := T.sub_mem T.one_mem (T.smul_mem hg _)
  have hl : ‖f‖ < 1 := by
    rw [ContinuousMap.norm_lt_iff _ zero_lt_one]
    intro z
    change ‖1 - (c : ℂ) * g z‖ < 1
    rw [hge]
    exact contraction_of_reciprocal hcp (hmin z.property)
  let u := (c : ℂ) • (∑' n : ℕ, f^n)
  have hu : u ∈ T := T.smul_mem (tsum_mem hT (fun n => T.pow_mem hf n)) _
  have he (z : K) : u z = stripSec z := by
    have ht := summable_geometric_of_norm_lt_one hl
    unfold u
    rw [ContinuousMap.smul_apply, ← ContinuousMap.tsum_apply ht]
    simp only [ContinuousMap.pow_apply, smul_eq_mul]
    rw [tsum_geometric_of_norm_lt_one ((f.norm_coe_le_norm z).trans_lt hl)]
    change (c : ℂ) * (1 - (1 - (c : ℂ)*g z))⁻¹ = _
    rw [sub_sub_cancel, hge, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hcp.ne'),
      one_mul]
    rfl
  obtain ⟨v,⟨p,hp⟩,hd⟩ := Metric.mem_closure_iff.mp
    (show u ∈ closure (S : Set C(K,ℂ)) from hu) ε hε
  refine ⟨p,fun z hz => ?_⟩
  have hpe : v ⟨z,hz⟩ = p.eval z := by
    rw [← hp]
    let ev := ContinuousMap.evalAlgHom ℂ ℂ (⟨z,hz⟩ : K)
    change ev (aeval x p) = _
    rw [← AlgHom.comp_apply, ← Polynomial.aeval_algHom]
    change aeval z p = _
    simp [Polynomial.aeval_def]
  rw [dist_eq_norm] at hd
  rw [← he ⟨z,hz⟩, ← hpe]
  exact ((u-v).norm_coe_le_norm ⟨z,hz⟩).trans_lt hd

end Vienna27B
