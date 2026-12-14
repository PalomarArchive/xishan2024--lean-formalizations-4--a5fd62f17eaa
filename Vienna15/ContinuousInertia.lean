module

public import Vienna15.RealResidueInertia
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Order.OrderClosed
public import Mathlib.Topology.LocallyConstant.Basic

@[expose] public section

noncomputable section

open Filter Topology QuadraticMap

namespace Vienna15

variable {E V : Type*} [TopologicalSpace E] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The maximal positive subspace cannot shrink immediately in a continuous
family of finite-dimensional real quadratic forms. -/
theorem eventually_sigPos_le (Q : E → QuadraticForm ℝ V)
    (hQ : Continuous (fun z : E × V => Q z.1 z.2)) (a : E) :
    ∀ᶠ b in 𝓝 a, sigPos (Q a) ≤ sigPos (Q b) := by
  obtain ⟨P, hP, hp⟩ := exists_finrank_eq_sigPos_and_posDef (Q a)
  have hcont : Continuous (fun z : E × P => Q z.1 (z.2 : V)) :=
    hQ.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hpos : ∀ᶠ b in 𝓝 a, ∀ p ∈ Metric.sphere (0 : P) 1, 0 < Q b (p : V) := by
    apply (isCompact_sphere (0 : P) 1).eventually_forall_of_forall_eventually
    intro u hu
    have hnorm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hne : u ≠ 0 := by
      intro h
      simp [h] at hnorm
    have h0 : 0 < Q a (u : V) := hp u hne
    exact hcont.continuousAt.eventually (eventually_gt_nhds h0)
  filter_upwards [hpos] with b hb
  rw [← hP]
  apply le_sigPos_of_posDef (Q b)
  intro u hu
  let v : P := ‖u‖⁻¹ • u
  have hv : v ∈ Metric.sphere (0 : P) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖‖u‖⁻¹ • u‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hh := hb v hv
  change 0 < Q b (‖u‖⁻¹ • (u : V)) at hh
  rw [QuadraticMap.map_smul, smul_eq_mul] at hh
  exact pos_of_mul_pos_right hh (mul_self_nonneg _)

theorem eventually_sigNeg_le (Q : E → QuadraticForm ℝ V)
    (hQ : Continuous (fun z : E × V => Q z.1 z.2)) (a : E) :
    ∀ᶠ b in 𝓝 a, sigNeg (Q a) ≤ sigNeg (Q b) := by
  have hQ' : Continuous (fun z : E × V => (-Q z.1) z.2) := hQ.neg
  simpa only [sigPos_neg] using eventually_sigPos_le (fun x => -Q x) hQ' a

/-- When the rank is locally constant, both positive and negative indices
are locally constant as well. Rank is encoded by the radical dimension. -/
theorem eventually_inertia_eq (Q : E → QuadraticForm ℝ V)
    (hQ : Continuous (fun z : E × V => Q z.1 z.2)) (a : E)
    (hRank : ∀ᶠ b in 𝓝 a, Module.finrank ℝ (Q b).radical = Module.finrank ℝ (Q a).radical) :
    ∀ᶠ b in 𝓝 a, sigPos (Q b) = sigPos (Q a) ∧ sigNeg (Q b) = sigNeg (Q a) := by
  filter_upwards [eventually_sigPos_le Q hQ a, eventually_sigNeg_le Q hQ a, hRank]
    with b hp hn hr
  have ha := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q a)
  have hb := QuadraticForm.sigPos_add_sigNeg_add_radical (Q := Q b)
  omega


theorem inertia_constant_on_connected_parameter [PreconnectedSpace E]
    (Q : E → QuadraticForm ℝ V)
    (hQ : Continuous (fun z : E × V => Q z.1 z.2))
    (hRank : ∀ a b, Module.finrank ℝ (Q a).radical = Module.finrank ℝ (Q b).radical)
    (a b : E) :
    sigPos (Q a) = sigPos (Q b) ∧ sigNeg (Q a) = sigNeg (Q b) := by
  let F := fun x => (sigPos (Q x), sigNeg (Q x))
  have hf : IsLocallyConstant F := (IsLocallyConstant.iff_eventually_eq F).mpr (fun a => by
    filter_upwards [eventually_inertia_eq Q hQ a
      (Filter.Eventually.of_forall fun b => hRank b a)] with b hb
    exact Prod.ext hb.1 hb.2)
  have h := hf.apply_eq_of_isPreconnected isPreconnected_univ
    (Set.mem_univ a) (Set.mem_univ b)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

end Vienna15
