module

public import Vienna27B.CauchyLog

@[expose] public section

noncomputable section

open Real Set MeasureTheory Filter
open scoped Real Topology

namespace Vienna27B

def verticalLog (z : ℂ) (s : ℝ) : ℝ := log ‖(s:ℂ)-z‖ - log (s-z.re)

theorem verticalLog_eq {z : ℂ} {s : ℝ} (hs : s ≠ z.re) :
    verticalLog z s = ∫ v in Ioc (0:ℝ) |z.im|, cauchyWeight v (s-z.re) := by
  let a := s-z.re
  have ha : a ≠ 0 := sub_ne_zero.mpr hs
  have hp (v : ℝ) : 0 < v^2 + a^2 := by positivity
  let g := fun v : ℝ => log (v^2 + a^2)/2
  have hd (v : ℝ) : HasDerivAt g (cauchyWeight v a) v := by
    convert (((((hasDerivAt_id' v).pow 2).add_const (a^2)).log (hp v).ne').div_const 2) using 1
    simp [cauchyWeight]
    ring
  have hc : Continuous (fun v => cauchyWeight v a) :=
    continuous_id.div (by fun_prop) fun v => (hp v).ne'
  rw [← intervalIntegral.integral_of_le (abs_nonneg _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) (hc.intervalIntegrable ..)]
  simp only [verticalLog, g, Complex.norm_eq_sqrt_sq_add_sq, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_sub, neg_sq, sq_abs, zero_pow (by decide : 2 ≠ 0),
    zero_add, log_pow, Nat.cast_ofNat, a]
  rw [log_sqrt (by positivity), add_comm ((s-z.re)^2)]
  ring

theorem verticalLog_integral (z : ℂ) :
    Integrable (verticalLog z) ∧ (∫ s, verticalLog z s) = π * |z.im| := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 |z.im|)
  let f := fun p : ℝ × ℝ => cauchyWeight p.2 (p.1-z.re)
  have he : (fun s => ∫ v, f (s,v) ∂μ) =ᵐ[volume] verticalLog z := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ z.re by simp [ae_iff]] with s hs
    exact (verticalLog_eq hs).symm
  have hm : Measurable f := by unfold f cauchyWeight; fun_prop
  have hp : ∀ᵐ v ∂μ, 0 < v :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono (fun _ hv => hv.1)
  have hi : Integrable f (volume.prod μ) := by
    refine (integrable_prod_iff' hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards [hp] with v hv
      exact (cauchyWeight_integrable hv).comp_sub_right z.re
    · have hπ : Integrable (fun _ => π) μ := integrable_const _
      apply hπ.congr
      filter_upwards [hp] with v hv
      simp only [f, Real.norm_of_nonneg (cauchyWeight_pos hv _).le]
      rw [integral_sub_right_eq_self, cauchyWeight_integral hv]
  refine ⟨hi.integral_prod_left.congr he, ?_⟩
  rw [← integral_congr_ae he, ← integral_prod f hi, integral_prod_symm f hi]
  have hc : (fun v => ∫ s, f (s,v)) =ᵐ[μ] (fun _ => π) := by
    filter_upwards [hp] with v hv
    simp only [f]
    rw [integral_sub_right_eq_self, cauchyWeight_integral hv]
  rw [integral_congr_ae hc]
  simp [μ, mul_comm]

def cauchyCut (R s : ℝ) := R * cauchyWeight R s

theorem cauchyCut_bounds {R : ℝ} (hr : 0 < R) (s : ℝ) :
    0 ≤ cauchyCut R s ∧ cauchyCut R s ≤ 1 := by
  refine ⟨mul_nonneg hr.le (cauchyWeight_pos hr _).le, ?_⟩
  rw [cauchyCut, cauchyWeight, ← mul_div_assoc, div_le_one (by positivity)]
  nlinarith [sq_nonneg s]

theorem cauchyCut_limit (s : ℝ) : Tendsto (fun R => cauchyCut R s) atTop (𝓝 1) := by
  have h : Tendsto (fun R : ℝ => s/R) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div ((h.pow 2).const_add 1) (by norm_num)
  simp only [zero_pow (by decide : 2 ≠ 0), add_zero, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  rw [Pi.div_apply]
  unfold cauchyCut cauchyWeight
  field_simp

theorem integral_cauchyCut_limit {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun R => ∫ s, cauchyCut R s * f s) atTop (𝓝 (∫ s, f s)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun s => ‖f s‖)
  · filter_upwards with R
    have hm : Measurable (cauchyCut R) := by unfold cauchyCut cauchyWeight; fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    filter_upwards with s
    rw [norm_mul, Real.norm_of_nonneg (cauchyCut_bounds hr s).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (cauchyCut_bounds hr s).2
  · exact hf.norm
  · filter_upwards with s
    simpa using (cauchyCut_limit s).mul_const (f s)

theorem cauchyCut_integrable {R : ℝ} (hr : 0 < R) {f : ℝ → ℝ} (hf : Integrable f) :
    Integrable (fun s => cauchyCut R s * f s) := by
  have hm : Measurable (cauchyCut R) := by unfold cauchyCut cauchyWeight; fun_prop
  exact hf.bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun s => by
      rw [Real.norm_of_nonneg (cauchyCut_bounds hr s).1]
      exact (cauchyCut_bounds hr s).2)

def horizontalLog (x s : ℝ) := log (s-x) - log s

theorem horizontalLog_integral {R : ℝ} (hr : 0 < R) (x : ℝ) :
    Integrable (fun s => cauchyCut R s * horizontalLog x s) ∧
    (∫ s, cauchyCut R s * horizontalLog x s) = π/2 * (R * log (1 + (x/R)^2)) := by
  have h₁ := cauchy_log hr x
  have h₀ := cauchy_log hr 0
  simp only [sub_zero, Complex.ofReal_zero, zero_add, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr, Complex.norm_I, mul_one] at h₀
  simp only [cauchyCut, horizontalLog, mul_assoc, mul_sub (cauchyWeight _ _) _ _]
  refine ⟨((h₁.1.sub h₀.1).const_mul R), ?_⟩
  rw [integral_const_mul, integral_sub h₁.1 h₀.1, h₁.2, h₀.2]
  have he : ‖(x:ℂ)+R*Complex.I‖ = R * √(1+(x/R)^2) := by
    simp [Complex.norm_eq_sqrt_sq_add_sq]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [he, log_mul hr.ne' (by positivity), log_sqrt (by positivity)]
  ring

theorem horizontalLog_limit (x : ℝ) :
    Tendsto (fun R => ∫ s, cauchyCut R s * horizontalLog x s) atTop (𝓝 0) := by
  have hh : Tendsto (fun R : ℝ => R * log (1 + (x/R)^2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop (a := x^2) tendsto_id) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
      exact mul_nonneg hr.le (log_nonneg (le_add_of_nonneg_right (sq_nonneg _)))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
      refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
        (show 0 < 1+(x/R)^2 by positivity)) hr.le).trans_eq ?_
      simp only [id_eq]
      field_simp
      ring
  simpa only [mul_zero] using (hh.const_mul (π/2)).congr'
    ((eventually_gt_atTop (0:ℝ)).mono (fun R hR => (horizontalLog_integral hR x).2.symm))

def rootLog (z : ℂ) (s : ℝ) := log ‖(s:ℂ)-z‖ - log s

theorem rootLog_split (z : ℂ) (s : ℝ) : rootLog z s = verticalLog z s + horizontalLog z.re s :=
  (sub_add_sub_cancel _ _ _).symm

theorem rootLog_integrable {R : ℝ} (hr : 0 < R) (z : ℂ) :
    Integrable (fun s => cauchyCut R s * rootLog z s) := by
  simp_rw [rootLog_split, mul_add]
  exact (cauchyCut_integrable hr (verticalLog_integral z).1).add (horizontalLog_integral hr _).1

theorem rootLog_limit (z : ℂ) :
    Tendsto (fun R => ∫ s, cauchyCut R s * rootLog z s) atTop (𝓝 (π * |z.im|)) := by
  have hv := integral_cauchyCut_limit (verticalLog_integral z).1
  rw [(verticalLog_integral z).2] at hv
  have hh := hv.add (horizontalLog_limit z.re)
  rw [add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp_rw [rootLog_split, mul_add]
  exact (integral_add (cauchyCut_integrable hr (verticalLog_integral z).1)
    (horizontalLog_integral hr z.re).1).symm

end Vienna27B
