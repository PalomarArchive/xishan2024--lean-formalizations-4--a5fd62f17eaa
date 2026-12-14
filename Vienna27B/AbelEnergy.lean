module

public import Vienna27B.IntegratedAbel
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace Vienna27B

/-- Abel kernel for strictly negative Fourier modes, indexed by `-(j+1)`. -/
def negativeAbelKernel (r x : ℝ) : ℂ :=
  let q := (r : ℂ) * phase (2*Real.pi*x)
  q / (1-q)

private theorem negativeAbelKernel_hasSum {r x : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ => (r : ℂ)^(j+1)*phase (2*Real.pi*x*(j+1 : ℕ)))
      (negativeAbelKernel r x) := by
  let q := (r : ℂ) * phase (2*Real.pi*x)
  have hq : ‖q‖ < 1 := by simpa [q, norm_mul, norm_phase] using hr
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left q
  unfold negativeAbelKernel
  have he (j : ℕ) : (r : ℂ)^(j+1)*phase (2*Real.pi*x*(j+1 : ℕ)) = q*q^j := by
    rw [phase_nat_mul, ← mul_pow, pow_succ']
  rw [show (fun j : ℕ => (r : ℂ)^(j+1)*phase (2*Real.pi*x*(j+1 : ℕ))) =
    (fun j => q*q^j) from funext he]
  exact (div_eq_mul_inv q (1-q)).symm ▸ h

/-- Fourier coefficient indexed by `-(j+1)` using times in a unit interval
with the caller's chosen measure. -/
def negativeFourierCoefficient (μ : Measure ℝ) (f : ℝ → ℂ) (j : ℕ) : ℂ :=
  ∫ t, phase (2*Real.pi*(j+1 : ℕ)*t) * f t ∂μ

private def negativeMode (f : ℝ → ℂ) (j : ℕ) (t : ℝ) : ℂ :=
  phase (2*Real.pi*(j+1 : ℕ)*t) * f t

private theorem negativeMode_integrable {μ : Measure ℝ} {f : ℝ → ℂ}
    (hf : Integrable f μ) (j : ℕ) : Integrable (negativeMode f j) μ := by
  apply hf.norm.mono'
  · have hm : Measurable (fun t : ℝ => phase (2*Real.pi*(j+1 : ℕ)*t)) := by unfold phase; fun_prop
    exact hm.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun t => by simp [negativeMode, norm_phase])

private theorem negativeMode_pair (f : ℝ → ℂ) (j : ℕ) (s t : ℝ) :
    star (negativeMode f j s)*negativeMode f j t =
      (star (f s)*f t)*phase (2*Real.pi*(t-s)*(j+1 : ℕ)) := by
  unfold negativeMode
  rw [star_mul']
  simp only [phase_star]
  calc
    _ = (star (f s)*f t)*
        (phase (-(2*Real.pi*(j+1 : ℕ)*s))*phase (2*Real.pi*(j+1 : ℕ)*t)) := by ring
    _ = _ := by
      rw [← phase_add]
      exact congrArg (fun u : ℝ => (star (f s)*f t)*phase u) (by ring)

/-- Exact Abel energy identity for an integrable scalar field. -/
theorem negativeAbelEnergy_hasSum (μ : Measure ℝ) [SFinite μ] (f : ℝ → ℂ)
    (hf : Integrable f μ) {r : ℝ} (hr : |r| < 1) :
    HasSum (fun j : ℕ => (r : ℂ)^(j+1) *
        (star (negativeFourierCoefficient μ f j)*negativeFourierCoefficient μ f j))
      (∫ p : ℝ × ℝ, (star (f p.1)*f p.2)*negativeAbelKernel r (p.2-p.1) ∂μ.prod μ) := by
  let F (j : ℕ) (p : ℝ × ℝ) :=
    (r : ℂ)^(j+1) * (star (negativeMode f j p.1)*negativeMode f j p.2)
  have hF (j : ℕ) : Integrable (F j) (μ.prod μ) := by
    have hmode := negativeMode_integrable hf j
    unfold F
    have hstar : Integrable (fun t => star (negativeMode f j t)) μ := by
      apply hmode.norm.mono'
      · exact hmode.aestronglyMeasurable.star
      · exact Filter.Eventually.of_forall (fun t => by simp)
    exact (hstar.mul_prod hmode).const_mul _
  have hlim (p : ℝ × ℝ) :
      HasSum (fun j : ℕ => F j p)
        ((star (f p.1)*f p.2)*negativeAbelKernel r (p.2-p.1)) := by
    have hh := (negativeAbelKernel_hasSum (x := p.2-p.1) hr).mul_left (star (f p.1)*f p.2)
    apply hh.congr_fun
    intro j
    unfold F
    rw [negativeMode_pair]
    ring
  have hnorm (j : ℕ) :
      (∫ p : ℝ × ℝ, ‖F j p‖ ∂μ.prod μ) =
        |r|^(j+1)*(∫ t, ‖f t‖ ∂μ)^2 := by
    simp only [F, negativeMode, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      norm_star, norm_phase, one_mul]
    rw [integral_const_mul, integral_prod_mul (fun t : ℝ => ‖f t‖) (fun t : ℝ => ‖f t‖), pow_two]
  have hsum : Summable (fun j : ℕ => ∫ p : ℝ × ℝ, ‖F j p‖ ∂μ.prod μ) := by
    simp only [hnorm]
    have hbase : Summable (fun j : ℕ => |r|^j) := summable_geometric_of_lt_one (abs_nonneg _) hr
    have he (j : ℕ) : |r|^(j+1)*(∫ t, ‖f t‖ ∂μ)^2 =
        |r|^j * (|r| * (∫ t, ‖f t‖ ∂μ)^2) := by rw [pow_succ, mul_assoc]
    rw [funext he]
    exact hbase.mul_right (|r| * (∫ t, ‖f t‖ ∂μ)^2)
  have hh := hasSum_integral_of_summable_integral_norm hF hsum
  have hpoint (p : ℝ × ℝ) : (∑' j : ℕ, F j p) =
      (star (f p.1)*f p.2)*negativeAbelKernel r (p.2-p.1) :=
    (hlim p).tsum_eq
  simp only [hpoint] at hh
  apply hh.congr_fun
  intro j
  unfold F negativeFourierCoefficient
  rw [integral_const_mul, integral_prod_mul (fun t => star (negativeMode f j t)) (negativeMode f j)]
  have he : (∫ t, star (negativeMode f j t) ∂μ) = star (∫ t, negativeMode f j t ∂μ) :=
    integral_conj
  rw [he]
  rfl

theorem negativeAbelEnergy_integral (μ : Measure ℝ) [SFinite μ] (f : ℝ → ℂ)
    (hf : Integrable f μ) {r : ℝ} (hr : |r| < 1) :
    (∫ p : ℝ × ℝ, (star (f p.1)*f p.2)*negativeAbelKernel r (p.2-p.1) ∂μ.prod μ) =
      ∑' j : ℕ, (r : ℂ)^(j+1) *
        (star (negativeFourierCoefficient μ f j)*negativeFourierCoefficient μ f j) :=
  (negativeAbelEnergy_hasSum μ f hf hr).tsum_eq.symm


theorem norm_negativeAbelKernel_le {r : ℝ} (hr : |r| < 1) (x : ℝ) :
    ‖negativeAbelKernel r x‖ ≤ |r| / (1-|r|) := by
  let q := (r : ℂ) * phase (2*Real.pi*x)
  have hq : ‖q‖ = |r| := by simp [q, norm_phase]
  have hden : 1-|r| ≤ ‖1-q‖ := by simpa [hq] using norm_sub_norm_le (1 : ℂ) q
  change ‖q / (1-q)‖ ≤ _
  rw [norm_div, hq]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr hr) hden

theorem negativeAbelKernel_measurable (r : ℝ) : Measurable (negativeAbelKernel r) := by
  unfold negativeAbelKernel phase
  fun_prop

theorem negativeAbelEnergy_integrable (μ : Measure ℝ) [SFinite μ] (f : ℝ → ℂ)
    (hf : Integrable f μ) {r : ℝ} (hr : |r| < 1) :
    Integrable (fun p : ℝ × ℝ => (star (f p.1)*f p.2)*negativeAbelKernel r (p.2-p.1))
      (μ.prod μ) := by
  have hdom := (hf.norm.mul_prod hf.norm).mul_const (|r|/(1-|r|))
  apply hdom.mono'
  · have ha := hf.aestronglyMeasurable.comp_fst (ν := μ)
    have hb := hf.aestronglyMeasurable.comp_snd (μ := μ)
    exact (ha.star.mul hb).mul (((negativeAbelKernel_measurable r).comp
      ((measurable_snd : Measurable (Prod.snd : ℝ × ℝ → ℝ)).sub measurable_fst)).aestronglyMeasurable)
  · exact Filter.Eventually.of_forall (fun p => by
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (norm_negativeAbelKernel_le hr _) (by positivity))

open Matrix
open scoped BigOperators in
theorem trace_pair_entries {I J : Type*} [Fintype I] [Fintype J]
    (A B : Matrix I J ℂ) :
    (Aᴴ * B).trace = ∑ i : I, ∑ j : J, star (A i j) * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

open Matrix
open scoped BigOperators in
/-- The same exact kernel identity for the Frobenius energy of a
finite-dimensional matrix field. -/
theorem negativeAbelEnergy_matrix_integral {I J : Type*} [Fintype I] [Fintype J]
    (μ : Measure ℝ) [SFinite μ] (F : ℝ → Matrix I J ℂ)
    (hF : ∀ i j, Integrable (fun x => F x i j) μ)
    {r : ℝ} (hr : |r| < 1) :
    (∫ p : ℝ × ℝ, ((F p.1)ᴴ * F p.2).trace*negativeAbelKernel r (p.2-p.1) ∂μ.prod μ) =
      ∑' m : ℕ, (r : ℂ)^(m+1) *
        (∑ i : I, ∑ j : J, star (negativeFourierCoefficient μ (fun x => F x i j) m) *
          negativeFourierCoefficient μ (fun x => F x i j) m) := by
  let s (i : I) (j : J) (p : ℝ × ℝ) :=
    (star (F p.1 i j)*F p.2 i j)*negativeAbelKernel r (p.2-p.1)
  let t (i : I) (j : J) (m : ℕ) := (r : ℂ)^(m+1) *
    (star (negativeFourierCoefficient μ (fun x => F x i j) m) *
      negativeFourierCoefficient μ (fun x => F x i j) m)
  have hInt (i : I) (j : J) : Integrable (s i j) (μ.prod μ) :=
    negativeAbelEnergy_integrable μ _ (hF i j) hr
  have hsum (i : I) (j : J) : HasSum (t i j) (∫ p, s i j p ∂μ.prod μ) :=
    negativeAbelEnergy_hasSum μ _ (hF i j) hr
  have hts' (i : I) (s : Finset J) : Summable (fun m : ℕ => ∑ j ∈ s, t i j m) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j v hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hsum i j).summable.add ih
  have hts (i : I) : Summable (fun m : ℕ => ∑ j : J, t i j m) := hts' i Finset.univ
  calc
    _ = ∫ p : ℝ × ℝ, ∑ i : I, ∑ j : J, s i j p ∂μ.prod μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun p => by
        simp only [trace_pair_entries, Finset.sum_mul, s])
    _ = ∑ i : I, ∑ j : J, ∫ p, s i j p ∂μ.prod μ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
      exact Finset.sum_congr rfl (fun i _ => integral_finsetSum _ (fun j _ => hInt i j))
    _ = ∑ i : I, ∑ j : J, ∑' m : ℕ, t i j m :=
      Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => (hsum i j).tsum_eq.symm))
    _ = ∑' m : ℕ, ∑ i : I, ∑ j : J, t i j m := by
      rw [Summable.tsum_finsetSum (fun i _ => hts i)]
      exact Finset.sum_congr rfl (fun i _ =>
        (Summable.tsum_finsetSum (fun j _ => (hsum i j).summable)).symm)
    _ = _ := by simp only [t, Finset.mul_sum]

end Vienna27B
