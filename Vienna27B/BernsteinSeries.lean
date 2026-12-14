module

public import Vienna27B.BernsteinMoment
public import Vienna27B.RegularDerivative

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

theorem bernsteinKernel_continuous (d k : ℕ) : Continuous (bernsteinKernel d k) := by
  unfold bernsteinKernel
  fun_prop

theorem bernsteinKernel_nonneg (d k : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 ≤ bernsteinKernel d k x := by
  have hp := sub_pos.mpr hx.2
  have hq := hx.1
  unfold bernsteinKernel
  positivity

theorem bernsteinKernel_bound (d k : ℕ) {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖bernsteinKernel d k x‖ ≤ (d.choose k : ℝ) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (bernsteinKernel_nonneg d k hx), bernsteinKernel]
  have h := hx.1
  exact (mul_le_of_le_one_right (by positivity) ((le_abs_self _).trans (pow_unit hx _))).trans
    (mul_le_of_le_one_right (by positivity) (pow_le_one₀ hx.1.le hx.2.le))

theorem bernsteinMean_const_mul (d k : ℕ) (a : ℝ) (f : ℝ → ℝ) :
    bernsteinMean d k (fun x => a * f x) = a * bernsteinMean d k f := by
  unfold bernsteinMean
  simp_rw [mul_left_comm (bernsteinKernel d k _) a]
  rw [integral_const_mul, mul_left_comm]

theorem bernstein_integrable (d k : ℕ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun x => bernsteinKernel d k x * f x) (Ioo (0 : ℝ) 1) :=
  (((bernsteinKernel_continuous d k).mul hf).integrableOn_Icc).mono_set Ioo_subset_Icc_self

theorem bernsteinMean_sub (d k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bernsteinMean d k (fun x => f x - g x) = bernsteinMean d k f - bernsteinMean d k g := by
  unfold bernsteinMean
  simp_rw [mul_sub]
  rw [integral_sub (bernstein_integrable d k hf) (bernstein_integrable d k hg), mul_sub]

theorem bernsteinMean_hasSum (d k : ℕ) {u : ℕ → ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hu : Summable u) (hc : ∀ i, Continuous (F i))
    (hb : ∀ i x, x ∈ Ioo (0 : ℝ) 1 → ‖F i x‖ ≤ u i)
    (hs : ∀ x ∈ Ioo (0 : ℝ) 1, HasSum (fun i => F i x) (f x)) :
    HasSum (fun i => bernsteinMean d k (F i)) (bernsteinMean d k f) := by
  let G (i : ℕ) (x : ℝ) := bernsteinKernel d k x * F i x
  have h : HasSum (fun i => ∫ x in Ioo (0 : ℝ) 1, G i x)
      (∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * f x) := by
    refine hasSum_integral_of_dominated_convergence (F := G)
      (fun i _ => (d.choose k : ℝ) * u i) (fun i =>
        (bernstein_integrable d k (hc i)).aestronglyMeasurable) ?_ ?_ ?_ ?_
    · intro i
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      unfold G
      rw [norm_mul]
      exact mul_le_mul (bernsteinKernel_bound d k hx) (hb i x hx) (norm_nonneg _) (by positivity)
    · exact .of_forall fun _ => hu.mul_left _
    · exact integrableOn_const (by simp [Real.volume_Ioo])
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
      exact (hs x hx).mul_left _
  exact h.mul_left _

theorem regular_bound (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖rCoeff i * (1-x)^(2*i+1)‖ ≤ majorant i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rCoeff_nonneg i)]
  apply mul_le_mul_of_nonneg_left _ (rCoeff_nonneg i)
  refine (pow_unit hx _).trans ?_
  exact_mod_cast (show 1 ≤ weight i by unfold weight; exact Nat.one_le_iff_ne_zero.mpr (by positivity))

theorem regular_mean_series (hk : k ≤ d) :
    HasSum (fun i => rCoeff i * moment d k (2*i+1))
      (bernsteinMean d k (fun x => regularCsc (1-x))) := by
  have h := bernsteinMean_hasSum d k (F := fun i x => rCoeff i * (1-x)^(2*i+1))
    (f := fun x => regularCsc (1-x)) majorant_sum.1 (fun i => by fun_prop) regular_bound
    (fun x hx => regularCsc_hasSum (sub_pos.mpr hx.2) (by linarith [hx.1]))
  apply h.congr_fun
  intro i
  rw [bernsteinMean_const_mul d k (rCoeff i) (fun x => (1-x)^(2*i+1)), bernstein_moment hk]

def secondMean (d k i : ℕ) : ℝ :=
  rCoeff i * ((2*(i : ℝ)+2)*(2*i+1)*moment d k (2*i) -
    (2*(i : ℝ)+3)*(2*i+2)*moment d k (2*i+1))

theorem second_mean_series (hk : k ≤ d) :
    HasSum (secondMean d k) (bernsteinMean d k (deriv (deriv regularProduct))) := by
  have h := bernsteinMean_hasSum d k (F := secondTerm) (majorant_sum.1.mul_left 8)
    (fun i => by unfold secondTerm; fun_prop) secondTerm_bound (fun _ hx => secondTerm_series hx)
  apply h.congr_fun
  intro i
  unfold secondTerm secondMean
  rw [bernsteinMean_const_mul, bernsteinMean_sub _ _ (by fun_prop) (by fun_prop),
    bernsteinMean_const_mul, bernsteinMean_const_mul, bernstein_moment hk, bernstein_moment hk]

theorem bCorrection_mean (hk : k ≤ d) :
    HasSum (fun i => -secondMean d k i / 2) (bernsteinMean d k bCorrection) := by
  have h : bCorrection = fun x => (-1/2) * deriv (deriv regularProduct) x := by
    funext x
    rw [bCorrection]
    ring
  rw [h, bernsteinMean_const_mul]
  apply ((second_mean_series hk).mul_left (-1/2)).congr_fun
  intro i
  ring

theorem regular_integrable (d k : ℕ) :
    IntegrableOn (fun x => bernsteinKernel d k x * regularCsc (1-x)) (Ioo (0 : ℝ) 1) := by
  have hb : IntegrableOn (fun _ : ℝ => (d.choose k : ℝ) * (5/4)) (Ioo (0 : ℝ) 1) :=
    integrableOn_const (by simp [Real.volume_Ioo])
  refine hb.mono' ?_ ?_
  · unfold regularCsc bernsteinKernel
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with x hx
    rw [norm_mul]
    refine mul_le_mul (bernsteinKernel_bound d k hx) ?_ (norm_nonneg _) (by positivity)
    have hs := regularCsc_hasSum (sub_pos.mpr hx.2) (by linarith [hx.1])
    have hsum : Summable (fun i => ‖rCoeff i * (1-x)^(2*i+1)‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => regular_bound i x hx)
        majorant_sum.1
    rw [← hs.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsum).trans
      ((hsum.tsum_le_tsum (fun i => regular_bound i x hx) majorant_sum.1).trans majorant_sum.2)

theorem pole_integrable (hk : k < d) :
    IntegrableOn (fun x => bernsteinKernel d k x * (1/(1-x))) (Ioo (0 : ℝ) 1) := by
  have h : Continuous (fun x : ℝ => (d.choose k : ℝ) * x^k * (1-x)^(d-k-1)) :=
    by fun_prop
  apply (h.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun _ measurableSet_Ioo
  intro x hx
  have hp := sub_pos.mpr hx.2
  dsimp only
  rw [bernsteinKernel, show d-k = d-k-1+1 by omega, pow_succ, Nat.add_sub_cancel]
  field_simp

theorem sigma_mean (hk : k < d) :
    bernsteinMean d k sigma = bernsteinMean d k (fun x => regularCsc (1-x)) +
      (2/π) * ((d : ℝ)/((d : ℝ)-k)) := by
  have he (x : ℝ) : bernsteinKernel d k x * sigma x =
      bernsteinKernel d k x * regularCsc (1-x) + (2/π) * (bernsteinKernel d k x * (1/(1-x))) := by
    rw [sigma_eq_regular x, mul_add, mul_left_comm (2/π)]
    congr 2
    rw [div_mul_eq_div_div]
    ring
  rw [← bernstein_pole hk]
  unfold bernsteinMean
  simp_rw [he]
  rw [integral_add (regular_integrable d k) ((pole_integrable hk).const_mul _),
    integral_const_mul, mul_add, mul_left_comm (d : ℝ) (2/π)]

end Vienna27B.RationalCertificate
