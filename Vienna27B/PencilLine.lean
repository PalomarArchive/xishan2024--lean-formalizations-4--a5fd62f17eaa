module

public import Vienna27B.PencilSupport

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Real Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {M : ℝ}

theorem pencil_mass_measurable {α : Type*} [MeasurableSpace α] {a : α → ℝ}
    {B : α → Matrix ι ι ℂ} (x : ι → ℝ) (ha : Measurable a)
    (hb : ∀ i j, Measurable (fun p => B p i j)) :
    Measurable (fun p => imagMass (pencil x (a p) (B p))) := by
  have hc : Continuous (fun A : ι → ι → ℂ => imagMass A) := imagMass_continuous
  refine hc.measurable.comp (show Measurable (fun p i j => pencil x (a p) (B p) i j) from ?_)
  refine Measurable.of_eval fun i => Measurable.of_eval fun j => ?_
  simp only [pencil, diagonal_mul]
  exact ((Complex.measurable_ofReal.comp ha).sub measurable_const).inv.mul (hb i j)

theorem pencil_mass_integrable (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) :
    Integrable (fun a : ℝ => imagMass (pencil x a H)) := by
  have hi := (pencil_fubini zero_lt_one x h).1
  refine (hi.const_mul (1+M^2)).mono'
    (pencil_mass_measurable x measurable_id (B := fun _ => H) (fun _ _ => measurable_const)
      |>.aestronglyMeasurable) ?_
  filter_upwards with a
  rw [Real.norm_of_nonneg (imagMass_nonneg _)]
  rcases le_or_gt |a| M with ha|ha
  · rw [← mul_assoc, cauchyWeight, one_pow, ← mul_div_assoc, mul_one]
    refine le_mul_of_one_le_left (imagMass_nonneg _) ((one_le_div (by positivity)).mpr ?_)
    have hh := pow_le_pow_left₀ (abs_nonneg a) ha 2
    rw [sq_abs] at hh
    linarith
  · simp [pencil_support hx h ha]

def realMass (H : Matrix ι ι ℂ) := imagMass ((-I) • H)

theorem realMass_smul (H : Matrix ι ι ℂ) (r : ℝ) :
    realMass ((r:ℂ) • H) = |r| * realMass H := by
  rw [realMass, smul_comm, imagMass_smul, realMass]

theorem realMass_shift (h : H.IsHermitian) (r : ℝ) :
    realMass (H - scalar ι (r:ℂ)) = ∑ i, |h.eigenvalues i - r| := by
  obtain ⟨e,he⟩ := charRoots H
  have hp := imagMass_polynomial he (Polynomial.C (-I) * (Polynomial.X - Polynomial.C (r:ℂ)))
  simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, map_sub, Polynomial.aeval_X,
    Matrix.smul_mul, Matrix.one_mul, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    neg_mul, neg_im, I_mul_im, abs_neg, sub_re, ofReal_re] at hp
  have hu : (H.charpoly.roots.map (fun z => |z.re - r|)).sum = ∑ i, |h.eigenvalues i - r| := by
    rw [h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
    rfl
  rw [he, Multiset.map_map] at hu
  rw [realMass, show scalar ι (r:ℂ) = (r:ℂ) • (1 : Matrix ι ι ℂ) by
    rw [smul_one_eq_diagonal]; rfl, hp]
  exact hu

theorem pencil_scale_limit (x : ι → ℝ) (H : Matrix ι ι ℂ) :
    Tendsto (fun R : ℝ => R * imagMass (pencil x (R*I) H)) atTop (𝓝 (realMass H)) := by
  have ht : Tendsto (fun R : ℝ => (R:ℂ) • pencil x (R*I) H) atTop (𝓝 ((-I) • H)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    have hh : Tendsto (fun R : ℝ => ((x i / R : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, id_eq, ofReal_zero] using
        (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_const_nhds.div_atTop (a := x i) tendsto_id)
    have hh' := ((hh.const_sub I).inv₀ (by simp)).mul_const (H i j)
    rw [sub_zero, inv_I] at hh'
    refine hh'.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
    have hr' := Complex.ofReal_ne_zero.mpr hr.ne'
    simp only [Matrix.smul_apply, smul_eq_mul, pencil, diagonal_mul, ofReal_div]
    rw [show I - (x i:ℂ)/R = ((R:ℂ)*I-x i)/R by field_simp, inv_div, div_eq_mul_inv, mul_assoc]
  refine ((imagMass_continuous.tendsto _).comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  simp only [Function.comp_apply, imagMass_smul, abs_of_pos hr]

/-- Integral of the absolute imaginary parts of the generalized eigenvalues
along a real line, with all algebraic multiplicities. -/
theorem pencil_line (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) :
    (∫ a : ℝ, imagMass (pencil x a H)) = π * (realMass H - realMass (pinch x H)) := by
  have hl := integral_cauchyCut_limit (pencil_mass_integrable hx h)
  have hr := ((pencil_scale_limit x H).sub (pencil_scale_limit x (pinch x H))).const_mul π
  refine tendsto_nhds_unique hl (hr.congr' ?_)
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  simp only [cauchyCut, mul_assoc]
  rw [integral_const_mul, (pencil_fubini hR x h).2]
  ring

end Vienna27B
