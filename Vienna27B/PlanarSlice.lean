module

public import Vienna27B.PencilLine

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory Filter Finset
open scoped Real ENNReal

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {t M : ℝ}

def lineMatrix (x : ι → ℝ) (H : Matrix ι ι ℂ) (t : ℝ) :=
  realDiag x + (t:ℂ) • H

omit [Fintype ι] in
theorem line_hermitian (x : ι → ℝ) (h : H.IsHermitian) (t : ℝ) :
    (lineMatrix x H t).IsHermitian :=
  (realDiag_hermitian x).add (h.smul (by simp [IsSelfAdjoint]))

theorem hermitian_shift (h : H.IsHermitian) (r : ℝ) :
    (H - scalar ι (r:ℂ)).IsHermitian :=
  h.sub (show (scalar ι (r:ℂ)).IsHermitian from realDiag_hermitian (fun _ => r))

theorem line_pinch (x : ι → ℝ) (H : Matrix ι ι ℂ) (t r : ℝ) :
    pinch x (lineMatrix x H t - scalar ι (r:ℂ)) =
      lineMatrix x (pinch x H) t - scalar ι (r:ℂ) := by
  ext i j : 1
  by_cases he : x i = x j
  · simp [pinch, he, lineMatrix]
  · have hij : i ≠ j := fun h => he (congrArg x h)
    simp [pinch, he, lineMatrix, realDiag, scalar_apply, hij]

def planeDensity (x : ι → ℝ) (H : Matrix ι ι ℂ) (p : ℝ × ℝ) : ℝ :=
  imagMass (pencil x p.1 (H - scalar ι (p.2:ℂ))) / (2*π)

theorem planeDensity_nonneg (x : ι → ℝ) (H : Matrix ι ι ℂ) (p : ℝ × ℝ) :
    0 ≤ planeDensity x H p :=
  div_nonneg (imagMass_nonneg _) (by positivity)

theorem planeDensity_measurable (x : ι → ℝ) (H : Matrix ι ι ℂ) : Measurable (planeDensity x H) := by
  unfold planeDensity
  refine (pencil_mass_measurable x measurable_fst (B := fun p : ℝ × ℝ =>
    H - scalar ι (p.2:ℂ)) ?_).div_const _
  intro i j
  by_cases h : i = j <;> simp [Matrix.sub_apply, scalar_apply, h]
  fun_prop

theorem planeDensity_line (x : ι → ℝ) (H : Matrix ι ι ℂ) (ht : t ≠ 0) (r : ℝ) :
    ∀ᵐ a : ℝ, |t⁻¹| * planeDensity x H (a,(r-a)/t) =
      (2 * π * t^2)⁻¹ * imagMass (pencil x a (lineMatrix x H t - scalar ι (r:ℂ))) := by
  filter_upwards [ae_avoid (fun i => (x i:ℂ))] with a ha
  let D := diagonal (fun i => ((a:ℂ)-x i)⁻¹)
  have he : D * (scalar ι (a:ℂ) - realDiag x) = 1 := by
    rw [scalar_apply, realDiag, diagonal_sub, show D = diagonal _ from rfl, diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (sub_ne_zero.mpr (ha _)), diagonal_one]
  have hh : lineMatrix x H t - scalar ι (r:ℂ) =
      (t:ℂ) • (H - scalar ι (((r-a)/t : ℝ):ℂ)) - (scalar ι (a:ℂ) - realDiag x) := by
    have hd : (t:ℂ) • scalar ι (((r-a)/t : ℝ):ℂ) =
        scalar ι (r:ℂ) - scalar ι (a:ℂ) := by
      ext i j : 1
      by_cases hij : i = j <;> simp [scalar_apply, hij, mul_div_cancel₀ _ (ofReal_ne_zero.mpr ht)]
    rw [smul_sub, hd, lineMatrix]
    abel
  have hm : pencil x a (lineMatrix x H t - scalar ι (r:ℂ)) =
      (t:ℂ) • (pencil x a (H - scalar ι (((r-a)/t : ℝ):ℂ))) - scalar ι ((1:ℝ):ℂ) := by
    rw [hh, pencil, Matrix.mul_sub, Matrix.mul_smul, he, Complex.ofReal_one, map_one]
    rfl
  rw [hm, imagMass_shift, imagMass_smul, abs_inv, planeDensity]
  simp only
  rw [← sq_abs t]
  field_simp

def projectedGap (x : ι → ℝ) (H : Matrix ι ι ℂ) (t r : ℝ) :=
  (realMass (lineMatrix x H t - scalar ι (r:ℂ)) -
    realMass (lineMatrix x (pinch x H) t - scalar ι (r:ℂ))) / (2*t^2)

theorem projectedGap_eq (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ht : t ≠ 0) (r : ℝ) :
    Integrable (fun a => |t⁻¹| * planeDensity x H (a,(r-a)/t)) ∧
    (∫ a, |t⁻¹| * planeDensity x H (a,(r-a)/t)) = projectedGap x H t r := by
  have hm := hermitian_shift (line_hermitian x h t) r
  rw [integrable_congr (planeDensity_line x H ht r), integral_congr_ae (planeDensity_line x H ht r)]
  refine ⟨(pencil_mass_integrable hx hm).const_mul _, ?_⟩
  rw [integral_const_mul, pencil_line hx hm, line_pinch, projectedGap]
  field_simp

theorem projectedGap_nonneg (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ht : t ≠ 0) (r : ℝ) :
    0 ≤ projectedGap x H t r := by
  rw [← (projectedGap_eq hx h ht r).2]
  exact integral_nonneg fun a => mul_nonneg (abs_nonneg _) (planeDensity_nonneg ..)

theorem projectedGap_continuous (x : ι → ℝ) (h : H.IsHermitian) (t : ℝ) :
    Continuous (projectedGap x H t) := by
  unfold projectedGap
  simp_rw [realMass_shift (line_hermitian x h t),
    realMass_shift (line_hermitian x (pinch_hermitian x h) t)]
  fun_prop

end Vienna27B
