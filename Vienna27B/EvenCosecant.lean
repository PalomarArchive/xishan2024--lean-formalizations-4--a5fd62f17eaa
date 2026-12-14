module

public import Vienna27B.BoundaryPotential
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {u : ℝ}

def evenCsc (u : ℝ) := (2/π) / sinc (π*u/2)

def evenTerm (i : ℕ) (u : ℝ) := rCoeff i * u^(2*i+2)
def evenSlope (i : ℕ) (u : ℝ) := rCoeff i * ((2*(i : ℝ)+2) * u^(2*i+1))
def evenCurv (i : ℕ) (u : ℝ) := 2 * majorant i * u^(2*i)

theorem evenCsc_neg (u : ℝ) : evenCsc (-u) = evenCsc u := by
  rw [evenCsc, mul_neg, neg_div, sinc_neg, evenCsc]

theorem evenCsc_eq (hu : u ≠ 0) : evenCsc u = u / sin (π*u/2) := by
  have hp := pi_ne_zero
  rw [evenCsc, sinc_of_ne_zero (by positivity), div_div_eq_mul_div, ← mul_div_assoc]
  field_simp

theorem evenCsc_series (hu : |u| ≤ 1) :
    HasSum (fun i => evenTerm i u) (evenCsc u - 2/π) := by
  by_cases hz : u = 0
  · subst u
    simp [evenTerm, evenCsc]
  have hs := (regularCsc_hasSum (abs_pos.mpr hz) hu).mul_left |u|
  have he : |u| * regularCsc |u| = evenCsc u - 2/π := by
    rw [show evenCsc u = evenCsc |u| by
      rcases le_total 0 u with h|h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, evenCsc_neg]]
    rw [evenCsc_eq (abs_ne_zero.mpr hz), regularCsc, mul_sub]
    have hp := abs_pos.mpr hz
    field_simp
  rw [he] at hs
  apply hs.congr_fun
  intro i
  have hv : Even (2*i+2) := by exact ⟨i+1, by omega⟩
  rw [evenTerm, ← hv.pow_abs u, pow_succ _ (2*i+1)]
  ring

theorem evenTerm_deriv (i : ℕ) (u : ℝ) :
    HasDerivAt (evenTerm i) (evenSlope i u) u := by
  convert (((hasDerivAt_id' u).pow (2*i+2)).const_mul (rCoeff i)) using 1
  · rfl
  · simp [evenSlope, show 2*i+2-1 = 2*i+1 by omega]

theorem evenSlope_deriv (i : ℕ) (u : ℝ) :
    HasDerivAt (evenSlope i) (evenCurv i u) u := by
  convert ((((hasDerivAt_id' u).pow (2*i+1)).const_mul (2*(i : ℝ)+2)).const_mul (rCoeff i))
    using 1
  · rfl
  · simp only [evenCurv, majorant, weight, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat, Nat.add_sub_cancel]
    ring

theorem evenSlope_bound (i : ℕ) (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖evenSlope i u‖ ≤ 2 * majorant i := by
  have hh := (abs_lt.mpr hu).le
  have hm := rCoeff_nonneg i
  rw [evenSlope, Real.norm_eq_abs, abs_mul, abs_of_nonneg hm, abs_mul, abs_pow,
    abs_of_pos (by positivity : 0 < 2*(i : ℝ)+2), majorant, mul_left_comm (2 : ℝ) (rCoeff i)]
  apply mul_le_mul_of_nonneg_left _ hm
  apply (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg u) hh)).trans
  unfold weight
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem evenCurv_bound (i : ℕ) (u : ℝ) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ‖evenCurv i u‖ ≤ 2 * majorant i := by
  have hm : 0 ≤ majorant i := mul_nonneg (rCoeff_nonneg i) (Nat.cast_nonneg _)
  rw [evenCurv, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * majorant i),
    abs_pow]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg u) (abs_lt.mpr hu).le)

theorem evenCsc_deriv (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv evenCsc u = ∑' i, evenSlope i u := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := evenTerm) (g' := evenSlope)
    (majorant_sum.1.mul_left 2) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => evenTerm_deriv i y) evenSlope_bound hu
    (evenCsc_series (abs_lt.mpr hu).le).summable hu
  apply HasDerivAt.deriv
  refine (h.add_const (2/π)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
  rw [(evenCsc_series (abs_lt.mpr hy).le).tsum_eq, sub_add_cancel]

theorem evenCsc_second (hu : u ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun i => evenCurv i u) (deriv (deriv evenCsc) u) := by
  have hs : Summable (fun i => evenSlope i u) :=
    Summable.of_norm_bounded (majorant_sum.1.mul_left 2) (fun i => evenSlope_bound i u hu)
  have h := hasDerivAt_tsum_of_isPreconnected (g := evenSlope) (g' := evenCurv)
    (majorant_sum.1.mul_left 2) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => evenSlope_deriv i y) evenCurv_bound hu hs hu
  have he : deriv evenCsc =ᶠ[𝓝 u] fun y => ∑' i, evenSlope i y := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with y hy
    exact evenCsc_deriv hy
  rw [(h.congr_of_eventuallyEq he).deriv]
  exact (Summable.of_norm_bounded (majorant_sum.1.mul_left 2)
    (fun i => evenCurv_bound i u hu)).hasSum

theorem evenCsc_curvature_bound (hu : u ∈ Ioo (-1 : ℝ) 1) :
    deriv (deriv evenCsc) u ≤ 5/2 := by
  have h := hasSum_le (f := fun i => evenCurv i u) (g := fun i => 2 * majorant i)
    (fun i => (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact evenCurv_bound i u hu))
    (evenCsc_second hu) (majorant_sum.1.hasSum.mul_left 2)
  linarith [majorant_sum.2]

theorem evenCsc_curvature_convex :
    ConvexOn ℝ (Ioo (-1 : ℝ) 1) (deriv (deriv evenCsc)) := by
  refine ⟨convex_Ioo _ _, ?_⟩
  intro u hu v hv a b ha hb hab
  have hm := (convex_Ioo (-1 : ℝ) 1 : Convex ℝ _ ) hu hv ha hb hab
  simp only [smul_eq_mul] at hm ⊢
  refine hasSum_le (f := fun i => evenCurv i (a*u+b*v))
    (g := fun i => a * evenCurv i u + b * evenCurv i v) ?_ (evenCsc_second hm)
    (((evenCsc_second hu).mul_left a).add ((evenCsc_second hv).mul_left b))
  intro i
  have h : ConvexOn ℝ univ (evenCurv i) :=
    (Even.convexOn_pow (show Even (2*i) from even_two_mul _)).smul
      (mul_nonneg (by norm_num) (mul_nonneg (rCoeff_nonneg i) (Nat.cast_nonneg _)))
  exact h.2 (mem_univ u) (mem_univ v) ha hb hab

end Vienna27B.RationalCertificate
