module

public import Vienna27B.PotentialDerivative
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {d k : ℕ}

private theorem ibp {f g : ℝ → ℝ} (hf : ∀ x ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ f x)
    (hg : ∀ x ∈ Icc (0 : ℝ) 1, AnalyticAt ℝ g x) (hf₀ : f 0 = 0) (hf₁ : f 1 = 0) :
    (∫ x in Ioo (0 : ℝ) 1, f x * deriv g x) =
      -(∫ x in Ioo (0 : ℝ) 1, g x * deriv f x) := by
  have hu : ContinuousOn (deriv f) (Icc (0 : ℝ) 1) := fun x hx =>
    (hf x hx).deriv.continuousAt.continuousWithinAt
  have hv : ContinuousOn (deriv g) (Icc (0 : ℝ) 1) := fun x hx =>
    (hg x hx).deriv.continuousAt.continuousWithinAt
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := f) (v := g)
    (u' := deriv f) (v' := deriv g) (a := 0) (b := 1)
    (fun x hx => (hf x (by simpa using hx)).differentiableAt.hasDerivAt)
    (fun x hx => (hg x (by simpa using hx)).differentiableAt.hasDerivAt)
    (ContinuousOn.intervalIntegrable (by simpa using hu))
    (ContinuousOn.intervalIntegrable (by simpa using hv))
  simpa only [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    hf₀, hf₁, zero_mul, sub_zero, zero_sub, mul_comm (deriv f _) (g _)] using hi

theorem bernsteinKernel_analytic (d k : ℕ) (x : ℝ) : AnalyticAt ℝ (bernsteinKernel d k) x := by
  unfold bernsteinKernel
  fun_prop

theorem count_ibp (hm : 1 ≤ k) (hk : k < d) :
    (∫ x in Ioo (0 : ℝ) 1, weightedPotential x * deriv (deriv (bernsteinKernel d k)) x) =
      ∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * deriv (deriv weightedPotential) x := by
  have h₀ : bernsteinKernel d k 0 = 0 := by simp [bernsteinKernel, zero_pow (by omega : k ≠ 0)]
  have h₁ : bernsteinKernel d k 1 = 0 := by
    simp [bernsteinKernel, zero_pow (by omega : d-k ≠ 0)]
  rw [ibp (fun _ hx => weightedPotential_analytic hx)
    (fun x _ => (bernsteinKernel_analytic d k x).deriv) weightedPotential_zero weightedPotential_one,
    ibp (fun x _ => bernsteinKernel_analytic d k x) (fun _ hx => (weightedPotential_analytic hx).deriv)
      h₀ h₁]
  simp only [mul_comm (deriv (bernsteinKernel d k) _) (deriv weightedPotential _)]

theorem potential_second_ae :
    ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      deriv (deriv weightedPotential) x = bCorrection x - symmetricS x := by
  have he : ∀ᵐ x : ℝ, x ≠ 1/2 := by simp [ae_iff]
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo,
    ae_restrict_of_ae he] with x hx h
  exact weightedPotential_second hx h

theorem correction_integrable (d k : ℕ) :
    IntegrableOn (fun x => bernsteinKernel d k x * bCorrection x) (Ioo (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun x => bernsteinKernel d k x * deriv (deriv weightedPotential) x)
      (Icc (0 : ℝ) 1) := fun x hx =>
    ((bernsteinKernel_analytic d k x).mul
      (weightedPotential_analytic hx).deriv.deriv).continuousAt.continuousWithinAt
  have hi := (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).add (symmetricS_integrable d k)
  apply hi.congr
  filter_upwards [potential_second_ae] with x hx
  simp only [Pi.add_apply, hx]
  ring

theorem sigma_integrable (hk : k < d) :
    IntegrableOn (fun x => bernsteinKernel d k x * sigma x) (Ioo (0 : ℝ) 1) := by
  have hi := (regular_integrable d k).add ((pole_integrable hk).const_mul (2/π))
  apply hi.congr
  filter_upwards with x
  simp only [Pi.add_apply, sigma_eq_regular x, div_mul_eq_div_div]
  ring

/-- The count law P_m = P_{d,m} + v P''_{d,m} / d. -/
def countKernel (d k : ℕ) (x : ℝ) : ℝ :=
  bernsteinKernel d k x + boundaryV x * deriv (deriv (bernsteinKernel d k)) x / d

theorem countKernel_integral (hm : 1 ≤ k) (hk : k < d) :
    (∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d k x) =
      (∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * sigma x) +
      ((∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * bCorrection x) -
        (∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * symmetricS x)) / d := by
  have hc : ContinuousOn (fun x => weightedPotential x * deriv (deriv (bernsteinKernel d k)) x)
      (Icc (0 : ℝ) 1) := fun x hx =>
    ((weightedPotential_analytic hx).mul
      (bernsteinKernel_analytic d k x).deriv.deriv).continuousAt.continuousWithinAt
  have hi := ((hc.integrableOn_Icc (μ := volume)).mono_set Ioo_subset_Icc_self).div_const (d : ℝ)
  have he : (∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d k x) =
      ∫ x in Ioo (0 : ℝ) 1, bernsteinKernel d k x * sigma x +
        weightedPotential x * deriv (deriv (bernsteinKernel d k)) x / d := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [countKernel, ← boundaryV_weight hx]
    ring
  rw [he, integral_add (sigma_integrable hk) hi, integral_div, count_ibp hm hk,
    ← integral_sub (correction_integrable d k) (symmetricS_integrable d k)]
  congr 2
  apply integral_congr_ae
  filter_upwards [potential_second_ae] with x hx
  rw [hx, mul_sub]

end Vienna27B.RationalCertificate

namespace Vienna27B

open RationalCertificate

variable {n d : ℕ}

def countCoefficient (m : Fin d) : ℝ :=
  (1/(2*(d : ℝ))) * ∫ x in Ioo (0 : ℝ) 1, sigma x * countKernel d m.val x

theorem arcCoefficient_eq_countCoefficient (m : Fin d) (hm : 1 ≤ m.val) :
    arcCoefficient m = countCoefficient m := by
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt m.isLt
  rw [countCoefficient, countKernel_integral hm m.isLt, arcCoefficient]
  unfold bernsteinMean
  field_simp

variable [NeZero d]

theorem averagedLoss_eq_countLoss (P : Strategy n d) :
    weightedFiniteLoss P arcCoefficient = weightedFiniteLoss P countCoefficient := by
  unfold weightedFiniteLoss upperPair
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases h : j < k
  · have hn (m : Fin d) (hm : m ≠ 0) : 1 ≤ m.val :=
      Nat.one_le_iff_ne_zero.mpr (fun he => hm (Fin.ext he))
    dsimp only
    rw [arcCoefficient_eq_countCoefficient _ (hn _ (sub_ne_zero.mpr h.ne.symm)),
      arcCoefficient_eq_countCoefficient _ (hn _ (sub_ne_zero.mpr h.ne))]
  · simp [h]

theorem theoremOne_of_countLoss
    (h : ∀ {n d : ℕ} [NeZero d], 0 < n → 2 ≤ d → ∀ P : Strategy n d,
      0 ≤ weightedFiniteLoss P countCoefficient) : TheoremOne := by
  apply theoremOne_of_averagedLoss
  intro n d _ hn hd P
  rw [averagedLoss_eq_countLoss]
  exact h hn hd P

end Vienna27B
