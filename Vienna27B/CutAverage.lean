module

public import Vienna27B.CutDensity

@[expose] public section

noncomputable section

open Real Set MeasureTheory

namespace Vienna27B.RationalCertificate

variable {r k : ℕ} {x : ℝ}

theorem bernstein_step (hk : k ≤ r) (x : ℝ) :
    (1-x) * bernsteinKernel r k x =
      ((r : ℝ)+1-k)/(r+1) * bernsteinKernel (r+1) k x := by
  have he : (r.choose k : ℝ) * ((r : ℝ)+1) =
      ((r+1).choose k : ℝ) * ((r : ℝ)+1-k) := by
    simpa only [Nat.cast_mul, Nat.cast_sub (show k ≤ r+1 by omega), Nat.cast_add, Nat.cast_one]
      using congrArg (fun t : ℕ => (t : ℝ)) (Nat.choose_mul_succ_eq r k)
  rw [bernsteinKernel, bernsteinKernel, show r+1-k=r-k+1 by omega, pow_succ]
  field_simp
  linear_combination x^k*(1-x)^(r-k+1)*he

theorem bernstein_step_deriv (hk : k ≤ r) (x : ℝ) :
    (1-x) * deriv (bernsteinKernel r k) x - bernsteinKernel r k x =
      ((r : ℝ)+1-k)/(r+1) * deriv (bernsteinKernel (r+1) k) x := by
  have h := ((hasDerivAt_id' x).const_sub 1).mul
    (bernsteinKernel_analytic r k x).differentiableAt.hasDerivAt
  have g := ((bernsteinKernel_analytic (r+1) k x).differentiableAt.hasDerivAt).const_mul
    (((r : ℝ)+1-k)/(r+1))
  have he : ((fun y : ℝ => 1-y) * bernsteinKernel r k) =
      fun y => ((r : ℝ)+1-k)/(r+1) * bernsteinKernel (r+1) k y := funext (bernstein_step hk)
  rw [he] at h
  exact (by ring : _ = -1 * bernsteinKernel r k x +
    (1-x)*deriv (bernsteinKernel r k) x).trans (h.unique g)

theorem bernstein_step_second (hk : k ≤ r) (x : ℝ) :
    (1-x)*deriv (deriv (bernsteinKernel r k)) x - 2 * deriv (bernsteinKernel r k) x =
      ((r : ℝ)+1-k)/(r+1) * deriv (deriv (bernsteinKernel (r+1) k)) x := by
  have h := (((hasDerivAt_id' x).const_sub 1).mul
    (bernsteinKernel_analytic r k x).deriv.differentiableAt.hasDerivAt).sub
      (bernsteinKernel_analytic r k x).differentiableAt.hasDerivAt
  have g := ((bernsteinKernel_analytic (r+1) k x).deriv.differentiableAt.hasDerivAt).const_mul
    (((r : ℝ)+1-k)/(r+1))
  have he : ((fun y : ℝ => 1-y) * deriv (bernsteinKernel r k) - bernsteinKernel r k) =
      fun y => ((r : ℝ)+1-k)/(r+1) * deriv (bernsteinKernel (r+1) k) y :=
    funext (bernstein_step_deriv hk)
  rw [he] at h
  rw [← h.unique g]
  ring

theorem cutRow_integrable (hx : x ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun a => cutRow a (a+x)) volume 0 (1-x) := by
  apply ContinuousOn.intervalIntegrable
  have hp := sub_nonneg.mpr hx.2
  rw [uIcc_of_le hp]
  have hc : ContinuousOn (fun a => boundarySlope (a+x)) (Icc 0 (1-x)) := by
    refine boundarySlope_continuous.comp (by fun_prop) ?_
    intro a ha
    exact ⟨by linarith [hx.1,ha.1], by linarith [ha.2]⟩
  refine (hc.sub (boundarySlope_continuous.mono
    (Icc_subset_Icc le_rfl (show 1-x ≤ 1 by linarith [hx.1])))).congr ?_
  intro a ha
  have hu : a+x ≤ 1 := by linarith [ha.2]
  have hl : a ≤ a+x := by linarith [hx.1]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (curvature_integrable ha.1 hl hu)
  intro t ht
  rw [uIcc_of_le hl] at ht
  exact boundarySlope_deriv ⟨ha.1.trans ht.1, ht.2.trans hu⟩

theorem cutKernel_average (hk : k ≤ r) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ a in (0 : ℝ)..1-x, cutKernel r k a (a+x)) =
      ((r : ℝ)+1-k)/(r+1) * countKernel (r+1) k x := by
  have hi := (cutRow_integrable hx).mul_const (deriv (bernsteinKernel r k) x)
  have hi' := hi.add (intervalIntegrable_const (c :=
    boundaryV x * deriv (deriv (bernsteinKernel r k)) x))
  simp only [cutKernel, add_sub_cancel_left]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi'.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
    intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul, sub_zero,
    show (∫ a in (0 : ℝ)..1-x, cutRow a (a+x)) = -2*boundaryV x from arcInteraction_cut hx,
    bernstein_step hk, countKernel, Nat.cast_add, Nat.cast_one]
  linear_combination (boundaryV x/((r : ℝ)+1)) * bernstein_step_second hk x

theorem cutCount_average (hr : 1 ≤ r) (hk : k ≤ r) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ a in (0 : ℝ)..1-x, ∫ T in countEvent a (a+x) r k, cutDensity T ∂uniformBoundaries r) =
      ((r : ℝ)+1-k)/(r+1) * countKernel (r+1) k x := by
  rw [← cutKernel_average hk hx]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (sub_nonneg.mpr hx.2)]
  intro a ha
  exact cutCount_law ha.1 (by linarith [hx.1]) (by linarith [ha.2]) hr hk

end Vienna27B.RationalCertificate
