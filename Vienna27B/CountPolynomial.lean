module

public import Vienna27B.CountIntegral

@[expose] public section

noncomputable section

open Real Finset

namespace Vienna27B.RationalCertificate

variable {d : ℕ}

theorem bernstein_generating (d : ℕ) (z x : ℝ) :
    (∑ k ∈ range (d+1), bernsteinKernel d k x * z^k) = (1-x+x*z)^d := by
  rw [add_comm (1-x), add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [bernsteinKernel, mul_pow]
  ring

theorem first_generating (d : ℕ) (z x : ℝ) :
    (∑ k ∈ range (d+1), deriv (bernsteinKernel d k) x * z^k) =
      d * (1-x+x*z)^(d-1)*(z-1) := by
  have hd := HasDerivAt.fun_sum (u := range (d+1))
    (A := fun k y => bernsteinKernel d k y * z^k)
    (A' := fun k => deriv (bernsteinKernel d k) x * z^k)
    (fun k _ => (bernsteinKernel_analytic d k x).differentiableAt.hasDerivAt.mul_const _)
  simp_rw [bernstein_generating] at hd
  have ha := (((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_id' x).mul_const z)).pow d
  exact (hd.unique ha).trans (by simp only [Pi.add_apply]; ring)

theorem second_generating (hd : 1 ≤ d) (z x : ℝ) :
    (∑ k ∈ range (d+1), deriv (deriv (bernsteinKernel d k)) x * z^k) =
      d * ((d : ℝ)-1)*(z-1)^2*(1-x+x*z)^(d-2) := by
  have ht := HasDerivAt.fun_sum (u := range (d+1))
    (A := fun k y => deriv (bernsteinKernel d k) y * z^k)
    (A' := fun k => deriv (deriv (bernsteinKernel d k)) x * z^k)
    (fun k _ => (bernsteinKernel_analytic d k x).deriv.differentiableAt.hasDerivAt.mul_const _)
  simp_rw [first_generating] at ht
  have ha := (((hasDerivAt_id' x).const_sub 1).add ((hasDerivAt_id' x).mul_const z)).pow (d-1)
  refine (ht.unique ((ha.const_mul (d : ℝ)).mul_const (z-1))).trans ?_
  rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, show d-1-1=d-2 by omega]
  simp only [Pi.add_apply]
  ring

theorem countKernel_generating (hd : 2 ≤ d) (z x : ℝ) :
    (∑ k ∈ range (d+1), countKernel d k x * z^k) =
      (1-x+x*z)^d + ((d : ℝ)-1)*boundaryV x*(z-1)^2*(1-x+x*z)^(d-2) := by
  have hp : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have he (k : ℕ) : countKernel d k x * z^k = bernsteinKernel d k x*z^k +
      boundaryV x/d * (deriv (deriv (bernsteinKernel d k)) x * z^k) := by
    rw [countKernel]
    ring
  simp_rw [he, sum_add_distrib, bernstein_generating, ← mul_sum, second_generating (show 1 ≤ d by omega)]
  field_simp

open Polynomial in
theorem coefficients_unique {f g : ℕ → ℝ} (h : ∀ z : ℝ,
    ∑ k ∈ range (d+1), f k * z^k = ∑ k ∈ range (d+1), g k * z^k)
    {m : ℕ} (hm : m ≤ d) : f m = g m := by
  let p (a : ℕ → ℝ) : Polynomial ℝ := ∑ k ∈ range (d+1), C (a k) * X^k
  have he : p f = p g := by
    apply Polynomial.funext
    intro z
    simpa [p, eval_finsetSum] using h z
  have hc (a : ℕ → ℝ) : (p a).coeff m = a m := by
    have ht : m ∈ range (d+1) := mem_range.mpr (by omega)
    simp [p, finsetSum_coeff, ht]
  rw [← hc f, ← hc g, he]

end Vienna27B.RationalCertificate
