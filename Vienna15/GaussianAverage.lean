module

public import Vienna15.PhaseAverage
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Vienna15

theorem factorial_integral (n : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x^n) = n.factorial := by
  have h := Real.Gamma_eq_integral (show 0 < (n : ℝ) + 1 by positivity)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simpa only [Real.rpow_natCast] using h.symm

theorem factorial_integrable (n : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x^n) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    Real.GammaIntegral_convergent (show 0 < (n : ℝ)+1 by positivity)

variable {ι α : Type}

theorem radial_average (s : Finset ι) (a : ι → ℝ) (p : ι → ℕ)
    (h : ∀ t : ℝ, 0 < t → 0 ≤ ∑ i ∈ s, a i * t ^ p i) :
    0 ≤ ∑ i ∈ s, a i * ((p i).factorial : ℝ) := by
  have hn : 0 ≤ ∫ x in Ioi (0:ℝ), ∑ i ∈ s, a i * (Real.exp (-x) * x ^ p i) := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro x hx
    have hh := mul_nonneg (Real.exp_pos (-x)).le (h x hx)
    rw [Finset.mul_sum] at hh
    simpa only [mul_left_comm (Real.exp (-x))] using hh
  rw [integral_finsetSum s (fun i _ => (factorial_integrable (p i)).integrable.const_mul (a i))] at hn
  simpa only [integral_const_mul,factorial_integral] using hn

def gaussianPower (p q : ℕ) : ℂ :=
  if p = q then (p.factorial : ℂ) else 0

theorem gaussian_average_one (s : Finset ι) (a : ι → ℂ) (p q : ι → ℕ)
    (h : ∀ z : ℂ, 0 ≤ (∑ i ∈ s, a i * (z ^ p i * (star z) ^ q i)).re) :
    0 ≤ (∑ i ∈ s, a i * gaussianPower (p i) (q i)).re := by
  let b := fun i => if p i = q i then (a i).re else 0
  have hb (t : ℝ) (ht : 0 < t) : 0 ≤ ∑ i ∈ s, b i * t ^ p i := by
    have hh := diagonal_powers_nonneg s p q a h (Real.sqrt t : ℂ)
    rw [Complex.re_sum] at hh
    refine hh.trans_eq (Finset.sum_congr rfl fun i _ => ?_)
    by_cases he : p i = q i
    · rw [ite_eq_left he, ← he, ← mul_pow, Complex.star_def, Complex.mul_conj,
        Complex.normSq_ofReal, ← sq, Real.sq_sqrt ht.le, ← Complex.ofReal_pow]
      simp only [b, he, ite_true, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    · simp [b,he]
  rw [Complex.re_sum]
  refine (radial_average s b p hb).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
  by_cases he : p i = q i <;> simp [gaussianPower,b,he,Complex.mul_re]

theorem gaussian_average (s : Finset ι) (t : Finset α) (a : ι → ℂ) (p q : ι → α → ℕ)
    (h : ∀ z : α → ℂ, 0 ≤ (∑ i ∈ s,
      a i * ∏ j ∈ t, z j ^ p i j * (star (z j)) ^ q i j).re) :
    0 ≤ (∑ i ∈ s, a i * ∏ j ∈ t, gaussianPower (p i j) (q i j)).re := by
  induction t using Finset.induction_on generalizing a with
  | empty => simpa using h 0
  | @insert j t hj ih =>
    let b := fun i => a i * gaussianPower (p i j) (q i j)
    have hb (z : α → ℂ) : 0 ≤ (∑ i ∈ s,
        b i * ∏ r ∈ t, z r ^ p i r * (star (z r)) ^ q i r).re := by
      let c := fun i => a i * ∏ r ∈ t, z r ^ p i r * (star (z r)) ^ q i r
      have hc (w : ℂ) : 0 ≤ (∑ i ∈ s, c i * (w ^ p i j * (star w) ^ q i j)).re := by
        refine (h (Function.update z j w)).trans_eq (congrArg Complex.re ?_)
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.prod_insert hj, Function.update_self]
        have he : (∏ r ∈ t, Function.update z j w r ^ p i r *
            (star (Function.update z j w r)) ^ q i r) =
            ∏ r ∈ t, z r ^ p i r * (star (z r)) ^ q i r := by
          refine Finset.prod_congr rfl fun r hr => ?_
          rw [Function.update_of_ne (show r ≠ j from fun e => hj (e ▸ hr))]
        rw [he]
        unfold c
        ring
      refine (gaussian_average_one s c (fun i => p i j) (fun i => q i j) hc).trans_eq
        (congrArg Complex.re (Finset.sum_congr rfl fun i _ => ?_))
      unfold b c
      ring
    simpa only [Finset.prod_insert hj, b, mul_assoc] using ih b hb

end Vienna15
