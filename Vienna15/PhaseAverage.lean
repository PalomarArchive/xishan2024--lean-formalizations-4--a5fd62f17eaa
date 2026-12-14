module

public import Vienna15.Specification
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

theorem phase_for_powers {p q : ℕ} (h : p ≠ q) :
    ∃ u : ℂ, u * star u = 1 ∧ u^p * (star u)^q = -1 := by
  have root (n : ℕ) (hn : 0 < n) : ∃ u : ℂ, u * star u = 1 ∧ u^n = -1 := by
    let t := Real.pi / n
    let u := Complex.exp ((t : ℂ) * Complex.I)
    refine ⟨u, ?_, ?_⟩
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        show ‖u‖ = 1 from Complex.norm_exp_ofReal_mul_I t, one_pow, Complex.ofReal_one]
    · unfold u t
      rw [← Complex.exp_nat_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        ← mul_assoc, mul_div_cancel₀ _ (by exact_mod_cast hn.ne'), Complex.exp_pi_mul_I]
  rcases lt_or_gt_of_ne h with hp|hq
  · obtain ⟨u,hu,he⟩ := root (q-p) (by omega)
    refine ⟨star u, by rw [star_star, mul_comm, hu],?_⟩
    rw [star_star, show q = p + (q-p) by omega, pow_add, ← mul_assoc,
      ← mul_pow, mul_comm (star u), hu, one_pow, one_mul, he]
  · obtain ⟨u,hu,he⟩ := root (p-q) (by omega)
    refine ⟨u,hu,?_⟩
    rw [show p = (p-q) + q by omega, pow_add, mul_assoc, ← mul_pow, hu,
      one_pow, mul_one, he]

/-- Successive averages of two rotations leave precisely the diagonal powers. -/
theorem diagonal_powers_nonneg {ι : Type} (s : Finset ι) (p q : ι → ℕ)
    (a : ι → ℂ) (h : ∀ z : ℂ, 0 ≤ (∑ i ∈ s, a i * (z ^ p i * (star z) ^ q i)).re)
    (z : ℂ) : 0 ≤ (∑ i ∈ s, if p i = q i then a i * (z ^ p i * (star z) ^ q i) else 0).re := by
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
  by_cases hd : ∀ i ∈ s, p i = q i
  · convert h z using 2
    exact Finset.sum_congr rfl fun i hi => ite_eq_left (hd i hi)
  push Not at hd
  obtain ⟨j,hj,hne⟩ := hd
  obtain ⟨u,hu,he⟩ := phase_for_powers hne
  let b (i : ι) := (a i + a i * (u ^ p i * (star u) ^ q i)) / 2
  have hb (w : ℂ) : 0 ≤ (∑ i ∈ s.erase j, b i * (w ^ p i * (star w) ^ q i)).re := by
    have heq : (∑ i ∈ s.erase j, b i * (w ^ p i * (star w) ^ q i)) =
        ((∑ i ∈ s, a i * (w ^ p i * (star w) ^ q i)) +
          ∑ i ∈ s, a i * ((u*w)^p i * (star (u*w))^q i)) / 2 := by
      have hdrop := Finset.add_sum_erase s (fun i => b i * (w ^ p i * (star w) ^ q i)) hj
      rw [show b j = 0 by unfold b; rw [he]; ring, zero_mul, zero_add] at hdrop
      rw [hdrop,
        ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, star_mul, mul_pow]
      unfold b
      ring
    rw [heq, Complex.div_ofNat_re, Complex.add_re]
    exact div_nonneg (add_nonneg (h w) (h (u*w))) (by norm_num)
  have hh := ih (s.erase j) (Finset.erase_ssubset hj) b hb
  rw [← Finset.add_sum_erase _ _ hj]
  simp only [hne, ite_false, zero_add]
  convert hh using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p i = q i
  · have heq : b i = a i := by
      unfold b
      rw [hi, ← mul_pow,hu,one_pow]
      ring
    rw [heq]
  · simp [hi]

end Vienna15
