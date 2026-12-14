module

public import Vienna27B.FourierReduction
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

noncomputable section

open scoped BigOperators Matrix

namespace Vienna27B

theorem phase_nat_mul (x : ℝ) (j : ℕ) : phase (x * j) = phase x ^ j := by
  unfold phase
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_eq_one_iff (x : ℝ) : phase x = 1 ↔ ∃ m : ℤ, x = 2 * Real.pi * m := by
  unfold phase
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have h := congrArg Complex.im hm
    simpa [Complex.mul_im, mul_comm] using h
  · rintro ⟨m, rfl⟩
    use m
    push_cast
    ring

private theorem distinct_phase {d : ℕ} {a b : Fin d} (hab : a ≠ b) :
    phase (2 * Real.pi * ((a.val : ℝ) - b.val) / d) ≠ 1 := by
  intro h
  obtain ⟨m, hm⟩ := (phase_eq_one_iff _).mp h
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  have ha : (a.val : ℝ) < d := by exact_mod_cast a.isLt
  have hb : (b.val : ℝ) < d := by exact_mod_cast b.isLt
  have ha0 : 0 ≤ (a.val : ℝ) := by positivity
  have hb0 : 0 ≤ (b.val : ℝ) := by positivity
  have hp : 0 < 2 * Real.pi := by positivity
  have he : (a.val : ℝ) - b.val = (m : ℝ) * d := by
    have he' := (div_eq_iff hd.ne').mp hm
    apply mul_left_cancel₀ hp.ne'
    calc
      (2 * Real.pi) * ((a.val : ℝ) - b.val) = (2 * Real.pi * (m : ℝ)) * d := he'
      _ = (2 * Real.pi) * ((m : ℝ) * d) := mul_assoc _ _ _
  have hleft : (-1 : ℝ) < m := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [← he]
    linarith
  have hright : (m : ℝ) < 1 := by
    apply (mul_lt_mul_iff_left₀ hd).mp
    rw [← he]
    linarith
  have hm₀ : m = 0 := by
    have hm₁ : (-1 : ℤ) < m := by exact_mod_cast hleft
    have hm₂ : m < (1 : ℤ) := by exact_mod_cast hright
    omega
  simp only [hm₀, Int.cast_zero, zero_mul, sub_eq_zero] at he
  exact hab (Fin.ext (by exact_mod_cast he))

theorem phase_orthogonality {d : ℕ} (a b : Fin d) :
    ∑ j : Fin d, phase (2 * Real.pi * ((a.val : ℝ) - b.val) * j.val / d) =
      if a = b then (d : ℂ) else 0 := by
  by_cases hab : a = b
  · subst b
    simp [phase_zero, nsmul_eq_mul]
  · rw [ite_eq_right hab]
    let x : ℝ := 2 * Real.pi * ((a.val : ℝ) - b.val) / d
    have hx : phase x ≠ 1 := distinct_phase hab
    have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt).ne'
    have hp : phase x ^ d = 1 := by
      rw [← phase_nat_mul, show x * d = 2 * Real.pi * ((a.val : ℝ) - b.val) by
        simp [x, hd]]
      apply (phase_eq_one_iff _).mpr
      refine ⟨(a.val : ℤ) - b.val, ?_⟩
      push_cast
      rfl
    have hp' : ∑ j ∈ Finset.range d, phase x ^ j = 0 := by
      have h := geom_sum_mul (phase x) d
      rw [hp, sub_self] at h
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hx)
    calc
      _ = ∑ j : Fin d, phase x ^ j.val := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← phase_nat_mul]
        congr 1
        dsimp [x]
        ring
      _ = _ := by rw [Fin.sum_univ_eq_sum_range]; exact hp'

/-- The unnormalized finite Fourier transform. -/
def finiteFourier {d : ℕ} (f : Fin d → ℂ) (j : Fin d) : ℂ :=
  ∑ a : Fin d, f a * phase (-2 * Real.pi * a.val * j.val / d)

/-- Finite Fourier inversion without division, so no auxiliary positivity
conditions need be added to the statement. -/
theorem finiteFourier_inversion {d : ℕ} (f : Fin d → ℂ) (a : Fin d) :
    ∑ j : Fin d, finiteFourier f j * phase (2 * Real.pi * a.val * j.val / d) =
      (d : ℂ) * f a := by
  unfold finiteFourier
  simp only [Finset.sum_mul, mul_assoc (G := ℂ), ← phase_add]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have h (b : Fin d) :
      (∑ j : Fin d, phase
        (-2 * Real.pi * b.val * j.val / d + 2 * Real.pi * a.val * j.val / d)) =
      if a = b then (d : ℂ) else 0 := by
    rw [← phase_orthogonality]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    ring
  simp_rw [h, mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact mul_comm _ _


private theorem weighted_geom_identity (x : ℂ) (d : ℕ) :
    (1 - x) * (∑ i ∈ Finset.range d, (i : ℂ) * x ^ i) =
      (∑ i ∈ Finset.range d, x ^ i) + (1 - (d : ℂ)) * x ^ d - 1 := by
  induction d with
  | zero => simp
  | succ d ih =>
    simp only [Finset.sum_range_succ, Nat.cast_succ, mul_add, ih, pow_succ]
    ring

/-- The first moment of a nonconstant root-of-unity character. -/
theorem weighted_root_sum (x : ℂ) (d : ℕ) (hpow : x ^ d = 1) (hx : x ≠ 1) :
    (∑ i ∈ Finset.range d, (i : ℂ) * x ^ i) = -(d : ℂ) / (1 - x) := by
  have hg := geom_sum_mul x d
  rw [hpow, sub_self] at hg
  have hg' := (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr hx)
  apply (eq_div_iff (sub_ne_zero.mpr hx.symm)).mpr
  rw [mul_comm, weighted_geom_identity, hg', hpow]
  ring

/-- Extract the first moment by multiplying pointwise Fourier inversion by
the outcome number and then exchanging the finite sums. -/
theorem finiteFourier_firstMoment {d : ℕ} (f : Fin d → ℂ) :
    (d : ℂ) * (∑ a : Fin d, f a * a.val) =
      ∑ j : Fin d, finiteFourier f j *
        ∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * j.val / d) := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc (G := ℂ), ← finiteFourier_inversion]
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem phase_weight_nonzero {d : ℕ} [NeZero d] (j : Fin d) (h : j ≠ 0) :
    (∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * j.val / d)) =
      -(d : ℂ) / (1 - phase (2 * Real.pi * j.val / d)) := by
  let x : ℝ := 2 * Real.pi * j.val / d
  have hc (a : Fin d) : phase (2 * Real.pi * a.val * j.val / d) = phase x ^ a.val := by
    rw [← phase_nat_mul]
    congr 1
    dsimp [x]
    ring
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun a : ℕ => (a : ℂ) * phase x ^ a)]
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne d)
  apply weighted_root_sum
  · rw [← phase_nat_mul, show x * d = 2 * Real.pi * j.val by simp [x, hd]]
    exact phase_integer_turn (j.val : ℤ)
  · simpa [x] using (distinct_phase (a := j) (b := 0) h)


theorem normalizedTransport_fourier {n d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (P : Strategy n d) (j : Fin d) :
    phase (Real.pi * j.val / (2 * d)) *
        (((FourierTransport P 0)ᴴ * FourierTransport P j).trace / (4 * n)) =
      finiteFourier (fun a => (residueProbability P a : ℂ)) j := by
  rw [finiteFourier]
  have h := FourierTransport_probability hd P 0 j
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  ring

theorem transport_firstMoment {n d : ℕ} [NeZero d] (hd : 2 ≤ d) (P : Strategy n d) :
    (d : ℂ) * (∑ a : Fin d, (residueProbability P a : ℂ) * a.val) =
      ∑ j : Fin d, (phase (Real.pi * j.val / (2 * d)) *
        (((FourierTransport P 0)ᴴ * FourierTransport P j).trace / (4 * n))) *
        ∑ a : Fin d, (a.val : ℂ) * phase (2 * Real.pi * a.val * j.val / d) := by
  simp_rw [normalizedTransport_fourier hd]
  exact finiteFourier_firstMoment _

theorem bellValue_probability {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d) :
    bellValue P =
      4 - (8 / ((d : ℝ) - 1)) * (∑ a : Fin d, residueProbability P a * a.val) := by
  rw [bellValue_mass]
  congr 1
  simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero, residueProbability]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℝ) - 1 ≠ 0 := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have he : (∑ a : Fin d, (residueMass P a).re / (4 * n) * (a.val : ℝ)) =
      (∑ a : Fin d, (residueMass P a).re * (a.val : ℝ)) / (4 * n) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro a _
    ring
  rw [he]
  field_simp
  ring

end Vienna27B
