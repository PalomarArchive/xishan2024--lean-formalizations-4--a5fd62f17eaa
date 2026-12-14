module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-! Signs selected by consecutive positive infinitesimals in the spectral test. -/

noncomputable section

open Filter Polynomial Set
open scoped Topology

namespace Vienna15

/-- Three-valued sign, with a separate value for a vanishing coefficient. -/
def coeffSign (x : ℝ) : ℤ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

@[simp] theorem coeffSign_zero : coeffSign 0 = 0 := by simp [coeffSign]

theorem coeffSign_eq_zero_iff {x : ℝ} : coeffSign x = 0 ↔ x = 0 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [coeffSign, h, not_lt_of_ge h.le, ne_of_lt h]
  · simp
  · simp [coeffSign, h, ne_of_gt h]

theorem coeffSign_mul_of_pos {a b : ℝ} (h : 0 < a) : coeffSign (a * b) = coeffSign b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab := mul_neg_of_pos_of_neg h hb
    simp [coeffSign, hb, hab, not_lt_of_ge hb.le, not_lt_of_ge hab.le]
  · simp
  · simp [coeffSign, hb, mul_pos h hb]

/-- The eventual sign from the right is the sign of the lowest nonzero coefficient. -/
theorem eventually_coeffSign_eval (p : ℝ[X]) :
    ∀ᶠ x : ℝ in 𝓝[>] 0, coeffSign (p.eval x) = coeffSign p.trailingCoeff := by
  by_cases hp : p = 0
  · subst p
    simp
  let k := p.rootMultiplicity 0
  let g := p /ₘ X ^ k
  have hfact : X ^ k * g = p := by
    simpa [g, k] using p.pow_mul_divByMonic_rootMultiplicity_eq 0
  have hg : g.eval 0 = p.trailingCoeff := by
    simpa [g, k] using (Polynomial.eval_divByMonic_eq_trailingCoeff_comp (p := p) (t := (0 : ℝ)))
  have hne : p.trailingCoeff ≠ 0 := Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp
  have hevent : ∀ᶠ x in 𝓝[>] (0 : ℝ), coeffSign (g.eval x) = coeffSign p.trailingCoeff := by
    rcases lt_or_gt_of_ne hne with hn | hpos
    · have e : ∀ᶠ x in 𝓝 (0 : ℝ), g.eval x < 0 :=
        g.continuous.continuousAt.eventually_lt continuousAt_const (hg ▸ hn)
      filter_upwards [e.filter_mono nhdsWithin_le_nhds] with x hx
      simp [coeffSign, hn, hx, not_lt_of_ge hn.le, not_lt_of_ge hx.le]
    · have e : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < g.eval x :=
        continuousAt_const.eventually_lt g.continuous.continuousAt (hg ▸ hpos)
      filter_upwards [e.filter_mono nhdsWithin_le_nhds] with x hx
      simp [coeffSign, hpos, hx]
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hevent] with x hx hsign
  have heval : p.eval x = x ^ k * g.eval x := by
    simpa using (congrArg (eval x) hfact).symm
  rw [heval, coeffSign_mul_of_pos (pow_pos (show 0 < x from hx) _), hsign]

/-- Interpret a coefficient as a polynomial in ε whose coefficients are polynomials in η.
The trailing coefficients select the first pair in lexicographic order (ε, η). -/
def lexCoeffSign (p : Polynomial ℝ[X]) : ℤ :=
  coeffSign p.trailingCoeff.trailingCoeff

/-- First take ε to zero for fixed small positive η, then take η to zero. -/
theorem eventually_eventually_coeffSign_eval (p : Polynomial ℝ[X]) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      coeffSign ((p.map (Polynomial.evalRingHom η)).eval ε) = lexCoeffSign p := by
  by_cases hp : p = 0
  · subst p
    simp [lexCoeffSign]
  let k := p.natTrailingDegree
  have hne : p.trailingCoeff.trailingCoeff ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr
      (Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr hp)
  filter_upwards [eventually_coeffSign_eval p.trailingCoeff] with η hη
  let q := p.map (Polynomial.evalRingHom η)
  have hk : q.coeff k = p.trailingCoeff.eval η := by
    rw [show q = p.map (Polynomial.evalRingHom η) from rfl, Polynomial.coeff_map]
    rfl
  have hqk : q.coeff k ≠ 0 := by
    intro hz
    rw [hk, ← coeffSign_eq_zero_iff, hη, coeffSign_eq_zero_iff] at hz
    exact hne hz
  have hq : q ≠ 0 := by
    intro hz
    exact hqk (by simp [hz])
  have hdeg : q.natTrailingDegree = k :=
    le_antisymm (Polynomial.natTrailingDegree_le_of_ne_zero hqk)
      (Polynomial.le_natTrailingDegree hq fun n hn => by
        rw [show q = p.map (Polynomial.evalRingHom η) from rfl, Polynomial.coeff_map,
          Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hn, map_zero])
  have htrail : q.trailingCoeff = p.trailingCoeff.eval η := by
    rw [Polynomial.trailingCoeff, hdeg, hk]
  filter_upwards [eventually_coeffSign_eval q] with ε hε
  exact hε.trans (by rw [htrail]; exact hη)

end Vienna15
