module

public import Vienna15.StationaryTrace
public import Vienna15.HermiteTrace

@[expose] public section

noncomputable section
open MvPolynomial Matrix
namespace Vienna15

variable {σ R : Type*} [Fintype σ] [CommRing R]

open Classical in
/-- Reduction with a common denominator. Each replacement consumes one
power of the parameter. Remaining powers multiply the terminal coordinate. -/
def clearedMonomial (q : ℕ) (tail : σ → MvPolynomial σ R) (t : R)
    (a : σ → Fin q) : ℕ → (σ →₀ ℕ) → R
  | 0, u => if u = boxExponent a then 1 else 0
  | k + 1, u =>
    if h : ∃ i, q ≤ u i then
      ∑ w ∈ (tail h.choose).support, (tail h.choose).coeff w *
        clearedMonomial q tail t a k (u - Finsupp.single h.choose q + w)
    else t ^ (k+1) * (if u = boxExponent a then 1 else 0)

variable (q : ℕ) (tail : σ → MvPolynomial σ R) (t : R) (φ : R →+* ℝ)

def specializedTail (i : σ) : MvPolynomial σ ℝ :=
  C (φ t)⁻¹ * MvPolynomial.map φ (tail i)

omit [Fintype σ] in
theorem degree_map_le {S : Type*} [CommRing S] (ψ : R →+* S) (p : MvPolynomial σ R) :
    (MvPolynomial.map ψ p).totalDegree ≤ p.totalDegree := by
  unfold MvPolynomial.totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset ψ p)

omit [Fintype σ] in
theorem specializedTail_degree (hd : ∀ i, (tail i).totalDegree < q) :
    ∀ i, (specializedTail tail t φ i).totalDegree < q := by
  intro i
  refine (totalDegree_mul _ _).trans_lt ?_
  rw [totalDegree_C, zero_add]
  exact (degree_map_le _ _).trans_lt (hd i)

variable (hd : ∀ i, (tail i).totalDegree < q)

theorem normalCoordinate_monomial (a : σ → Fin q) (u : σ →₀ ℕ) (c : R) :
    normalCoordinate q tail hd a (monomial u c) =
      c * normalCoordinate q tail hd a (monomial u 1) := by
  classical
  simp only [normalCoordinate, normalFunctional_monomial, one_mul]

theorem eval_clearedMonomial (ht : φ t ≠ 0) (s : ℕ)
    (hs : ∀ i, (tail i).totalDegree + s ≤ q)
    (a : σ → Fin q) (k : ℕ) (u : σ →₀ ℕ) (hu : expDegree u < q + k*s) :
    φ (clearedMonomial q tail t a k u) =
      φ t ^ k * normalCoordinate q (specializedTail tail t φ)
        (specializedTail_degree q tail t φ hd) a (monomial u 1) := by
  classical
  let F := normalCoordinate q (specializedTail tail t φ)
    (specializedTail_degree q tail t φ hd) a
  have hbox (v : σ →₀ ℕ) (hv : ∀ i, v i < q) :
      F (monomial v 1) = if v = boxExponent a then 1 else 0 := by
    unfold F normalCoordinate
    rw [normalFunctional_monomial, one_mul, reduceMonomial_box _ _ _ _ _ hv]
  change _ = _ * F _
  induction k generalizing u with
  | zero =>
    have hv (i : σ) : u i < q := by
      have hx : u i ≤ expDegree u := Finset.single_le_sum (f := fun j => u j)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [hbox u hv, clearedMonomial, pow_zero, one_mul]
    split <;> simp
  | succ k ih =>
    rw [clearedMonomial]
    split
    · rename_i h
      let i := h.choose
      have hi : q ≤ u i := h.choose_spec
      let v := u - Finsupp.single i q
      have he : v + Finsupp.single i q = u := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have hv : expDegree u = expDegree v + q := by
        rw [← he, expDegree_add, expDegree_single]
      have step : F (monomial u 1) =
          ∑ w ∈ (tail i).support, ((φ t)⁻¹ * φ ((tail i).coeff w)) *
            F (monomial (v+w) 1) := by
        conv_lhs => rw [← he, monomial_add_single]
        unfold F normalCoordinate
        rw [normalFunctional_mul]
        change F (monomial v 1 * (C (φ t)⁻¹ * MvPolynomial.map φ (tail i))) = _
        conv_lhs => rw [(tail i).as_sum, map_sum, Finset.mul_sum, Finset.mul_sum, map_sum]
        apply Finset.sum_congr rfl
        intro w _
        rw [MvPolynomial.map_monomial, C_mul_monomial, monomial_mul_monomial, one_mul]
        exact normalCoordinate_monomial _ _ _ _ _ _
      rw [step, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro w hw
      have hw' : expDegree w ≤ (tail i).totalDegree := expDegree_le hw
      have hvs : expDegree (v+w) < q + k*s := by
        rw [expDegree_add]
        have := hs i
        rw [Nat.succ_mul] at hu
        omega
      change φ ((tail i).coeff w * clearedMonomial q tail t a k (v+w)) = _
      rw [map_mul, ih _ hvs, pow_succ]
      field_simp
    · rename_i h
      rw [hbox u (by simpa using h), map_mul, map_pow]
      split <;> simp

end Vienna15
