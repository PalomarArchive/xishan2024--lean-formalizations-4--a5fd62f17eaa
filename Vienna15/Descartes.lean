module

public import Vienna15.Variations
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.Splits

@[expose] public section

noncomputable section

open Polynomial

namespace Vienna15

private def entryValue (x : ℕ × Bool) : ℤ := if x.2 then 1 else -1

private theorem entryValue_ne_zero (x : ℕ × Bool) : entryValue x ≠ 0 := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [entryValue]

private theorem variations_eq_list_variations (xs : List (ℕ × Bool)) :
    variations xs = (xs.map entryValue).signVariations := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => simp [variations, variationsFrom]
    | cons b t =>
      rw [List.map_cons, List.map_cons,
        List.signVariations_cons_cons_of_ne_zero _ (entryValue_ne_zero a) (entryValue_ne_zero b)]
      rw [← List.map_cons, ← ih]
      have he : (if SignType.sign (entryValue a) = SignType.sign (entryValue b) then 0 else 1) =
          signChange a b := by
        obtain ⟨i,p⟩ := a
        obtain ⟨j,q⟩ := b
        cases p <;> cases q <;> simp [entryValue, signChange]
      rw [he]
      simp only [variations, variationsFrom]
      omega

private theorem signedEntries_values (indices : List ℕ) (a : ℕ → ℝ) :
    (signedEntries indices (fun i => coeffSign (a i))).map entryValue =
      (indices.map (fun i => coeffSign (a i))).filter (fun r => !decide (r = 0)) := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [signedEntries, List.filterMap_cons, List.map_cons, List.filter_cons] at *
    rcases lt_trichotomy (a i) 0 with hi | hi | hi
    · have hn : coeffSign (a i) = -1 := by simp [coeffSign, hi, not_lt_of_ge hi.le]
      simp [hn, entryValue, ih]
    · have hz : coeffSign (a i) = 0 := by simp [coeffSign, hi]
      simp [hz, ih]
    · have hp : coeffSign (a i) = 1 := by simp [coeffSign, hi]
      simp [hp, entryValue, ih]

private theorem sign_coeffSign (x : ℝ) : SignType.sign (coeffSign x) = SignType.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [coeffSign, h, not_lt_of_ge h.le]
  · simp [coeffSign]
  · simp [coeffSign, h]

theorem variations_signedEntries_coeffSign (indices : List ℕ) (a : ℕ → ℝ) :
    variations (signedEntries indices (fun i => coeffSign (a i))) =
      (indices.map a).signVariations := by
  rw [variations_eq_list_variations, signedEntries_values, List.signVariations_filter_ne_zero]
  change (indices.map (coeffSign ∘ a)).signVariations = (indices.map a).signVariations
  rw [← List.map_map]
  exact List.signVariations_map sign_coeffSign _

/-- The sparse exponent representation in the spectral criterion agrees with
the polynomial sign variations in Descartes' rule. -/
theorem descartes_for_spectral_entries (P : ℝ[X]) (hp : P ≠ 0) :
    P.roots.countP (0 < ·) ≤
      variations (signedEntries (List.range (P.natDegree + 1)).reverse
        (fun i => coeffSign (P.coeff i))) := by
  rw [variations_signedEntries_coeffSign, ← coeffList_of_ne_zero hp]
  exact roots_countP_pos_le_signVariations P


theorem coeff_neg_argument (P : ℝ[X]) (i : ℕ) :
    (P.comp (-X)).coeff i = (-1 : ℝ)^i * P.coeff i := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [add_comp, coeff_add, hp, hq, mul_add]
  | monomial j r =>
    have he : (- (X : ℝ[X])) ^ j = C ((-1 : ℝ)^j) * X ^ j := by
      rw [← neg_one_mul (X : ℝ[X]), mul_pow]
      exact congrArg (fun P : ℝ[X] => P * X ^ j) (by simpa only [map_neg, map_one] using (map_pow (C : ℝ →+* ℝ[X]) (-1 : ℝ) j).symm)
    rw [monomial_comp, he, ← mul_assoc, ← map_mul, coeff_C_mul_X_pow, coeff_monomial]
    by_cases h : i = j
    · subst j
      simp [mul_comm]
    · simp [h, Ne.symm h]

private theorem coeffSign_neg_value (r : ℝ) : coeffSign (-r) = -coeffSign r := by
  rcases lt_trichotomy r 0 with h | rfl | h
  · have h₁ : 0 < -r := neg_pos.mpr h
    simp [coeffSign, h, h₁, not_lt_of_ge h.le]
  · simp [coeffSign]
  · have h₁ : -r < 0 := neg_neg_of_pos h
    simp [coeffSign, h, h₁, not_lt_of_ge h₁.le]

theorem descartes_for_spectral_entries_negative (P : ℝ[X]) (hp : P ≠ 0) :
    P.roots.countP (· < 0) ≤
      variations ((signedEntries (List.range (P.natDegree + 1)).reverse
        (fun i => coeffSign (P.coeff i))).map parityFlip) := by
  have hd : (P.comp (-X)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  have hn := descartes_for_spectral_entries (P.comp (-X)) (comp_neg_X_eq_zero_iff.not.mpr hp)
  rw [roots_comp_neg_X, Multiset.countP_map, hd] at hn
  simp only [neg_pos] at hn
  have hs (i) : coeffSign ((P.comp (-X)).coeff i) =
      (if i % 2 = 0 then coeffSign (P.coeff i) else -coeffSign (P.coeff i)) := by
    rw [coeff_neg_argument]
    by_cases hi : i % 2 = 0
    · have he : Even i := Nat.even_iff.mpr hi
      rw [ite_eq_left hi, he.neg_one_pow, one_mul]
    · have ho : Odd i := Nat.not_even_iff_odd.mp (fun h => hi (Nat.even_iff.mp h))
      rw [ite_eq_right hi, ho.neg_one_pow, neg_one_mul, coeffSign_neg_value]
  simp_rw [hs, signedEntries_neg_argument] at hn
  simpa only [Multiset.countP_eq_card_filter] using hn


def polynomialSignedEntries (P : ℝ[X]) : List (ℕ × Bool) :=
  signedEntries (List.range (P.natDegree + 1)).reverse (fun i => coeffSign (P.coeff i))

theorem polynomialSignedEntries_pairwise (P : ℝ[X]) :
    List.Pairwise (fun x y : ℕ × Bool => y.1 < x.1) (polynomialSignedEntries P) := by
  have h : List.Pairwise (fun i j : ℕ => j < i) (List.range (P.natDegree + 1)).reverse :=
    List.pairwise_reverse.mpr List.pairwise_lt_range
  apply h.filterMap
  intro i j hij a ha b hb
  have he {k c} (hh : ((if coeffSign (P.coeff k) = 0 then none
      else some (k, decide (0 < coeffSign (P.coeff k)))) : Option (ℕ × Bool)) = some c) :
      c.1 = k := by
    split at hh
    · contradiction
    · exact (congrArg Prod.fst (Option.some.inj hh)).symm
  rw [he ha, he hb]
  exact hij

theorem polynomialSignedEntries_bounds (P : ℝ[X]) {z : ℕ × Bool}
    (hz : z ∈ polynomialSignedEntries P) :
    P.natTrailingDegree ≤ z.1 ∧ z.1 ≤ P.natDegree := by
  unfold polynomialSignedEntries signedEntries at hz
  obtain ⟨j, hj, hz⟩ := List.mem_filterMap.mp hz
  split at hz
  · contradiction
  · rename_i h
    have hz₁ : j = z.1 := congrArg Prod.fst (Option.some.inj hz)
    have hj' : j < P.natDegree + 1 := by simpa using hj
    have h₁ : P.natTrailingDegree ≤ j := by
      by_contra hk
      have hc := coeff_eq_zero_of_lt_natTrailingDegree (p := P) (not_le.mp hk)
      exact h (by simp [hc, coeffSign])
    omega

private theorem real_roots_trichot (s : Multiset ℝ) [DecidableEq ℝ] :
    s.countP (0 < ·) + s.countP (· < 0) + s.count 0 = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rcases lt_trichotomy a 0 with h | rfl | h
    · simp [h, not_lt_of_ge h.le, Ne.symm h.ne]
      omega
    · simp
      omega
    · simp [h, not_lt_of_ge h.le, h.ne]
      omega

/-- For a real-rooted polynomial, Descartes' two bounds are each exact, with
multiplicity and with the zero roots removed. -/
theorem descartes_exact_of_splits (P : ℝ[X]) (hp : P ≠ 0) (hs : P.Splits) :
    variations (polynomialSignedEntries P) = P.roots.countP (0 < ·) ∧
    variations ((polynomialSignedEntries P).map parityFlip) = P.roots.countP (· < 0) := by
  classical
  have hpos := descartes_for_spectral_entries P hp
  have hneg := descartes_for_spectral_entries_negative P hp
  change P.roots.countP (0 < ·) ≤ variations (polynomialSignedEntries P) at hpos
  change P.roots.countP (· < 0) ≤ variations ((polynomialSignedEntries P).map parityFlip) at hneg
  have hc := real_roots_trichot P.roots
  rw [← hs.natDegree_eq_card_roots, count_roots, rootMultiplicity_eq_natTrailingDegree'] at hc
  cases hL : polynomialSignedEntries P with
  | nil =>
    rw [hL] at hpos hneg
    simp [variations] at hpos hneg ⊢
    omega
  | cons a l =>
    have hpw := polynomialSignedEntries_pairwise P
    rw [hL] at hpw hpos hneg
    have ha := polynomialSignedEntries_bounds P (z := a) (by simp [hL])
    obtain ⟨b, hb⟩ : ∃ b, (a :: l).getLast? = some b := by
      cases h : (a :: l).getLast? with
      | none => simp at h
      | some b => exact ⟨b, rfl⟩
    have hb' := polynomialSignedEntries_bounds P (z := b) (by
      rw [hL]
      exact List.mem_of_getLast? hb)
    have hv := variations_add_parityFlip_le hpw hb
    omega

end Vienna15
