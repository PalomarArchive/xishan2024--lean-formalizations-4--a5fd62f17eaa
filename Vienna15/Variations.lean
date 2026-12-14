module

public import Vienna15.Signs

@[expose] public section

/-! Sign variations with sparse powers, including the parity transformation for t ↦ -t. -/

noncomputable section

open Filter Polynomial
open scoped Topology

namespace Vienna15

/-- A nonzero integer sign is represented by a Boolean at its exponent. -/
def signedEntries (indices : List ℕ) (sign : ℕ → ℤ) : List (ℕ × Bool) :=
  indices.filterMap fun i => if sign i = 0 then none else some (i, 0 < sign i)

def signChange (a b : ℕ × Bool) : ℕ := if a.2 = b.2 then 0 else 1

def variationsFrom (first : ℕ × Bool) (rest : List (ℕ × Bool)) : ℕ :=
  match rest with
  | [] => 0
  | x :: xs => signChange first x + variationsFrom x xs

/-- Number of adjacent changes once zeros have been removed. -/
def variations (xs : List (ℕ × Bool)) : ℕ :=
  match xs with
  | [] => 0
  | x :: ys => variationsFrom x ys

/-- Alternation by the actual exponent, not by the position in the compressed list. -/
def parityFlip (a : ℕ × Bool) : ℕ × Bool :=
  (a.1, if a.1 % 2 = 0 then a.2 else !a.2)

theorem signChange_add_parityFlip_le {a b : ℕ × Bool} (h : b.1 < a.1) :
    signChange a b + signChange (parityFlip a) (parityFlip b) ≤ a.1 - b.1 := by
  obtain ⟨a, sa⟩ := a
  obtain ⟨b, sb⟩ := b
  change b < a at h
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0 <;>
    cases sa <;> cases sb <;> simp [signChange, parityFlip, ha, hb] <;> omega

theorem variationsFrom_add_parityFlip_le {a b : ℕ × Bool} {l : List (ℕ × Bool)}
    (hs : List.Pairwise (fun x y => y.1 < x.1) (a :: l))
    (ht : (a :: l).getLast? = some b) :
    variationsFrom a l + variationsFrom (parityFlip a) (l.map parityFlip) ≤ a.1 - b.1 := by
  induction l generalizing a with
  | nil =>
    have hab : a = b := by simpa using ht
    simp [variationsFrom, hab]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hs
    have hac := hs.1 c (by simp)
    have hb := ih hs.2 (by simpa using ht)
    have hbc : b.1 ≤ c.1 := by
      have hm : b ∈ c :: cs := List.mem_of_getLast? (show (c :: cs).getLast? = some b by simpa using ht)
      rcases List.mem_cons.mp hm with h | h
      · simp [h]
      · exact Nat.le_of_lt ((List.pairwise_cons.mp hs.2).1 b h)
    have hh := signChange_add_parityFlip_le hac
    simp only [variationsFrom, List.map_cons]
    omega

/-- The two variation counts of a sparse list are bounded by the gap from its first
to its last exponent. Used with Descartes' inequalities to turn the bounds into equalities. -/
theorem variations_add_parityFlip_le {a b : ℕ × Bool} {l : List (ℕ × Bool)}
    (hs : List.Pairwise (fun x y => y.1 < x.1) (a :: l))
    (ht : (a :: l).getLast? = some b) :
    variations (a :: l) + variations ((a :: l).map parityFlip) ≤ a.1 - b.1 := by
  simpa [variations] using variationsFrom_add_parityFlip_le hs ht

/-- The sign lists from any finite set of coefficients simultaneously stabilize in
the prescribed iterated order. -/
theorem eventually_lex_signs_on_list (indices : List ℕ) (p : ℕ → Polynomial ℝ[X]) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      indices.map (fun i => coeffSign (((p i).map (Polynomial.evalRingHom η)).eval ε)) =
        indices.map (fun i => lexCoeffSign (p i)) := by
  induction indices with
  | nil => simp
  | cons a as ih =>
    filter_upwards [eventually_eventually_coeffSign_eval (p a), ih] with η hη htail
    filter_upwards [hη, htail] with ε hε hεtail
    simp only [List.map_cons, hε, hεtail]

/-- Multiplying coefficients by (-1)^i, without removing any additional entries. -/
theorem signedEntries_neg_argument (indices : List ℕ) (sign : ℕ → ℤ) :
    signedEntries indices (fun i => if i % 2 = 0 then sign i else -sign i) =
      (signedEntries indices sign).map parityFlip := by
  induction indices with
  | nil => simp [signedEntries]
  | cons i rest ih =>
    simp only [signedEntries, List.filterMap_cons] at *
    rw [ih]
    by_cases hi : i % 2 = 0
    · by_cases hz : sign i = 0 <;> simp [hi, hz, parityFlip]
    · rcases lt_trichotomy (sign i) 0 with hlt | hz | hgt
      · simp [hi, parityFlip, hlt, ne_of_lt hlt, not_lt_of_ge hlt.le]
      · simp [hi, hz]
      · simp [hi, parityFlip, hgt, ne_of_gt hgt, hgt.le]

/-- If the two variation lower bounds sum to the exponent gap, each
variation count attains its lower bound. -/
theorem rootCounts_eq_variations_of_bounds {a b : ℕ × Bool} {l : List (ℕ × Bool)}
    (hs : List.Pairwise (fun x y => y.1 < x.1) (a :: l))
    (ht : (a :: l).getLast? = some b)
    (positive negative : ℕ)
    (hp : positive ≤ variations (a :: l))
    (hn : negative ≤ variations ((a :: l).map parityFlip))
    (htotal : positive + negative = a.1 - b.1) :
    variations (a :: l) = positive ∧ variations ((a :: l).map parityFlip) = negative := by
  have h := variations_add_parityFlip_le hs ht
  omega

end Vienna15
