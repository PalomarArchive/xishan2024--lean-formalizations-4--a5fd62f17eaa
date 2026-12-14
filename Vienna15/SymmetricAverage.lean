module

public import Vienna15.WordMultiplicity

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

variable {α ι : Type} [DecidableEq α] [Fintype α] [Fintype ι] {k : ℕ}

def wordKernel (x : α → ℂ) (v w : Fin k → α) : ℂ :=
  ∏ i, x i ^ wordCount v i * (star (x i)) ^ wordCount w i

def wordMoment (v w : Fin k → α) : ℂ :=
  ∏ i, gaussianPower (wordCount v i) (wordCount w i)

theorem wordKernel_factor (x : α → ℂ) (v w : Fin k → α) :
    wordKernel x v w = tensorWord x v * star (tensorWord x w) := by
  rw [wordKernel, Finset.prod_mul_distrib, tensorWord_counts,
    ← tensorWord_counts x w, star_prod]
  simp only [star_pow]

theorem wordKernel_diagonal (x : α → ℂ) (k : ℕ) (c : ℝ) :
    ∑ v : Fin k → α, (c : ℂ) * wordKernel x v v =
      ((c * (∑ i, Complex.normSq (x i)) ^ k : ℝ) : ℂ) := by
  rw [← tensorWord_mass, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [wordKernel_factor, Complex.star_def, Complex.mul_conj]

theorem wordMoment_diagonal (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) (c : ℝ) :
    ∑ v : Fin k → α, (c : ℂ) * wordMoment v v =
      ((c * ((Fintype.card α).ascFactorial k : ℝ) : ℝ) : ℂ) := by
  rw [← wordWeight_sum, Complex.ofReal_mul, ← Finset.mul_sum]
  simp [wordWeight,wordMoment,gaussianPower]

def wordValue (f : (Fin k → α) → ℂ) (x : α → ℂ) := ∑ v, f v * tensorWord x v

theorem wordKernel_quadratic (x : α → ℂ) (f : (Fin k → α) → ℂ) :
    ∑ w, ∑ v, (f v * star (f w)) * wordKernel x v w =
      (Complex.normSq (wordValue f x) : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def, wordValue, star_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [wordKernel_factor, star_mul]
  ring

theorem wordMoment_quadratic (f : (Fin k → α) → ℂ)
    (hf : ∀ (v : Fin k → α) (π : Equiv.Perm (Fin k)), f (v ∘ π) = f v) :
    ∑ w, ∑ v, (f v * star (f w)) * wordMoment v w =
      (((k.factorial : ℝ) * ∑ w, Complex.normSq (f w) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [wordMoment, word_gaussian, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hh (π : Equiv.Perm (Fin k)) :
      (∑ v, f v * star (f w) * if ∀ b, w (π b) = v b then (1 : ℂ) else 0) =
        (Complex.normSq (f w) : ℂ) := by
    have he (v : Fin k → α) : (∀ b, w (π b) = v b) ↔ w ∘ π = v := funext_iff.symm
    simp only [he,mul_ite,mul_zero,mul_one]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), hf, Complex.star_def, Complex.mul_conj]
  simp only [hh, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, Complex.ofReal_natCast]

theorem gaussian_word_bound (f : ι → (Fin k → α) → ℂ)
    (hf : ∀ i (v : Fin k → α) (π : Equiv.Perm (Fin k)), f i (v ∘ π) = f i v)
    (c : ℝ) (h : ∀ x : α → ℂ,
      ∑ i, Complex.normSq (wordValue (f i) x) ≤ c * (∑ j, Complex.normSq (x j))^k) :
    (k.factorial : ℝ) * (∑ i, ∑ v, Complex.normSq (f i v)) ≤
      c * ((Fintype.card α).ascFactorial k : ℝ) := by

  let I := (Fin k → α) ⊕ (ι × (Fin k → α) × (Fin k → α))
  let a : I → ℂ := Sum.elim (fun _ => c) (fun t => -(f t.1 t.2.2 * star (f t.1 t.2.1)))
  let v : I → (Fin k → α) := Sum.elim id (fun t => t.2.2)
  let w : I → (Fin k → α) := Sum.elim id (fun t => t.2.1)
  have hb (x : α → ℂ) : 0 ≤ (∑ r : I, a r * wordKernel x (v r) (w r)).re := by
    rw [Fintype.sum_sum_type]
    simp only [a,v,w,Sum.elim_inl,Sum.elim_inr,id_eq, Fintype.sum_prod_type, neg_mul,
      Finset.sum_neg_distrib,wordKernel_diagonal,wordKernel_quadratic, ← Complex.ofReal_sum,
      Complex.add_re,Complex.neg_re,Complex.ofReal_re]
    linarith [h x]
  have hh : 0 ≤ (∑ r : I, a r * wordMoment (v r) (w r)).re :=
    gaussian_average Finset.univ Finset.univ a (fun r => wordCount (v r))
      (fun r => wordCount (w r)) hb
  rw [Fintype.sum_sum_type] at hh
  simp only [a,v,w,Sum.elim_inl,Sum.elim_inr,id_eq, Fintype.sum_prod_type, neg_mul,
    Finset.sum_neg_distrib,wordMoment_diagonal,fun i => wordMoment_quadratic (f i) (hf i),
    ← Complex.ofReal_sum, Complex.add_re,Complex.neg_re,Complex.ofReal_re] at hh
  rw [← Finset.mul_sum] at hh
  linarith

theorem symmetric_average_bound (ha : 0 < Fintype.card α) (f : ι → (Fin k → α) → ℂ)
    (hf : ∀ i (v : Fin k → α) (π : Equiv.Perm (Fin k)), f i (v ∘ π) = f i v)
    (c : ℝ) (h : ∀ x : α → ℂ,
      ∑ i, Complex.normSq (wordValue (f i) x) ≤ c * (∑ j, Complex.normSq (x j))^k) :
    ∑ i, ∑ v, Complex.normSq (f i v) ≤ c * symmetricDimension (Fintype.card α) k := by
  have he : (Fintype.card α).ascFactorial k =
      k.factorial * symmetricDimension (Fintype.card α) k := by
    generalize Fintype.card α = d at *
    cases d with
    | zero => omega
    | succ d =>
      rw [Nat.ascFactorial_eq_factorial_mul_choose, symmetricDimension,
        show d+1+k-1 = d+k by omega]
  have hh := gaussian_word_bound f hf c h
  rw [he, Nat.cast_mul, mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (Nat.cast_pos.mpr (Nat.factorial_pos _))

end Vienna15
