module

public import Vienna15.GaussianAverage
public import Vienna15.TensorWords

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

variable {α : Type} [DecidableEq α] [Fintype α] {k : ℕ}

abbrev WordFiber (v : Fin k → α) (i : α) := {j // v j = i}

def wordCount (v : Fin k → α) (i : α) : ℕ := Fintype.card (WordFiber v i)

theorem wordCount_sum (v : Fin k → α) : ∑ i, wordCount v i = k := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv v)
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  exact h

omit [Fintype α] in
theorem wordCount_cons (a : α) (v : Fin k → α) (i : α) :
    wordCount (Fin.cons a v : Fin (k+1) → α) i =
      (if a = i then 1 else 0) + wordCount v i := by
  have h {l : ℕ} (w : Fin l → α) :
      wordCount w i = ∑ j, if w j = i then 1 else 0 := by
    rw [wordCount, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]
  rw [h,h,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]

def wordWeight (v : Fin k → α) := ∏ i, (wordCount v i).factorial

theorem wordWeight_cons (a : α) (v : Fin k → α) :
    wordWeight (Fin.cons a v : Fin (k+1) → α) = (wordCount v a + 1) * wordWeight v := by
  have h (i : α) : (wordCount (Fin.cons a v : Fin (k+1) → α) i).factorial =
      (if a = i then wordCount v i + 1 else 1) * (wordCount v i).factorial := by
    rw [wordCount_cons]
    by_cases h : a = i <;> simp [h,add_comm 1, Nat.factorial_succ]
  unfold wordWeight
  simp only [h, Finset.prod_mul_distrib, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

theorem wordWeight_sum (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) :
    ∑ v : Fin k → α, wordWeight v = (Fintype.card α).ascFactorial k := by
  induction k with
  | zero =>
    have h (v : Fin 0 → α) : wordWeight v = 1 := by
      simp [wordWeight,wordCount, WordFiber]
    simp [h]
  | succ k ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => α)) wordWeight,
      Fintype.sum_prod_type, Finset.sum_comm, Nat.ascFactorial_succ, ← ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ i, wordWeight (Fin.cons i v : Fin (k+1) → α)) = _
    simp only [wordWeight_cons, ← Finset.sum_mul, Finset.sum_add_distrib, wordCount_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, add_comm]

def wordMatching (v w : Fin k → α) :
    {π : Equiv.Perm (Fin k) // ∀ b, w (π b) = v b} ≃
      ((i : α) → (WordFiber v i ≃ WordFiber w i)) where
  toFun π i := π.val.subtypeEquiv fun b => by rw [π.property b]
  invFun e := ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w)),
      fun b => (e (v b) ⟨b,rfl⟩).property⟩
  left_inv π := by
    apply Subtype.ext
    apply Equiv.ext
    intro b
    rfl
  right_inv e := by
    funext i
    apply Equiv.ext
    rintro ⟨b,rfl⟩
    rfl

theorem word_gaussian (v w : Fin k → α) :
    (∏ i, gaussianPower (wordCount v i) (wordCount w i)) =
      ∑ π : Equiv.Perm (Fin k), if ∀ b, w (π b) = v b then (1 : ℂ) else 0 := by
  have h (i : α) : gaussianPower (wordCount v i) (wordCount w i) =
      (Fintype.card (WordFiber v i ≃ WordFiber w i) : ℂ) := by
    by_cases he : wordCount v i = wordCount w i
    · obtain ⟨e⟩ := Fintype.card_eq.mp he
      rw [gaussianPower, ite_eq_left he, Fintype.card_equiv e]
      rfl
    · have hn : IsEmpty (WordFiber v i ≃ WordFiber w i) :=
        ⟨fun e => he (Fintype.card_congr e)⟩
      rw [gaussianPower, ite_eq_right he, Fintype.card_eq_zero_iff.mpr hn, Nat.cast_zero]
  simp only [h, ← Nat.cast_prod, ← Fintype.card_pi, Finset.sum_boole, ← Fintype.card_subtype]
  rw [Fintype.card_congr (wordMatching v w)]

theorem tensorWord_counts (x : α → ℂ) (v : Fin k → α) :
    (∏ i, x i ^ wordCount v i) = tensorWord x v := by
  rw [tensorWord, ← Fintype.prod_fiberwise v (fun b => x (v b))]
  apply Finset.prod_congr rfl
  intro i _
  calc
    _ = ∏ _b : WordFiber v i, x i := by simp [wordCount]
    _ = _ := Finset.prod_congr rfl fun b _ => congrArg x b.property.symm

end Vienna15
