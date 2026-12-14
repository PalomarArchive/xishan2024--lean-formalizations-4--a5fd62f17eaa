module

public import Vienna15.UnitaryHaar

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical
namespace Vienna15

variable {m n k : ℕ}

def sandwichEntry (A B : PairOperator m n) (p : MatrixPosition m n) :
    C(GlobalUnitary m n, ℂ) :=
  ∑ q : MatrixPosition m n, (A p.1 q.1 * B q.2 p.2) • unitaryEntry q

theorem sandwichEntry_apply (A B : PairOperator m n) (p : MatrixPosition m n)
    (U : GlobalUnitary m n) :
    sandwichEntry A B p U = (A * U.val * B) p.1 p.2 := by
  rw [sandwichEntry, ContinuousMap.sum_apply, Fintype.sum_prod_type, Matrix.mul_apply,
    Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change A p.1 i * B j p.2 * U.val i j = _
  ring

def sandwichTensor (A B : PairOperator m n) (w : Fin k → MatrixPosition m n) :
    C(GlobalUnitary m n, ℂ) :=
  ∏ l, sandwichEntry A B (w l)

theorem sandwichTensor_translate (A B : PairOperator m n) (w : Fin k → MatrixPosition m n)
    (V U : GlobalUnitary m n) :
    sandwichTensor (A * V.val) B w U = sandwichTensor A B w (V * U) := by
  simp only [sandwichTensor, ContinuousMap.prod_apply, sandwichEntry_apply,
    show (V * U).val = V.val * U.val from rfl, Matrix.mul_assoc]

theorem sandwichTensor_bound (A B : PairOperator m n) (w : Fin k → MatrixPosition m n)
    (U : GlobalUnitary m n) :
    Complex.normSq (sandwichTensor A B w U) ≤ momentB m n k *
      (∫ V, Complex.normSq (sandwichTensor A B w V) ∂unitaryHaar m n) := by
  obtain ⟨V,h⟩ := unitary_evaluation_bound (m := m) (n := n) k
  let W := U * V⁻¹
  have ht := h (sandwichTensor (A * W.val) B w)
    (linear_product_mem_monomial_span unitaryEntry
      (fun l q => (A * W.val) (w l).1 q.1 * B q.2 (w l).2))
  simp_rw [sandwichTensor_translate] at ht
  rwa [show W * V = U by simp [W], integral_unitary_translate
    (fun Y => Complex.normSq (sandwichTensor A B w Y)) W] at ht

theorem sandwichTensor_mass (A B : PairOperator m n) (U : GlobalUnitary m n) (k : ℕ) :
    (∑ w : Fin k → MatrixPosition m n, Complex.normSq (sandwichTensor A B w U)) =
      matrixMass (A * U.val * B) ^ k := by
  simpa only [tensorWord, sandwichTensor, ContinuousMap.prod_apply, sandwichEntry_apply,
    Fintype.sum_prod_type, matrixMass] using
    tensorWord_mass (fun p : MatrixPosition m n => (A * U.val * B) p.1 p.2) k

theorem haar_matrixMass_bound (A B : PairOperator m n) (U : GlobalUnitary m n) (k : ℕ) :
    matrixMass (A * U.val * B) ^ k ≤ momentB m n k *
      (∫ V : GlobalUnitary m n, matrixMass (A * V.val * B) ^ k ∂unitaryHaar m n) := by
  simp_rw [← sandwichTensor_mass]
  rw [integral_finsetSum, Finset.mul_sum]
  · exact Finset.sum_le_sum fun w _ => sandwichTensor_bound A B w U
  · exact fun w _ => (Complex.continuous_normSq.comp (sandwichTensor A B w).continuous
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end Vienna15
