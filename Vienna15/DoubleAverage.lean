module

public import Vienna15.SymmetricAverage
public import Vienna15.ProductMomentLower
public import Vienna15.InnerGap

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
  [DecidableEq α] [DecidableEq β] {k : ℕ}

theorem double_symmetric_bound (ha : 0 < Fintype.card α) (hb : 0 < Fintype.card β)
    (f : ι → (Fin k → α) → (Fin k → β) → ℂ)
    (hf : ∀ i v w (π τ : Equiv.Perm (Fin k)), f i (v ∘ π) (w ∘ τ) = f i v w)
    (c : ℝ) (h : ∀ (x : α → ℂ) (y : β → ℂ),
      ∑ i, Complex.normSq (wordValue (fun v => wordValue (f i v) y) x) ≤
        c * ((∑ j, Complex.normSq (x j)) * ∑ j, Complex.normSq (y j))^k) :
    ∑ i, ∑ v, ∑ w, Complex.normSq (f i v w) ≤
      c * (symmetricDimension (Fintype.card α) k * (symmetricDimension (Fintype.card β) k : ℝ)) := by
  let g := fun t : ι × (Fin k → α) => f t.1 t.2
  have hg (t : ι × (Fin k → α)) (w : Fin k → β) (τ : Equiv.Perm (Fin k)) :
      g t (w ∘ τ) = g t w := hf t.1 t.2 w 1 τ
  have hu (y : β → ℂ) : ∑ t, Complex.normSq (wordValue (g t) y) ≤
      c * symmetricDimension (Fintype.card α) k * (∑ j, Complex.normSq (y j))^k := by
    rw [Fintype.sum_prod_type]
    apply symmetric_average_bound ha (fun i v => wordValue (f i v) y) _
      (c * (∑ j, Complex.normSq (y j))^k) _ |>.trans_eq
    · ring
    · intro i v π
      have he : f i (v ∘ π) = f i v := funext fun w => hf i v w π 1
      rw [he]
    · intro x
      exact (h x y).trans_eq (by rw [mul_pow]; ring)
  have ht := symmetric_average_bound hb g hg _ hu
  rwa [Fintype.sum_prod_type, mul_assoc] at ht

def pairWords : ((Fin k → α) × (Fin k → β)) ≃ (Fin k → α × β) where
  toFun p j := (p.1 j,p.2 j)
  invFun v := (fun j => (v j).1, fun j => (v j).2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {m n : ℕ}

def gridAmplitude (A : MomentGrid m n k)
    (w : Fin k → Option (LocalPair m n)) (v : Fin k → Fin m) (u : Fin k → Fin n) : ℂ :=
  star (GaussianInt.toComplex (productAmplitude (gridMatrix A) (pairWords (v,u)) w))

theorem gridAmplitude_permute (A : MomentGrid m n k) (w : Fin k → Option (LocalPair m n))
    (v : Fin k → Fin m) (u : Fin k → Fin n) (π τ : Equiv.Perm (Fin k)) :
    gridAmplitude A w (v ∘ π) (u ∘ τ) = gridAmplitude A w v u := by
  apply congrArg star
  apply congrArg GaussianInt.toComplex
  unfold productAmplitude
  apply Fintype.sum_equiv (Equiv.mulLeft π)
  intro σ
  apply Fintype.sum_equiv (Equiv.mulLeft τ)
  intro γ
  rfl

theorem gridAmplitude_apply (A : MomentGrid m n k) (a : Fin m → ℂ) (b : Fin n → ℂ)
    (w : Fin k → Option (LocalPair m n)) :
    wordValue (fun v => wordValue (gridAmplitude A w v) b) a =
      (k.factorial : ℂ)^2 * tensorWord (columnScore (gridMatrix A) (productVector a b)) w := by
  rw [← productAmplitude_pair, ← Equiv.sum_comp pairWords, Fintype.sum_prod_type]
  unfold wordValue
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  simp only [gridAmplitude, tensorWord, productVector, pairWords, Equiv.coe_fn_mk,
    Finset.prod_mul_distrib]
  ring

end Vienna15
