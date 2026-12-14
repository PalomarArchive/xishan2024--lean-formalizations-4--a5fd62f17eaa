module

public import Vienna15.GridRatio

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

variable {α β : Type} [Fintype α] {m n k : ℕ}

def tensorWord (x : α → ℂ) (v : Fin k → α) : ℂ := ∏ l, x (v l)

theorem tensorWord_mass (x : α → ℂ) (k : ℕ) :
    ∑ v : Fin k → α, Complex.normSq (tensorWord x v) = (∑ i, Complex.normSq (x i))^k := by
  have h := Fintype.prod_sum (fun (_ : Fin k) (i : α) => Complex.normSq (x i))
  simpa only [tensorWord, map_prod, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    using h.symm

def localReorder (π τ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin k → LocalPair m n) where
  toFun v l := ((v (π l)).1,(v (τ l)).2)
  invFun v l := ((v (π.symm l)).1,(v (τ.symm l)).2)
  left_inv v := by funext l; simp
  right_inv v := by funext l; simp

theorem productWord_invariant (π τ : Equiv.Perm (Fin k)) (v : Fin k → LocalPair m n)
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    tensorWord (productVector a b) (localReorder π τ v) = tensorWord (productVector a b) v := by
  unfold tensorWord productVector
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (Equiv.prod_comp π (fun l => a (v l).1))
    (Equiv.prod_comp τ (fun l => b (v l).2))

def columnScore (Z : α → β → GaussianInt) (x : α → ℂ) (j : β) : ℂ :=
  ∑ i, star (GaussianInt.toComplex (Z i j)) * x i

theorem columnScore_tensor (Z : α → β → GaussianInt) (x : α → ℂ) (w : Fin k → β) :
    (∑ v : Fin k → α, star (GaussianInt.toComplex (∏ l, Z (v l) (w l))) *
      tensorWord x v) = tensorWord (columnScore Z x) w := by
  unfold tensorWord columnScore
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.prod_mul_distrib, map_prod, star_prod]

theorem productAmplitude_pair (Z : LocalPair m n → β → GaussianInt)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (w : Fin k → β) :
    (∑ v : Fin k → LocalPair m n,
      star (GaussianInt.toComplex (productAmplitude Z v w)) * tensorWord (productVector a b) v) =
      (k.factorial : ℂ)^2 * tensorWord (columnScore Z (productVector a b)) w := by
  have he (π τ : Equiv.Perm (Fin k)) :
      (∑ v : Fin k → LocalPair m n, star (GaussianInt.toComplex
        (∏ l, Z ((v (π l)).1,(v (τ l)).2) (w l))) * tensorWord (productVector a b) v) =
        tensorWord (columnScore Z (productVector a b)) w := by
    rw [← columnScore_tensor]
    apply Fintype.sum_equiv (localReorder π τ)
    intro v
    rw [productWord_invariant]
    rfl
  simp only [productAmplitude, map_sum, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := Fin k → LocalPair m n))
    (t := Finset.univ (α := Equiv.Perm (Fin k))), he]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    sq, mul_assoc]

theorem complex_sum_bound (x y : α → ℂ) :
    Complex.normSq (∑ i, star (x i) * y i) ≤
      (∑ i, Complex.normSq (x i)) * (∑ i, Complex.normSq (y i)) := by
  simp only [Complex.normSq_eq_norm_sq]
  have h := norm_sum_le Finset.univ (fun i => star (x i) * y i)
  simp only [norm_mul, norm_star] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ (fun i => ‖x i‖) (fun i => ‖y i‖))

end Vienna15
