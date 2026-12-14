module

public import Vienna15.ParameterDegree

@[expose] public section

noncomputable section
open MvPolynomial
namespace Vienna15

variable {σ τ ι R : Type*} [CommRing R]

def CoefficientDegree (p : MvPolynomial σ (Polynomial (MvPolynomial τ R))) (a : ℕ) : Prop :=
  ∀ u, ParameterDegree (p.coeff u) a

namespace CoefficientDegree

variable {p q : MvPolynomial σ (Polynomial (MvPolynomial τ R))} {a b : ℕ}

theorem zero : CoefficientDegree (0 : MvPolynomial σ (Polynomial (MvPolynomial τ R))) a := by
  intro u
  exact .zero

theorem one : CoefficientDegree (1 : MvPolynomial σ (Polynomial (MvPolynomial τ R))) a := by
  classical
  intro u
  rw [coeff_one]
  split
  · exact .one
  · exact .zero

theorem const {x : Polynomial (MvPolynomial τ R)} (hx : ParameterDegree x a) :
    CoefficientDegree (σ := σ) (C x) a := by
  classical
  intro u
  rw [coeff_C]
  split
  · exact hx
  · exact .zero

theorem pow_X (i : σ) (k : ℕ) :
    CoefficientDegree ((X i : MvPolynomial σ (Polynomial (MvPolynomial τ R)))^k) 0 := by
  classical
  intro u
  rw [coeff_X_pow]
  split
  · exact .one
  · exact .zero

theorem box [Fintype σ] {q : ℕ} (i : σ → Fin q) :
    CoefficientDegree (boxMonomial q i : MvPolynomial σ (Polynomial (MvPolynomial τ R))) 0 := by
  classical
  intro u
  rw [boxMonomial, coeff_monomial]
  split
  · exact .one
  · exact .zero

theorem add (hp : CoefficientDegree p a) (hq : CoefficientDegree q a) :
    CoefficientDegree (p+q) a := by
  intro u
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (hp _).add (hq _)

theorem sub (hp : CoefficientDegree p a) (hq : CoefficientDegree q a) :
    CoefficientDegree (p-q) a := by
  intro u
  rw [MvPolynomial.coeff_sub]
  exact (hp _).sub (hq _)

theorem mul (hp : CoefficientDegree p a) (hq : CoefficientDegree q b) :
    CoefficientDegree (p*q) (a+b) := by
  classical
  intro u
  rw [coeff_mul]
  exact ParameterDegree.sum _ _ fun i _ => (hp i.1).mul (hq i.2)

theorem sum [Fintype ι] {f : ι → MvPolynomial σ (Polynomial (MvPolynomial τ R))}
    (hf : ∀ i, CoefficientDegree (f i) a) :
    CoefficientDegree (∑ i, f i) a := by
  intro u
  rw [coeff_sum]
  exact ParameterDegree.sum _ _ fun i _ => hf i _

end CoefficientDegree

variable (q : ℕ) (tail : σ → MvPolynomial σ (Polynomial (MvPolynomial τ R)))
    (ht : ∀ i, CoefficientDegree (tail i) 1) [Fintype σ] [Nontrivial R]

include ht in
theorem clearedMonomial_degree (a : σ → Fin q) (k : ℕ) (u : σ →₀ ℕ) :
    ParameterDegree (clearedMonomial q tail Polynomial.X a k u) k := by
  classical
  induction k generalizing u with
  | zero =>
    rw [clearedMonomial]
    split
    · exact .one
    · exact .zero
  | succ k ih =>
    rw [clearedMonomial]
    split
    · rename_i h
      rw [Nat.add_comm k 1]
      exact ParameterDegree.sum _ _ fun w _ => (ht h.choose w).mul (ih _)
    · have hp := (ParameterDegree.var (R := R) (σ := τ)).pow (k+1)
      rw [Nat.mul_one] at hp
      split
      · rw [mul_one]; exact hp
      · rw [mul_zero]; exact .zero

include ht in
theorem clearedCoordinate_degree (a : σ → Fin q) (k d : ℕ)
    (p : MvPolynomial σ (Polynomial (MvPolynomial τ R))) (hp : CoefficientDegree p d) :
    ParameterDegree (clearedCoordinate q tail Polynomial.X k a p) (k+d) := by
  rw [Nat.add_comm]
  exact ParameterDegree.sum _ _ fun u _ => (hp u).mul (clearedMonomial_degree q tail ht a k u)

include ht in
theorem clearedHermite_degree (k : ℕ) (B : Matrix ι ι (MvPolynomial σ (Polynomial (MvPolynomial τ R))))
    (hB : ∀ i j, CoefficientDegree (B i j) 1) (i j : (σ → Fin q) × ι) :
    ParameterDegree (clearedHermite q tail Polynomial.X k B i j) (k+1) := by
  classical
  unfold clearedHermite
  rw [Matrix.of_apply]
  apply ParameterDegree.sum
  intro a _
  apply clearedCoordinate_degree _ _ ht
  exact .mul (.mul (.mul (.box _) (.box _)) (hB _ _)) (.box _)

end Vienna15
