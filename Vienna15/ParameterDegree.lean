module

public import Vienna15.ObjectiveDegree

@[expose] public section

noncomputable section
open Polynomial
namespace Vienna15

variable {σ R ι : Type*} [CommRing R]

/-- The ε degree is bounded by d, and each ε coefficient has z degree at most 2d. -/
def ParameterDegree (p : Polynomial (MvPolynomial σ R)) (d : ℕ) : Prop :=
  p.natDegree ≤ d ∧ ∀ j, (p.coeff j).totalDegree ≤ 2*d

namespace ParameterDegree

variable {p q : Polynomial (MvPolynomial σ R)} {a b : ℕ}

theorem mono (hp : ParameterDegree p a) (h : a ≤ b) : ParameterDegree p b :=
  ⟨hp.1.trans h, fun i => (hp.2 i).trans (Nat.mul_le_mul_left _ h)⟩

theorem zero : ParameterDegree (0 : Polynomial (MvPolynomial σ R)) a := by
  simp [ParameterDegree]

theorem one : ParameterDegree (1 : Polynomial (MvPolynomial σ R)) a := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_one]
  split <;> simp

theorem var [Nontrivial R] : ParameterDegree (X : Polynomial (MvPolynomial σ R)) 1 := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_X]
  split <;> simp

theorem const {p : MvPolynomial σ R} (hp : p.totalDegree ≤ 2*a) :
    ParameterDegree (C p) a := by
  refine ⟨by simp, fun j => ?_⟩
  rw [coeff_C]
  split <;> simp [hp]

theorem add (hp : ParameterDegree p a) (hq : ParameterDegree q a) :
    ParameterDegree (p+q) a := by
  refine ⟨(natDegree_add_le _ _).trans (max_le hp.1 hq.1), fun i => ?_⟩
  rw [coeff_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hp.2 i) (hq.2 i))

theorem neg (hp : ParameterDegree p a) : ParameterDegree (-p) a := by
  simpa only [ParameterDegree, natDegree_neg, coeff_neg, MvPolynomial.totalDegree_neg] using hp

theorem sub (hp : ParameterDegree p a) (hq : ParameterDegree q a) : ParameterDegree (p-q) a := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem mul (hp : ParameterDegree p a) (hq : ParameterDegree q b) :
    ParameterDegree (p*q) (a+b) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun i => ?_⟩
  rw [coeff_mul, Nat.mul_add]
  exact mvDegree_sum _ _ fun _ _ =>
    (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add (hp.2 _) (hq.2 _))

theorem pow (hp : ParameterDegree p a) (k : ℕ) : ParameterDegree (p^k) (k*a) := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul hp

theorem sum (I : Finset ι) (f : ι → Polynomial (MvPolynomial σ R))
    (h : ∀ i ∈ I, ParameterDegree (f i) a) : ParameterDegree (∑ i ∈ I, f i) a := by
  refine ⟨natDegree_sum_le_of_forall_le _ _ (fun i hi => (h i hi).1), fun j => ?_⟩
  rw [finsetSum_coeff]
  exact mvDegree_sum _ _ fun i hi => (h i hi).2 _

theorem coeff_product {f g : Polynomial (Polynomial (MvPolynomial σ R))}
    (hf : ∀ i, ParameterDegree (f.coeff i) a) (hg : ∀ i, ParameterDegree (g.coeff i) b)
    (i : ℕ) : ParameterDegree ((f*g).coeff i) (a+b) := by
  rw [coeff_mul]
  exact sum _ _ fun j _ => (hf j.1).mul (hg j.2)

theorem coeff_finsetProd (I : Finset ι) (f : ι → Polynomial (Polynomial (MvPolynomial σ R)))
    (h : ∀ i j, ParameterDegree ((f i).coeff j) a) (j : ℕ) :
    ParameterDegree ((∏ i ∈ I, f i).coeff j) (I.card * a) := by
  classical
  induction I using Finset.induction_on generalizing j with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split
    · exact one
    · exact zero
  | @insert i I hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul, add_comm]
    exact coeff_product (h i) ih j

theorem charpoly [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial (MvPolynomial σ R)))
    (h : ∀ i j, ParameterDegree (M i j) a) (k : ℕ) :
    ParameterDegree (M.charpoly.coeff k) (Fintype.card ι * a) := by
  classical
  have he (i j : ι) (l : ℕ) : ParameterDegree ((M.charmatrix i j).coeff l) a := by
    rw [Matrix.charmatrix_apply, Matrix.diagonal_apply, coeff_sub]
    apply sub
    · split
      · rw [coeff_X]
        split
        · exact one
        · exact zero
      · rw [coeff_zero]; exact zero
    · rw [coeff_C]
      split
      · exact h _ _
      · exact zero
  rw [Matrix.charpoly, Matrix.det_apply', finsetSum_coeff]
  apply sum
  intro π _
  have hp := coeff_finsetProd Finset.univ (fun i => M.charmatrix (π i) i)
    (fun i => he (π i) i) k
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hx|hx
  · simpa only [hx, Units.val_one, Int.cast_one, one_mul] using hp
  · simpa [hx] using hp.neg

end ParameterDegree
end Vienna15
