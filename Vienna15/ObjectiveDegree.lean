module

public import Vienna15.RationalObjective

@[expose] public section

noncomputable section
open MvPolynomial
namespace Vienna15

section Bounds
variable {σ τ R ι : Type*} [CommRing R]

theorem mvDegree_sum (I : Finset ι) (f : ι → MvPolynomial σ R) {d : ℕ}
    (h : ∀ i ∈ I, (f i).totalDegree ≤ d) : (∑ i ∈ I, f i).totalDegree ≤ d :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le h)

def Bidegree (p : MvPolynomial σ (MvPolynomial τ R)) (a b : ℕ) : Prop :=
  p.totalDegree ≤ a ∧ ∀ u, (p.coeff u).totalDegree ≤ b

namespace Bidegree

variable {p r : MvPolynomial σ (MvPolynomial τ R)} {a b c d : ℕ}

theorem mono (hp : Bidegree p a b) (h : a ≤ c) (k : b ≤ d) : Bidegree p c d :=
  ⟨hp.1.trans h, fun u => (hp.2 u).trans k⟩

theorem add (hp : Bidegree p a b) (hr : Bidegree r a b) : Bidegree (p+r) a b := by
  refine ⟨(totalDegree_add _ _).trans (max_le hp.1 hr.1), fun u => ?_⟩
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  exact (totalDegree_add _ _).trans (max_le (hp.2 _) (hr.2 _))

theorem sub (hp : Bidegree p a b) (hr : Bidegree r a b) : Bidegree (p-r) a b := by
  refine ⟨(totalDegree_sub _ _).trans (max_le hp.1 hr.1), fun u => ?_⟩
  rw [MvPolynomial.coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hp.2 _) (hr.2 _))

theorem mul (hp : Bidegree p a b) (hr : Bidegree r c d) :
    Bidegree (p*r) (a+c) (b+d) := by
  classical
  refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hp.1 hr.1), fun u => ?_⟩
  rw [MvPolynomial.coeff_mul]
  exact mvDegree_sum _ _ (fun _ _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2 _) (hr.2 _)))

theorem sq (hp : Bidegree p a b) : Bidegree (p^2) (a+a) (b+b) := by
  rw [pow_two]
  exact hp.mul hp

theorem sum [Fintype ι] {f : ι → MvPolynomial σ (MvPolynomial τ R)}
    (h : ∀ i, Bidegree (f i) a b) : Bidegree (∑ i, f i) a b := by
  refine ⟨mvDegree_sum _ _ (fun i _ => (h i).1), fun u => ?_⟩
  rw [MvPolynomial.coeff_sum]
  exact mvDegree_sum _ _ fun i _ => (h i).2 u

theorem const {p : MvPolynomial τ R} (h : p.totalDegree ≤ b) :
    Bidegree (σ := σ) (C p) 0 b := by
  classical
  refine ⟨by simp, fun u => ?_⟩
  rw [coeff_C]
  split <;> simp [h]

theorem one : Bidegree (1 : MvPolynomial σ (MvPolynomial τ R)) a b := by
  classical
  refine ⟨by simp, fun u => ?_⟩
  rw [coeff_one]
  split <;> simp

theorem coord [Nontrivial R] (i : σ) :
    Bidegree (X i : MvPolynomial σ (MvPolynomial τ R)) 1 0 := by
  classical
  refine ⟨by simp, fun u => ?_⟩
  rw [coeff_X]
  split <;> simp

end Bidegree
end Bounds

theorem rationalBall_degree (m n : ℕ) : (rationalBall m n).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  exact max_le (by simp) (mvDegree_sum _ _ fun i _ =>
    (totalDegree_pow _ _).trans (by simp))

theorem rationalScore_degree (m n : ℕ) : (rationalScore m n).totalDegree ≤ 2 := by
  apply mvDegree_sum
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  apply mvDegree_sum
  intro i _
  apply (totalDegree_add _ _).trans
  apply max_le <;> exact (totalDegree_pow _ _).trans (by simp)

theorem rationalObjective_degree (m n : ℕ) : Bidegree (rationalObjective m n) 4 2 := by
  have hL : Bidegree (leftNorm m n) 2 0 :=
    .sum fun _ => .add (.sq (.coord _)) (.sq (.coord _))
  have hR : Bidegree (rightNorm m n) 2 0 :=
    .sum fun _ => .add (.sq (.coord _)) (.sq (.coord _))
  have hre (i : LocalPair m n) : Bidegree (productRe i) 2 0 :=
    .sub (.mul (.coord _) (.coord _)) (.mul (.coord _) (.coord _))
  have him (i : LocalPair m n) : Bidegree (productIm i) 2 0 :=
    .add (.mul (.coord _) (.coord _)) (.mul (.coord _) (.coord _))
  have hz (i : WitnessCoordinate m n) : Bidegree (C (X i) : ProductRing m n) 0 1 :=
    .const (by simp)
  have hc (j : LocalPair m n) : Bidegree (contractionRe j) 2 1 :=
    .sum fun i => .add (.mul (hz _) (hre _)) (.mul (hz _) (him _))
  have hd (j : LocalPair m n) : Bidegree (contractionIm j) 2 1 :=
    .sum fun i => .sub (.mul (hz _) (him _)) (.mul (hz _) (hre _))
  exact .sub (.add (.add (((hL.sub .one).sq).mono le_rfl (by decide))
    (((hR.sub .one).sq).mono le_rfl (by decide)))
    (.mul (.mul (.const (rationalScore_degree _ _)) hL) hR))
    (.sum fun j => .add (hc j).sq (hd j).sq)

end Vienna15
