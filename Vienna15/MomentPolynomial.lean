module

public import Vienna15.ProductMoment

@[expose] public section

noncomputable section
open MvPolynomial
open scoped Classical
namespace Vienna15

variable {m n k : ℕ}

def schurMoment (Z : MomentGrid m n k) : MvPolynomial (LocalPair m n) ℚ :=
  ∑ μ : MomentShape m n k, C (gridSchurTerm Z μ) * μ.schur (LocalPair m n)

/-- The Schur expansion obtained by averaging the normalized moments over the grid. -/
def momentPolynomial (m n k : ℕ) : MvPolynomial (LocalPair m n) ℚ :=
  ∑ μ : MomentShape m n k, C (schurCoefficient m n k μ) * μ.schur (LocalPair m n)

theorem momentPolynomial_average (m n k : ℕ) :
    momentPolynomial m n k =
      C ((gridSize (m*n) k : ℚ)⁻¹) * ∑ Z : MomentGrid m n k,
        C ((productMoment k (gridMatrix Z))⁻¹) * schurMoment Z := by
  unfold momentPolynomial schurCoefficient schurMoment
  simp only [div_eq_mul_inv, map_mul, map_sum, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem momentPolynomial_homogeneous (m n k : ℕ) :
    (momentPolynomial m n k).IsHomogeneous k :=
  IsHomogeneous.sum _ _ _ fun μ _ => (μ.schur_homogeneous (LocalPair m n)).C_mul _

theorem momentPolynomial_symmetric (π : Equiv.Perm (LocalPair m n)) :
    rename π (momentPolynomial m n k) = momentPolynomial m n k := by
  simp only [momentPolynomial, map_sum, map_mul, rename_C, Shape.schur_symmetric]

theorem shape_nonempty {d : ℕ} (hd : 0 < d) (k : ℕ) : Nonempty (Shape d k) := by
  let z : Fin d := ⟨0,hd⟩
  let a : Fin d → Fin (k+1) := fun i => if i = z then Fin.last k else 0
  refine ⟨a,?_,?_⟩
  · intro i j hij
    by_cases hj : j = z
    · subst j
      have hi : i = z := Fin.ext (Nat.eq_zero_of_le_zero hij)
      rw [hi]
    · simp [a,hj]
  · simp [a,apply_ite Fin.val]

theorem momentPolynomial_one_pos (hd : 0 < m*n) (hk : 1 ≤ k) :
    0 < eval (fun _ => (1 : ℚ)) (momentPolynomial m n k) := by
  rw [momentPolynomial, map_sum]
  obtain ⟨μ⟩ := shape_nonempty hd k
  have h (ν : MomentShape m n k) :
      0 < eval (fun _ => (1 : ℚ)) (C (schurCoefficient m n k ν) * ν.schur (LocalPair m n)) := by
    rw [map_mul, eval_C]
    exact mul_pos (schurCoefficient_pos hd hk ν) (ν.schur_one_pos _ (localPair_card m n))
  exact Finset.sum_pos' (fun ν _ => (h ν).le) ⟨μ,Finset.mem_univ _,h μ⟩

theorem momentPolynomial_degree (hd : 0 < m*n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).totalDegree = k := by
  apply (momentPolynomial_homogeneous m n k).totalDegree
  intro he
  have h := momentPolynomial_one_pos hd hk
  rw [he, map_zero] at h
  exact lt_irrefl _ h

theorem momentPolynomial_structure (m n k : ℕ) (hm : 2 ≤ m) (hn : 2 ≤ n) (hk : 1 ≤ k) :
    (momentPolynomial m n k).IsHomogeneous k ∧ (momentPolynomial m n k).totalDegree = k ∧
      (∀ π : Equiv.Perm (LocalPair m n),
        rename π (momentPolynomial m n k) = momentPolynomial m n k) ∧
      (∀ μ : MomentShape m n k, 0 < schurCoefficient m n k μ) ∧
      momentPolynomial m n k =
        ∑ μ : MomentShape m n k, C (schurCoefficient m n k μ) * μ.schur (LocalPair m n) := by
  have hd := Nat.mul_pos (show 0 < m by omega) (show 0 < n by omega)
  exact ⟨momentPolynomial_homogeneous m n k, momentPolynomial_degree hd hk,
    momentPolynomial_symmetric, schurCoefficient_pos hd hk, rfl⟩

end Vienna15
