module

public import Vienna15.GaussianGrid

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15
variable {m n k : ℕ} {β : Type} [Fintype β]

/-- Entries of the product symmetrization before division by (k!)². -/
def productAmplitude (Z : LocalPair m n → β → GaussianInt)
    (v : Fin k → LocalPair m n) (w : Fin k → β) : GaussianInt :=
  ∑ π : Equiv.Perm (Fin k), ∑ τ : Equiv.Perm (Fin k),
    ∏ l : Fin k, Z ((v (π l)).1,(v (τ l)).2) (w l)

/-- Squared Frobenius norm of (Πₘ,ₖ ⊗ Πₙ,ₖ) Z^⊗k. -/
def productMoment (k : ℕ) (Z : LocalPair m n → β → GaussianInt) : ℚ :=
  (∑ v : Fin k → LocalPair m n, ∑ w : Fin k → β,
    ((productAmplitude Z v w).norm : ℚ)) / (k.factorial : ℚ)^4

theorem productMoment_pos (k : ℕ) (Z : LocalPair m n → β → GaussianInt)
    (h : ∃ i j, Z i j ≠ 0) : 0 < productMoment k Z := by
  obtain ⟨i,j,hij⟩ := h
  have hf := Nat.factorial_pos k
  apply div_pos _ (pow_pos (Nat.cast_pos.mpr hf) _)
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Int.cast_nonneg (GaussianInt.norm_nonneg _))
  refine ⟨fun _ => i,Finset.mem_univ _,?_⟩
  apply Finset.sum_pos' (fun _ _ => Int.cast_nonneg (GaussianInt.norm_nonneg _))
  refine ⟨fun _ => j,Finset.mem_univ _,?_⟩
  rw [Int.cast_pos, GaussianInt.norm_pos]
  simp only [productAmplitude, Prod.mk.eta, Finset.prod_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hf.ne')
    (mul_ne_zero (Nat.cast_ne_zero.mpr hf.ne') (pow_ne_zero _ hij))

abbrev MomentGrid (m n k : ℕ) := GaussianGrid (LocalPair m n) k
abbrev MomentShape (m n k : ℕ) := Shape (m*n) k

theorem localPair_card (m n : ℕ) : Fintype.card (LocalPair m n) = m*n := by
  simp [LocalPair]

private theorem change_card_instance {α : Type} {t : ℕ} {i : Fintype α}
    (j : Fintype α) (h : @Fintype.card α i = t) : @Fintype.card α j = t := by
  rw [Subsingleton.elim j i]
  exact h

theorem momentGrid_card (m n k : ℕ) :
    Fintype.card (MomentGrid m n k) = gridSize (m*n) k :=
  by
    refine (change_card_instance _ (gaussianGrid_card (LocalPair m n) k)).trans ?_
    rw [localPair_card]

theorem gridSize_pos (hd : 0 < m*n) (hk : 1 ≤ k) : 0 < gridSize (m*n) k := by
  let : Nonempty (LocalPair m n) := Fintype.card_pos_iff.mp ((localPair_card m n).symm ▸ hd)
  obtain ⟨Z,_⟩ := grid_contains_identity (LocalPair m n) hk
  rw [← momentGrid_card]
  exact Fintype.card_pos_iff.mpr ⟨Z⟩

def gridSchurTerm (Z : MomentGrid m n k) (μ : MomentShape m n k) : ℚ :=
  μ.hookDimension * μ.schurGram (gridMatrix Z) /
    MvPolynomial.eval (fun _ => (1 : ℚ)) (μ.schur (LocalPair m n))

theorem gridSchurTerm_nonneg (Z : MomentGrid m n k) (μ : MomentShape m n k) :
    0 ≤ gridSchurTerm Z μ :=
  div_nonneg (mul_nonneg μ.hookDimension_pos.le (μ.schurGram_nonneg _))
    (μ.schur_one_pos _ (localPair_card m n)).le

def schurCoefficient (m n k : ℕ) (μ : MomentShape m n k) : ℚ :=
  (∑ Z : MomentGrid m n k, gridSchurTerm Z μ / productMoment k (gridMatrix Z)) /
    gridSize (m*n) k

theorem schurCoefficient_pos (hd : 0 < m*n) (hk : 1 ≤ k) (μ : MomentShape m n k) :
    0 < schurCoefficient m n k μ := by
  let : Nonempty (LocalPair m n) := Fintype.card_pos_iff.mp ((localPair_card m n).symm ▸ hd)
  obtain ⟨Z,hz,_⟩ := grid_contains_identity (LocalPair m n) hk
  apply div_pos _ (Nat.cast_pos.mpr (gridSize_pos hd hk))
  apply Finset.sum_pos' (fun W _ => div_nonneg (gridSchurTerm_nonneg W μ)
    (productMoment_pos _ _ (gridMatrix_ne_zero _)).le)
  refine ⟨Z, Finset.mem_univ _, div_pos ?_ (productMoment_pos _ _ (gridMatrix_ne_zero _))⟩
  exact div_pos (mul_pos μ.hookDimension_pos
    (μ.schurGram_pos_of_columns (gridMatrix Z) some hz (localPair_card m n)))
      (μ.schur_one_pos _ (localPair_card m n))

end Vienna15
