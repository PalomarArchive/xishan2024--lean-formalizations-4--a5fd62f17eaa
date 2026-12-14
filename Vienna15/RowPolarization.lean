module

public import Vienna15.YoungCanonical
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

variable {I α : Type} [Fintype I] [Fintype α] [DecidableEq α]

omit [Fintype α] in
theorem permute_of_same_content (v w : I → α) (h : content v = content w) :
    ∃ π : Equiv.Perm I, v = w ∘ π := by
  have he (i : α) : Nonempty ({l // v l = i} ≃ {l // w l = i}) :=
    Fintype.card_eq.mp (congrFun h i)
  let e := fun i => (he i).some
  refine ⟨(Equiv.sigmaFiberEquiv v).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv w)),?_⟩
  funext i
  exact (e (v i) ⟨i,rfl⟩).property.symm

variable {β : Type} [Fintype β] [DecidableEq β]

def jointExponent (v : I → α) (u : I → β) : α × β →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (content (fun i => (v i,u i)))

theorem eval_jointExponent (v : I → α) (u : I → β) (x : α × β → ℂ) (z : ℂ) :
    eval x (monomial (jointExponent v u) z) =
      wordOperator I (Matrix.of (fun i j => x (i,j))) v u * z := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), mul_comm]
  exact congrArg (· * z) (word_product_content x (fun i => (v i,u i)))

variable [DecidableEq I]

/-- Polarization in the row vectors. The coefficient at a fixed joint
content sums equal terms from exactly one orbit of the row stabilizer. -/
theorem row_polarization (v : I → α) (F : (I → β) → ℂ)
    (hr : ∀ (π : Equiv.Perm I), v = v ∘ π → ∀ u, F (u ∘ π) = F u)
    (hz : ∀ A : Matrix α β ℂ, ∑ u, wordOperator I A v u * F u = 0) :
    ∀ w, F w = 0 := by
  let P : MvPolynomial (α × β) ℂ := ∑ u : I → β, monomial (jointExponent v u) (F u)
  have he : P = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [P, map_sum, map_zero, eval_jointExponent, hz]
  intro w
  have h := congrArg (fun p : MvPolynomial (α × β) ℂ => p.coeff (jointExponent v w)) he
  simp only [P, coeff_sum, coeff_monomial, ← Finset.sum_filter] at h
  let S := Finset.univ.filter (fun u => jointExponent v u = jointExponent v w)
  have hc (u : I → β) (hu : u ∈ S) : F u = F w := by
    have hj : content (fun i => (v i,u i)) = content (fun i => (v i,w i)) :=
      Finsupp.equivFunOnFinite.symm.injective (Finset.mem_filter.mp hu).2
    obtain ⟨π,hπ⟩ := permute_of_same_content _ _ hj
    have hv : v = v ∘ π := by funext i; exact congrArg Prod.fst (congrFun hπ i)
    have hu' : u = w ∘ π := by funext i; exact congrArg Prod.snd (congrFun hπ i)
    rw [hu',hr π hv]
  have hn : S.Nonempty := ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  change ∑ u ∈ S, F u = 0 at h
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr
    (Finset.card_pos.mpr hn).ne')

end Vienna15
