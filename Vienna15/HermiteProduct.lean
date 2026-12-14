module

public import Vienna15.HermiteTrace
public import Mathlib.LinearAlgebra.Basis.Prod

@[expose] public section

noncomputable section

namespace Vienna15

variable {A C I I' J : Type*} [CommRing A] [CommRing C]
    [Algebra ℝ A] [Algebra ℝ C] [Module.Finite ℝ A] [Module.Finite ℝ C]
    [Module.Free ℝ A] [Module.Free ℝ C]

/-- Distinct algebra factors are orthogonal for the matrix-weighted Hermite
trace form. The two diagonal blocks are the corresponding weighted forms. -/
theorem weightedHermite_prod (e : Module.Basis I ℝ A) (f : Module.Basis I' ℝ C)
    (B : Matrix J J A) (D : Matrix J J C)
    (i j : (I ⊕ I') × J) :
    weightedHermite (e.prod f) (fun a b => (B a b, D a b)) i j =
      match i.1, j.1 with
      | .inl a, .inl b => weightedHermite e B (a, i.2) (b, j.2)
      | .inr a, .inr b => weightedHermite f D (a, i.2) (b, j.2)
      | _, _ => 0 := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  cases i <;> cases j <;>
    simp [weightedHermite, Algebra.trace_prod_apply, Module.Basis.prod_apply_inl_fst,
      Module.Basis.prod_apply_inl_snd, Module.Basis.prod_apply_inr_fst,
      Module.Basis.prod_apply_inr_snd]

end Vienna15
