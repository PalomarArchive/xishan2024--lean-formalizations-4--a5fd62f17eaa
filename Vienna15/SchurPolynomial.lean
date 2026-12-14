module

public import Vienna15.YoungSymmetrizer
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt

@[expose] public section

noncomputable section
open MvPolynomial
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) (α : Type) [Fintype α]

/-- Young symmetrizer formula for the Schur polynomial. Each coefficient is
a diagonal entry of the normalized positive square of the symmetrizer. -/
def schur : MvPolynomial α ℚ :=
  ∑ v : μ.Box → α, C (μ.youngWeight v) * ∏ b, X (v b)

theorem schur_homogeneous : (μ.schur α).IsHomogeneous k := by
  apply IsHomogeneous.sum
  intro v _
  apply IsHomogeneous.C_mul
  have hh := IsHomogeneous.prod Finset.univ (fun b => X (R := ℚ) (v b))
    (fun _ => 1) (fun _ _ => isHomogeneous_X _ _)
  simpa [μ.card_box] using hh

theorem schur_symmetric (π : Equiv.Perm α) :
    rename π (μ.schur α) = μ.schur α := by
  rw [schur, map_sum]
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl μ.Box) π)
  intro v
  change _ = C (μ.youngWeight (π ∘ v)) * ∏ b, X ((π ∘ v) b)
  rw [μ.youngWeight_equiv]
  simp only [map_mul, rename_C, map_prod, rename_X, Function.comp_apply]

theorem schur_one :
    eval (fun _ : α => (1 : ℚ)) (μ.schur α) = ∑ v : μ.Box → α, μ.youngWeight v := by
  simp [schur]

theorem schur_one_pos (hd : Fintype.card α = d) :
    0 < eval (fun _ : α => (1 : ℚ)) (μ.schur α) := by
  rw [schur_one]
  let f := (Fintype.equivFinOfCardEq hd).symm
  exact Finset.sum_pos' (fun v _ => μ.youngWeight_nonneg v)
    ⟨_,Finset.mem_univ _,μ.youngWeight_row_pos f f.injective⟩

theorem schur_degree (hd : Fintype.card α = d) : (μ.schur α).totalDegree = k := by
  apply (μ.schur_homogeneous α).totalDegree
  intro h
  have ht := μ.schur_one_pos α hd
  rw [h, map_zero] at ht
  exact lt_irrefl _ ht

variable {α} {β : Type} [Fintype β]

def youngAmplitude (Z : α → β → GaussianInt) (v : μ.Box → α) (u : μ.Box → β) :
    GaussianInt :=
  ∑ w : μ.Box → α, (μ.youngEntry v w : GaussianInt) * ∏ b, Z (w b) (u b)

/-- Squared norm of the Young symmetrizer acting on the tensor power of Z,
divided by the row, column and hook factors. -/
def schurGram (Z : α → β → GaussianInt) : ℚ :=
  (∑ v : μ.Box → α, ∑ u : μ.Box → β, ((μ.youngAmplitude Z v u).norm : ℚ)) /
    μ.normalization

theorem schurGram_nonneg (Z : α → β → GaussianInt) : 0 ≤ μ.schurGram Z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Int.cast_nonneg (GaussianInt.norm_nonneg _)) μ.normalization_pos.le

theorem schurGram_pos_of_columns (Z : α → β → GaussianInt)
    (e : α → β) (he : ∀ i j, Z i (e j) = if i = j then 1 else 0)
    (hd : Fintype.card α = d) : 0 < μ.schurGram Z := by
  let f := (Fintype.equivFinOfCardEq hd).symm
  let v : μ.Box → α := fun b => f b.1
  have ha : μ.youngAmplitude Z v (e ∘ v) = (μ.youngEntry v v : GaussianInt) := by
    unfold youngAmplitude
    have hh (w : μ.Box → α) : (∏ b, Z (w b) ((e ∘ v) b)) =
        if w = v then 1 else 0 := by
      simp only [Function.comp_apply, he, Finset.prod_boole, Finset.mem_univ, forall_const,
        funext_iff]
    simp only [hh, mul_ite, mul_one, mul_zero]
    simp
  apply div_pos _ μ.normalization_pos
  apply Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Int.cast_nonneg (GaussianInt.norm_nonneg _))
  refine ⟨v,Finset.mem_univ _,?_⟩
  apply Finset.sum_pos' (fun _ _ => Int.cast_nonneg (GaussianInt.norm_nonneg _))
  refine ⟨e ∘ v,Finset.mem_univ _,?_⟩
  rw [ha, Int.cast_pos, GaussianInt.norm_pos]
  have h := μ.youngEntry_row f f.injective
  change μ.youngEntry v v = _ at h
  rw [h, Int.cast_natCast]
  exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

end Vienna15.Shape
