module

public import Vienna15.YoungOrthogonality

@[expose] public section

noncomputable section
open Matrix Equiv
open scoped Classical
namespace Vienna15

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α]

theorem tensor_trace_hermitian (M : Matrix (I → α) (I → α) ℂ)
    (hm : ∀ A : Matrix α α ℂ, M * wordOperator I A = wordOperator I A * M)
    (hd : ∀ v, M v v = 0) (A : Matrix α α ℂ) (hA : A.IsHermitian) :
    (wordOperator I A * M).trace = 0 := by
  let U := hA.eigenvectorUnitary
  let D := diagonal (fun i => (hA.eigenvalues i : ℂ))
  have he : A = U.val * D * U.valᴴ := hA.spectral_theorem
  rw [trace_mul_comm,he,wordOperator_mul,wordOperator_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
    hm,Matrix.mul_assoc,trace_mul_cycle,wordOperator_adjoint,
    Matrix.mul_assoc (wordOperator I D), show (wordOperator I U.val)ᴴ * wordOperator I U.val = 1 from wordOperator_unitary _ U,Matrix.mul_one]
  dsimp only [D]
  rw [wordOperator_diagonal]
  simp [Matrix.trace,hd]

omit [DecidableEq α] in
open Polynomial in
theorem tensor_trace_complex (M : Matrix (I → α) (I → α) ℂ)
    (hh : ∀ A : Matrix α α ℂ, A.IsHermitian → (wordOperator I A * M).trace = 0)
    (A : Matrix α α ℂ) : (wordOperator I A * M).trace = 0 := by
  let f : ℂ → ℂ := fun z => (1 + z * Complex.I) * (2 : ℂ)⁻¹
  let g : ℂ → ℂ := fun z => (1 - z * Complex.I) * (2 : ℂ)⁻¹
  let H := fun z => f z • A + g z • Aᴴ
  let B : α → α → ℂ[X] := fun a b =>
    (1 + X * C Complex.I) * C (2 : ℂ)⁻¹ * C (A a b) +
    (1 - X * C Complex.I) * C (2 : ℂ)⁻¹ * C (Aᴴ a b)
  let P : ℂ[X] := ∑ v : I → α, ∑ w : I → α, (∏ i : I, B (v i) (w i)) * C (M w v)
  have he (z : ℂ) : Polynomial.eval z P = (wordOperator I (H z) * M).trace := by
    simp only [P,B,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_prod,
      Polynomial.eval_add,Polynomial.eval_sub,Polynomial.eval_one,Polynomial.eval_X,
      Polynomial.eval_C, Matrix.trace,diag_apply,Matrix.mul_apply,wordOperator,of_apply,
      H,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,f,g]
  have hz : P = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨t,rfl⟩
    change Polynomial.eval _ P = Polynomial.eval _ 0
    rw [he,Polynomial.eval_zero]
    apply hh
    show (H t)ᴴ = H t
    simp [H,conjTranspose_smul,f,g,sub_eq_add_neg,add_comm]
  have h1 : H (-Complex.I) = A := by
    have hf : f (-Complex.I) = 1 := by
      simp only [f,neg_mul,Complex.I_mul_I,neg_neg];norm_num
    have hg : g (-Complex.I) = 0 := by simp [g]
    simp [H,hf,hg]
  rw [← h1,← he,hz,Polynomial.eval_zero]

open MvPolynomial in
theorem tensor_trace_separates (M : Matrix (I → α) (I → α) ℂ)
    (hp : ∀ π : Perm I, placePermutation α π * M = M * placePermutation α π)
    (hz : ∀ A : Matrix α α ℂ, (wordOperator I A * M).trace = 0) : M = 0 := by
  let W := (I → α) × (I → α)
  let P : MvPolynomial (α × α) ℂ :=
    ∑ p : W, monomial (jointExponent p.1 p.2) (M p.2 p.1)
  have he : P = 0 := by
    apply MvPolynomial.funext
    intro x
    simp only [P,map_sum,eval_jointExponent,map_zero,W,Fintype.sum_prod_type]
    exact hz (Matrix.of fun a b => x (a,b))
  ext w v
  have h := congrArg (fun p : MvPolynomial (α × α) ℂ => p.coeff (jointExponent v w)) he
  simp only [P, coeff_sum, coeff_monomial, ← Finset.sum_filter] at h
  let S := Finset.univ.filter (fun p : W => jointExponent p.1 p.2 = jointExponent v w)
  have hc (p : W) (hu : p ∈ S) : M p.2 p.1 = M w v := by
    have hj : content (fun i => (p.1 i,p.2 i)) = content (fun i => (v i,w i)) :=
      Finsupp.equivFunOnFinite.symm.injective (Finset.mem_filter.mp hu).2
    obtain ⟨π,hπ⟩ := permute_of_same_content _ _ hj
    have hv : p.1 = v ∘ π := by funext i; exact congrArg Prod.fst (congrFun hπ i)
    have hw : p.2 = w ∘ π := by funext i; exact congrArg Prod.snd (congrFun hπ i)
    rw [hv,hw,matrix_invariant_of_place M π (hp π)]
  have hn : S.Nonempty := ⟨(v,w),Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
  change ∑ p ∈ S, M p.2 p.1 = 0 at h
  rw [Finset.sum_congr rfl hc,Finset.sum_const,nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne')

theorem central_diagonal_separates (M : Matrix (I → α) (I → α) ℂ)
    (hp : ∀ π : Perm I, placePermutation α π * M = M * placePermutation α π)
    (hm : ∀ A : Matrix α α ℂ, M * wordOperator I A = wordOperator I A * M)
    (hd : ∀ v, M v v = 0) : M = 0 :=
  tensor_trace_separates M hp (tensor_trace_complex M (tensor_trace_hermitian M hm hd))

end Vienna15
