module

public import Vienna27B.StripPolynomial
public import Vienna27B.SpectrumContinuity

@[expose] public section

noncomputable section

open Matrix Polynomial Finset Set Complex
open scoped Matrix.Norms.Operator

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}

theorem det_aeval_eq_prod (he : A.charpoly.roots = Multiset.map e univ.val) (p : ℂ[X]) :
    (aeval A p).det = ∏ i, p.eval (e i) := by
  let P := fun q : ℂ[X] => (aeval A q).det = ∏ i, q.eval (e i)
  have hm (q r : ℂ[X]) (hq : P q) (hr : P r) : P (q*r) := by
    simp only [P, aeval_mul, Matrix.det_mul, eval_mul, prod_mul_distrib] at *
    exact congrArg₂ (· * ·) hq hr
  have hc (c : ℂ) : P (C c) := by
    simp [P, aeval_C, Matrix.algebraMap_eq_diagonal, Matrix.det_diagonal]
  have hl (c : ℂ) : P (X-C c) := by
    simp only [P, aeval_sub, aeval_X, aeval_C, eval_sub, eval_X, eval_C]
    change (A - scalar ι c).det = _
    rw [← neg_sub, det_neg, det_roots_prod he]
    have hn : (∏ i, -(c - e i)) = (-1) ^ Fintype.card ι * ∏ i, (c - e i) := by
      simp only [fun i => neg_eq_neg_one_mul (c-e i), prod_mul_distrib, prod_const,
        Finset.card_univ, Fintype.card_fin]
    rw [← hn]
    simp
  have hprod (s : Multiset ℂ) : P ((s.map fun z => X-C z).prod) := by
    induction s using Multiset.induction_on with
    | empty => simp [P]
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons]
      exact hm _ _ (hl a) ih
  change P p
  rw [(IsAlgClosed.splits p).eq_prod_roots]
  exact hm _ _ (hc _) (hprod _)

theorem trace_aeval_eq_sum (he : A.charpoly.roots = Multiset.map e univ.val) (p : ℂ[X]) :
    (aeval A p).trace = ∑ i, p.eval (e i) := by
  have hp : (aeval A p).charpoly = ∏ i, (X-C (p.eval (e i))) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Polynomial.eval_prod]
    have hd := det_aeval_eq_prod he (C z - p)
    simp only [aeval_sub, aeval_C, eval_sub, eval_C] at hd
    simp only [eval_sub, eval_X, eval_C]
    exact hd
  rw [Matrix.trace_eq_sum_roots_charpoly, hp, Polynomial.roots_prod]
  · simp only [Polynomial.roots_X_sub_C]
    simp [List.sum_ofFn]
  · exact prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _

theorem spectralU_approximation (he : A.charpoly.roots = Multiset.map e univ.val)
    {p : ℂ[X]} {δ : ℝ} (h : ∀ i, |stripU (e i).re (e i).im - (p.eval (e i)).re| ≤ δ) :
    |spectralU A - (aeval A p).trace.re| ≤ Fintype.card ι * δ := by
  rw [spectralU_roots he, trace_aeval_eq_sum he, Complex.re_sum, ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact (sum_le_sum (s := univ) fun i _ => h i).trans_eq (by simp)

theorem spectralU_approximation_on {p : ℂ[X]} {ρ M δ : ℝ}
    (h : ∀ z ∈ stripCompact ρ M, |stripU z.re z.im - (p.eval z).re| ≤ δ)
    (hn : ‖A‖ ≤ M) (hr : ∀ z ∈ A.charpoly.roots, |z.re| ≤ ρ) :
    |spectralU A - (aeval A p).trace.re| ≤ Fintype.card ι * δ := by
  obtain ⟨e,he⟩ := charRoots A
  refine spectralU_approximation he fun i => h _ (stripCompact_mem.mpr ⟨(root_norm_le he i).trans hn,
    hr _ ?_⟩)
  rw [he]
  exact Multiset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩

end Vienna27B
