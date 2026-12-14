module

public import Vienna27B.PencilFubini

@[expose] public section

noncomputable section

open Matrix Complex MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Real Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {a b M : ℝ}

theorem realDiag_range_of_abs (hx : ∀ i, |x i| ≤ M) : StripRange (realDiag x) M := by
  intro v
  have he : (star v ⬝ᵥ realDiag x *ᵥ v).re = ∑ i, x i * ‖v i‖^2 := by
    rw [dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    have hi : (realDiag x *ᵥ v) i = (x i : ℂ)*v i := by
      simp [Matrix.mulVec, dotProduct, realDiag, Matrix.diagonal, ite_mul]
    rw [hi, Pi.star_apply, mul_left_comm, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← ofReal_mul, ofReal_re]
  rw [he, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖v i‖)]
  exact mul_le_mul_of_nonneg_right (hx i) (sq_nonneg _)

omit [DecidableEq ι] in
theorem entrySum_range (H : Matrix ι ι ℂ) : StripRange H (entrySum H) := by
  intro v
  refine (Complex.abs_re_le_norm _).trans ?_
  conv_lhs => simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  simp only [entrySum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
  rw [norm_mul, norm_star, norm_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (H i j))
  have hh (l : ι) := single_le_sum (f := fun k => ‖v k‖^2) (fun _ _ => sq_nonneg _) (mem_univ l)
  nlinarith [hh i, hh j, sq_nonneg (‖v i‖-‖v j‖)]

theorem StripRange.nonzero_form (h : StripRange H M) (ha : M < |a|)
    {v : ι → ℂ} (hv : v ≠ 0) : star v ⬝ᵥ (scalar ι (a:ℂ) - H) *ᵥ v ≠ 0 := by
  have hn : 0 < ∑ i, ‖v i‖^2 := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,
      sq_pos_of_pos (norm_pos_iff.mpr hi)⟩
  intro he
  have hs : scalar ι (a:ℂ) = (a:ℂ) • (1 : Matrix ι ι ℂ) := by rw [smul_one_eq_diagonal]; rfl
  rw [hs, Matrix.sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, sub_eq_zero,
    dotProduct_smul, smul_eq_mul, norm_form] at he
  have hh := h v
  rw [← he, ← Complex.ofReal_mul, ofReal_re, abs_mul, abs_of_pos hn] at hh
  exact (not_le.mpr (mul_lt_mul_of_pos_right ha hn)) hh

theorem pencil_mass_zero (ha : ∀ i, (a:ℂ) ≠ x i) (h : H.IsHermitian)
    (hn : ∀ v : ι → ℂ, v ≠ 0 →
      star v ⬝ᵥ (scalar ι (a:ℂ) - realDiag x) *ᵥ v ≠ 0 ∨ star v ⬝ᵥ H *ᵥ v ≠ 0) :
    imagMass (pencil x a H) = 0 := by
  let A := scalar ι (a:ℂ) - realDiag x
  have hA : A.IsHermitian := by
    change (realDiag (fun _ : ι => a) - realDiag x).IsHermitian
    exact (realDiag_hermitian _).sub (realDiag_hermitian _)
  have hp : A * pencil x a H = H := by
    rw [pencil, ← Matrix.mul_assoc]
    have hi : A * diagonal (fun i => ((a:ℂ) - x i)⁻¹) = 1 := by
      unfold A
      rw [scalar_apply, realDiag, diagonal_sub, diagonal_mul_diagonal]
      simp only [mul_inv_cancel₀ (sub_ne_zero.mpr (ha _)), diagonal_one]
    rw [hi, Matrix.one_mul]
  obtain ⟨e,he⟩ := charRoots (pencil x a H)
  rw [imagMass_roots he]
  refine sum_eq_zero fun i hi => ?_
  have hz : e i ∈ (pencil x a H).charpoly.roots := by
    rw [he]
    exact Multiset.mem_map.mpr ⟨i,hi,rfl⟩
  rw [Polynomial.mem_roots (pencil x a H).charpoly_monic.ne_zero, Polynomial.IsRoot,
    Matrix.eval_charpoly] at hz
  obtain ⟨v,hv,hev⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hs : scalar ι (e i) = e i • (1 : Matrix ι ι ℂ) := by rw [smul_one_eq_diagonal]; rfl
  rw [hs, Matrix.sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hev
  have hf : star v ⬝ᵥ H *ᵥ v = e i * (star v ⬝ᵥ A *ᵥ v) := by
    rw [← hp, ← mulVec_mulVec, ← hev, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hm : (star v ⬝ᵥ A *ᵥ v).im = 0 := hA.im_star_dotProduct_mulVec_self v
  have hm' : (star v ⬝ᵥ H *ᵥ v).im = 0 := h.im_star_dotProduct_mulVec_self v
  rw [hf, Complex.mul_im, hm, mul_zero, zero_add] at hm'
  have hn' : (star v ⬝ᵥ A *ᵥ v).re ≠ 0 := by
    intro h₀
    have h₁ : star v ⬝ᵥ A *ᵥ v = 0 := Complex.ext h₀ hm
    exact (hn v hv).elim (fun h' => h' h₁) fun h' => h' (by rw [hf,h₁,mul_zero])
  exact abs_eq_zero.mpr ((mul_eq_zero.mp hm').resolve_right hn')

theorem pencil_support (hx : ∀ i, |x i| ≤ M) (h : H.IsHermitian) (ha : M < |a|) :
    imagMass (pencil x a H) = 0 := by
  have he (i : ι) : (a:ℂ) ≠ x i := by
    intro hi
    apply ha.not_ge
    rw [ofReal_injective hi]
    exact hx i
  exact pencil_mass_zero he h fun _ hv => Or.inl ((realDiag_range_of_abs hx).nonzero_form ha hv)

theorem pencil_vertical_support (ha : ∀ i, (a:ℂ) ≠ x i)
    (h : H.IsHermitian) (hb : entrySum H < |b|) :
    imagMass (pencil x a (H - scalar ι (b:ℂ))) = 0 := by
  have hc : (scalar ι (b:ℂ)).IsHermitian := realDiag_hermitian (fun _ => b)
  apply pencil_mass_zero ha (h.sub hc)
  intro v hv
  right
  rw [← neg_sub, Matrix.neg_mulVec, dotProduct_neg, neg_ne_zero]
  exact (entrySum_range H).nonzero_form hb hv

end Vienna27B
