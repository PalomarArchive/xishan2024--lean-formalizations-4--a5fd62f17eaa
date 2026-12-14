module

public import Vienna27B.PencilRoots

@[expose] public section

noncomputable section

open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology Real

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {H : Matrix ι ι ℂ} {x : ι → ℝ} {s R : ℝ}

def realPencil (x : ι → ℝ) (H : Matrix ι ι ℂ) (s : ℝ) :=
  realDiag x + ((s:ℂ)⁻¹) • H

omit [Fintype ι] in
theorem realDiag_hermitian (x : ι → ℝ) : (realDiag x).IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  ext i : 1
  simp

omit [Fintype ι] in
theorem realPencil_hermitian (x : ι → ℝ) (h : H.IsHermitian) (s : ℝ) :
    (realPencil x H s).IsHermitian :=
  (realDiag_hermitian x).add (h.smul (by simp [IsSelfAdjoint]))

theorem realPencil_log (hs : s ≠ 0) (h : H.IsHermitian) {z : ℂ}
    (hz : ∀ i, z ≠ ((realPencil_hermitian x h s).eigenvalues i : ℂ)) :
    pencilLog x z H s = Fintype.card ι * Real.log s +
      ∑ i, Real.log ‖z - ((realPencil_hermitian x h s).eigenvalues i : ℂ)‖ := by
  have he : (s:ℂ) • (scalar ι z - realDiag x) - H =
      (s:ℂ) • (scalar ι z - realPencil x H s) := by
    rw [realPencil, ← sub_sub, smul_sub _ _ ((s:ℂ)⁻¹ • H), smul_inv_smul₀ (ofReal_ne_zero.mpr hs)]
  have hp : (scalar ι z - realPencil x H s).det =
      ∏ i, (z - ((realPencil_hermitian x h s).eigenvalues i : ℂ)) := by
    rw [← Matrix.eval_charpoly, (realPencil_hermitian x h s).charpoly_eq, Polynomial.eval_prod]
    simp
  have hne (i) (_ : i ∈ Finset.univ) : ‖z - ((realPencil_hermitian x h s).eigenvalues i : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i))
  rw [pencilLog, he, Matrix.det_smul, hp, norm_mul, norm_pow, norm_prod, Complex.norm_real,
    Real.norm_eq_abs, Real.log_mul (pow_ne_zero _ (abs_ne_zero.mpr hs))
      (Finset.prod_ne_zero_iff.mpr hne), Real.log_prod hne, Real.log_pow, Real.log_abs]

theorem realPencil_log_ae (x : ι → ℝ) (h : H.IsHermitian) (hs : s ≠ 0) :
    ∀ᵐ a : ℝ, pencilLog x a H s = Fintype.card ι * Real.log s +
      ∑ i, Real.log (a - (realPencil_hermitian x h s).eigenvalues i) := by
  filter_upwards [ae_avoid (fun i => ((realPencil_hermitian x h s).eigenvalues i : ℂ))] with a ha
  rw [realPencil_log hs h ha]
  simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]

theorem pencilLog_cauchy (x : ι → ℝ) (h : H.IsHermitian) (hs : s ≠ 0) (hr : 0 < R) :
    Integrable (fun a : ℝ => cauchyWeight R a * pencilLog x a H s) ∧
    (∫ a : ℝ, cauchyWeight R a * pencilLog x a H s) = π * pencilLog x (R * I) H s := by
  let e := (realPencil_hermitian x h s).eigenvalues
  have he : (fun a : ℝ => cauchyWeight R a * pencilLog x a H s) =ᵐ[volume]
      (fun a => cauchyWeight R a * (Fintype.card ι * Real.log s) +
        ∑ i, cauchyWeight R a * Real.log (a-e i)) := by
    filter_upwards [realPencil_log_ae x h hs] with a ha
    rw [ha, mul_add, Finset.mul_sum]
  have hn (i) : (R:ℂ) * I ≠ (e i : ℂ) := by
    intro he'
    have := congrArg Complex.im he'
    simp [hr.ne'] at this
  have h₁ := (cauchyWeight_integrable hr).mul_const ((Fintype.card ι:ℝ) * Real.log s)
  have h₂ (i) (_ : i ∈ Finset.univ) := (cauchy_log hr (e i)).1
  rw [integrable_congr he, integral_congr_ae he]
  refine ⟨h₁.add (integrable_finsetSum _ h₂), ?_⟩
  rw [integral_add h₁ (integrable_finsetSum _ h₂), integral_mul_const, cauchyWeight_integral hr,
    integral_finsetSum _ h₂, realPencil_log hs h hn, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(cauchy_log hr (e i)).2]
  have he' : ‖(e i : ℂ) + R * I‖ = ‖(R:ℂ) * I - e i‖ := by
    simp [Complex.norm_eq_sqrt_sq_add_sq]
  rw [he']

end Vienna27B
