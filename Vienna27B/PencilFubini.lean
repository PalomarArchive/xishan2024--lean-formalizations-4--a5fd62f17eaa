module

public import Vienna27B.PencilOverlap

@[expose] public section

noncomputable section

open Matrix MeasureTheory Filter Finset
open scoped Matrix.Norms.Operator Real Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} {x : ι → ℝ} {s R : ℝ}

theorem overlap_sum {W : Matrix ι ι ℂ} (hw : Wᴴ * W = 1) (hw' : W * Wᴴ = 1)
    (f g : ι → ℝ) (u : ℝ) :
    u * ((∑ i, f i) - ∑ j, g j) =
      ∑ i, ∑ j, ‖W i j‖^2 * (u * (f i - g j)) := by
  simp only [mul_sub, sum_sub_distrib]
  have h₁ (i) : (∑ j, ‖W i j‖^2 * (u*f i)) = u * f i := by
    rw [← sum_mul, matrix_row_norms hw', one_mul]
  have h₂ (j) : (∑ i, ‖W i j‖^2 * (u*g j)) = u * g j := by
    rw [← sum_mul, matrix_col_norms hw, one_mul]
  rw [sum_comm (f := fun i j => ‖W i j‖^2 * (u*g j))]
  simp only [h₁, h₂, Finset.mul_sum]

def weightedPencilLog (R : ℝ) (x : ι → ℝ) (H : Matrix ι ι ℂ) (p : ℝ × ℝ) :=
  cauchyWeight R p.2 * (pencilLog x p.2 H p.1 - pencilLog x p.2 (pinch x H) p.1)

theorem weightedPencilLog_section (hr : 0 < R) (x : ι → ℝ) (h : H.IsHermitian) (hs : s ≠ 0) :
    Integrable (fun a => weightedPencilLog R x H (s,a)) := by
  simp only [weightedPencilLog, mul_sub]
  exact (pencilLog_cauchy x h hs hr).1.sub (pencilLog_cauchy x (pinch_hermitian x h) hs hr).1

theorem weightedPencilLog_bound (hr : 0 < R) (x : ι → ℝ) (h : H.IsHermitian) (hs : s ≠ 0) :
    (∫ a, ‖weightedPencilLog R x H (s,a)‖) ≤
      (Fintype.card ι : ℝ) * (Fintype.card ι * (translationBound R * overlapBound x H)) *
        pencilDecay s := by
  let hA := realPencil_hermitian x h s
  let hB := realPencil_hermitian x (pinch_hermitian x h) s
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℂ := hB.eigenvectorUnitary
  let W := Uᴴ * V
  let u := hA.eigenvalues
  let v := hB.eigenvalues
  obtain ⟨hu,hu',ha,_⟩ := eigenbasis_relations hA
  obtain ⟨hv,hv',_,hb⟩ := eigenbasis_relations hB
  have hw : Wᴴ * W = 1 := by
    rw [show W = Uᴴ * V from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc U, show U * Uᴴ = 1 from hu', Matrix.one_mul]
    exact hv
  have hw' : W * Wᴴ = 1 := by
    rw [show W = Uᴴ * V from rfl, conjTranspose_mul, conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc V, show V * Vᴴ = 1 from hv', Matrix.one_mul]
    exact hu
  let f := fun i j (a : ℝ) => cauchyWeight R a * (Real.log (a-u i) - Real.log (a-v j))
  let g := fun i j (a : ℝ) => ‖W i j‖^2 * ‖f i j a‖
  have hg (i j) : Integrable (g i j) := by
    have hf : Integrable (f i j) := by
      simp only [f, mul_sub]
      exact (cauchy_log hr (u i)).1.sub (cauchy_log hr (v j)).1
    exact hf.norm.const_mul _
  have hle : ∀ᵐ a, ‖weightedPencilLog R x H (s,a)‖ ≤ ∑ i, ∑ j, g i j a := by
    filter_upwards [realPencil_log_ae x h hs, realPencil_log_ae x (pinch_hermitian x h) hs]
      with a h₁ h₂
    rw [weightedPencilLog, h₁, h₂, add_sub_add_left_eq_sub,
      overlap_sum hw hw' (fun i => Real.log (a-u i)) (fun j => Real.log (a-v j))]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_))
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  have hbound (i j : ι) : (∫ a, g i j a) ≤ translationBound R * (overlapBound x H * pencilDecay s) := by
    unfold g
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (log_translation hr (u i) (v j)) (sq_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pencil_overlap hs hu hu' hv ha hb i j) (translationBound_nonneg hr)
  have hi (i) (_ : i ∈ univ) := integrable_finsetSum univ fun j _ => hg i j
  refine (integral_mono_ae (weightedPencilLog_section hr x h hs).norm
    (integrable_finsetSum _ hi) hle).trans ?_
  rw [integral_finsetSum _ hi]
  simp_rw [integral_finsetSum _ (fun j _ => hg _ j)]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => hbound i j).trans_eq ?_
  simp [mul_assoc]

theorem pencilLog_measurable (x : ι → ℝ) (H : Matrix ι ι ℂ) :
    Measurable (fun p : ℝ × ℝ => pencilLog x p.2 H p.1) := by
  have hc : Continuous (fun p : ℝ × ℝ =>
      (p.1:ℂ) • (scalar ι (p.2:ℂ) - realDiag x) - H) := by
    rw [show (fun p : ℝ × ℝ => (p.1:ℂ) • (scalar ι (p.2:ℂ) - realDiag x) - H) =
        fun p => (p.1:ℂ) • ((p.2:ℂ) • (1 : Matrix ι ι ℂ) - realDiag x) - H by
      funext p; rw [smul_one_eq_diagonal]; rfl]
    fun_prop
  exact hc.matrix_det.norm.measurable.log

theorem weightedPencilLog_integrable (hr : 0 < R) (x : ι → ℝ) (h : H.IsHermitian) :
    Integrable (weightedPencilLog R x H) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (weightedPencilLog R x H) (volume.prod volume) :=
    ((show Measurable (fun p : ℝ × ℝ => cauchyWeight R p.2) by unfold cauchyWeight; fun_prop).mul
      ((pencilLog_measurable x H).sub (pencilLog_measurable x (pinch x H)))).aestronglyMeasurable
  have hs : ∀ᵐ s : ℝ, s ≠ 0 := by simp [ae_iff]
  refine (integrable_prod_iff hm).mpr ⟨hs.mono (fun _ h' => weightedPencilLog_section hr x h h'),
    (pencilDecay_integrable.const_mul
      ((Fintype.card ι : ℝ) * (Fintype.card ι * (translationBound R * overlapBound x H)))).mono'
      hm.norm.integral_prod_right' ?_⟩
  filter_upwards [hs] with s hs'
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  exact weightedPencilLog_bound hr x h hs'

theorem imagMass_hermitian (h : H.IsHermitian) : imagMass H = 0 := by
  rw [imagMass_roots h.roots_charpoly_eq_eigenvalues]
  simp

theorem imagMass_pinch (x : ι → ℝ) (h : H.IsHermitian) (a : ℝ) :
    imagMass (pencil x a (pinch x H)) = 0 := by
  apply imagMass_hermitian
  ext i j : 1
  have he : star (H j i) = H i j := congrArg (fun M : Matrix ι ι ℂ => M i j) h.eq
  by_cases h' : x i = x j
  · simp only [conjTranspose_apply, pencil, diagonal_mul, pinch, h', ite_true, star_mul,
      star_inv₀, star_sub, he, Complex.star_def, Complex.conj_ofReal]
    rw [mul_comm]
  · simp [pencil, diagonal_mul, pinch, h', Ne.symm h']

theorem pencil_fubini (hr : 0 < R) (x : ι → ℝ) (h : H.IsHermitian) :
    Integrable (fun a : ℝ => cauchyWeight R a * imagMass (pencil x a H)) ∧
    (∫ a : ℝ, cauchyWeight R a * imagMass (pencil x a H)) =
      π * (imagMass (pencil x (R * Complex.I) H) -
        imagMass (pencil x (R * Complex.I) (pinch x H))) := by
  let f := weightedPencilLog R x H
  let g := fun a : ℝ => cauchyWeight R a * imagMass (pencil x a H)
  let z := (R:ℂ) * Complex.I
  let q := fun s => pencilLog x z H s - pencilLog x z (pinch x H) s
  have hi := weightedPencilLog_integrable hr x h
  have he : (fun a => ∫ s, f (s,a)) =ᵐ[volume] fun a => π * g a := by
    filter_upwards [hi.prod_left_ae, ae_avoid (fun i => (x i : ℂ))] with a ha hx
    have ha' : Integrable (fun s => pencilLog x a H s - pencilLog x a (pinch x H) s) :=
      (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (cauchyWeight_pos hr a).ne') _).mp ha
    simp only [f, weightedPencilLog, g]
    rw [integral_const_mul, pencilLog_integral hx ha', imagMass_pinch x h, sub_zero, mul_left_comm]
  have he' : (fun s => ∫ a, f (s,a)) =ᵐ[volume] fun s => π * q s := by
    filter_upwards [show ∀ᵐ s : ℝ, s ≠ 0 by simp [ae_iff]] with s hs
    obtain ⟨h₁,h₂⟩ := pencilLog_cauchy x h hs hr
    obtain ⟨h₃,h₄⟩ := pencilLog_cauchy x (pinch_hermitian x h) hs hr
    simp only [f, weightedPencilLog, mul_sub, q, z, integral_sub h₁ h₃, h₂, h₄]
  have hz (i) : z ≠ (x i : ℂ) := by
    intro e
    have hh := congrArg Complex.im e
    simp [z, hr.ne'] at hh
  have hπ := isUnit_iff_ne_zero.mpr Real.pi_ne_zero
  have hq : Integrable q := (integrable_const_mul_iff hπ _).mp (hi.integral_prod_left.congr he')
  refine ⟨(integrable_const_mul_iff hπ _).mp (hi.integral_prod_right.congr he), ?_⟩
  have hf := (integral_prod_symm f hi).symm.trans (integral_prod f hi)
  rw [integral_congr_ae he, integral_congr_ae he', integral_const_mul, integral_const_mul] at hf
  exact (mul_left_cancel₀ Real.pi_ne_zero hf).trans (pencilLog_integral hz hq)

end Vienna27B
