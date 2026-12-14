module

public import Vienna27B.VerticalLog

@[expose] public section

noncomputable section

open Matrix Complex Set Filter MeasureTheory
open scoped Matrix.Norms.Operator Topology Real

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def imagMass (A : Matrix ι ι ℂ) : ℝ :=
  (A.charpoly.roots.map (fun z => |z.im|)).sum

theorem imagMass_roots {A : Matrix ι ι ℂ} {κ : Type*} [Fintype κ] {e : κ → ℂ}
    (he : A.charpoly.roots = Multiset.map e Finset.univ.val) :
    imagMass A = ∑ i, |(e i).im| := by
  rw [imagMass, he, Multiset.map_map]
  rfl

theorem imagMass_nonneg (A : Matrix ι ι ℂ) : 0 ≤ imagMass A := by
  obtain ⟨e,he⟩ := charRoots A
  rw [imagMass_roots he]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem imagMass_continuous : Continuous (imagMass (ι := ι)) := by
  apply continuous_iff_continuousAt.mpr
  intro X
  have : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  apply tendsto_of_subseq_tendsto
  intro A hA
  choose v hv using fun n => charRoots (A n)
  obtain ⟨C,hC⟩ := hA.norm.bddAbove_range
  have hV : ∀ n, v n ∈ Metric.closedBall (0 : Fin (Fintype.card ι) → ℂ) C := by
    intro n
    have hc : ‖A n‖ ≤ C := hC (Set.mem_range_self n)
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg
      ((norm_nonneg _).trans hc)]
    exact fun i => (root_norm_le (hv n) i).trans hc
  obtain ⟨e,_,φ,hφ,he⟩ := (isCompact_closedBall _ _).tendsto_subseq hV
  have h := charRoots_limit (hA.comp hφ.tendsto_atTop) he (fun n => hv (φ n))
  refine ⟨φ, ?_⟩
  simp_rw [imagMass_roots h, fun n => imagMass_roots (hv n)]
  exact tendsto_finsetSum _ fun i _ =>
    ((Complex.continuous_im.tendsto _).comp (tendsto_pi_nhds.mp he i)).abs

open Polynomial in
theorem imagMass_polynomial {A : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    (he : A.charpoly.roots = Multiset.map e Finset.univ.val) (p : Polynomial ℂ) :
    imagMass (Polynomial.aeval A p) = ∑ i, |(p.eval (e i)).im| := by
  have hp : (aeval A p).charpoly = ∏ i, (X-C (p.eval (e i))) := by
      apply Polynomial.funext
      intro z
      rw [Matrix.eval_charpoly, Polynomial.eval_prod]
      have hd := det_aeval_eq_prod he (C z - p)
      simp only [aeval_sub, aeval_C, eval_sub, eval_C] at hd
      simp only [eval_sub, eval_X, eval_C]
      exact hd
  rw [imagMass, hp, Polynomial.roots_prod]
  · simp [List.sum_ofFn]
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

theorem imagMass_smul (A : Matrix ι ι ℂ) (r : ℝ) :
    imagMass ((r:ℂ) • A) = |r| * imagMass A := by
  obtain ⟨e,he⟩ := charRoots A
  have h := imagMass_polynomial he (Polynomial.C (r:ℂ) * Polynomial.X)
  simp only [map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, Polynomial.aeval_X,
    Matrix.smul_mul, Matrix.one_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_im, ofReal_im, ofReal_re, zero_mul, add_zero, abs_mul, ← Finset.mul_sum] at h
  rwa [imagMass_roots he]

theorem imagMass_shift (A : Matrix ι ι ℂ) (r : ℝ) :
    imagMass (A - scalar ι (r:ℂ)) = imagMass A := by
  obtain ⟨e,he⟩ := charRoots A
  have h := imagMass_polynomial he (Polynomial.X - Polynomial.C (r:ℂ))
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, sub_im, ofReal_im, sub_zero] at h
  rw [imagMass_roots he]
  exact h

def pencil (x : ι → ℝ) (z : ℂ) (H : Matrix ι ι ℂ) :=
  diagonal (fun i => (z - (x i : ℂ))⁻¹) * H

def pencilLog (x : ι → ℝ) (z : ℂ) (H : Matrix ι ι ℂ) (s : ℝ) :=
  Real.log ‖((s:ℂ) • (scalar ι z - realDiag x) - H).det‖

theorem pencil_det {x : ι → ℝ} {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ))
    (H : Matrix ι ι ℂ) (s : ℝ) :
    ((s:ℂ) • (scalar ι z - realDiag x) - H).det =
    (scalar ι z - realDiag x).det * (scalar ι (s:ℂ) - pencil x z H).det := by
  have hinv : (scalar ι z - realDiag x) * diagonal (fun i => (z - (x i : ℂ))⁻¹) = 1 := by
    rw [scalar_apply, realDiag, diagonal_sub, diagonal_mul_diagonal]
    simp only [mul_inv_cancel₀ (sub_ne_zero.mpr (hz _)), diagonal_one]
  rw [← Matrix.det_mul, Matrix.mul_sub, pencil, ← Matrix.mul_assoc, hinv, Matrix.one_mul,
    show scalar ι (s:ℂ) = (s:ℂ) • (1 : Matrix ι ι ℂ) by rw [smul_one_eq_diagonal]; rfl,
    Matrix.mul_smul, Matrix.mul_one]

theorem ae_avoid {κ : Type*} [Fintype κ] (e : κ → ℂ) :
    ∀ᵐ s : ℝ, ∀ i, (s:ℂ) ≠ e i := by
  apply ae_all_iff.mpr
  intro i
  filter_upwards [show ∀ᵐ t : ℝ, t ≠ (e i).re by simp [ae_iff]] with s hs
  exact fun h => hs (congrArg Complex.re h)

theorem pencilLog_roots {x : ι → ℝ} {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ))
    {H : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    (he : (pencil x z H).charpoly.roots = Multiset.map e Finset.univ.val) :
    ∀ᵐ s : ℝ, pencilLog x z H s =
      Real.log ‖(scalar ι z - realDiag x).det‖ +
        (∑ i, rootLog (e i) s) + Fintype.card ι * Real.log s := by
  have h₀ : (scalar ι z - realDiag x).det ≠ 0 := by
    rw [scalar_apply, realDiag, diagonal_sub, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i)
  filter_upwards [ae_avoid e] with s hs
  have hh (i) (_ : i ∈ Finset.univ) : ‖(s:ℂ) - e i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hs i))
  rw [pencilLog, pencil_det hz, det_roots_prod he, norm_mul, norm_prod,
    Real.log_mul (norm_ne_zero_iff.mpr h₀) (Finset.prod_ne_zero_iff.mpr hh), Real.log_prod hh]
  simp only [rootLog, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

theorem pencilLog_limit {x : ι → ℝ} {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ))
    (H C : Matrix ι ι ℂ) :
    Tendsto (fun R => ∫ s, cauchyCut R s * (pencilLog x z H s - pencilLog x z C s))
      atTop (𝓝 (π * (imagMass (pencil x z H) - imagMass (pencil x z C)))) := by
  obtain ⟨e,he⟩ := charRoots (pencil x z H)
  obtain ⟨d,hd⟩ := charRoots (pencil x z C)
  rw [imagMass_roots he, imagMass_roots hd, mul_sub, Finset.mul_sum, Finset.mul_sum]
  have hh := (tendsto_finsetSum Finset.univ fun i _ => rootLog_limit (e i)).sub
    (tendsto_finsetSum Finset.univ fun i _ => rootLog_limit (d i))
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hr
  have hi (v : Fin (Fintype.card ι) → ℂ) (i) (_ : i ∈ Finset.univ) :=
    rootLog_integrable hr (v i)
  rw [← integral_finsetSum _ (hi e), ← integral_finsetSum _ (hi d),
    ← integral_sub (integrable_finsetSum _ (hi e)) (integrable_finsetSum _ (hi d))]
  apply integral_congr_ae
  filter_upwards [pencilLog_roots hz he, pencilLog_roots hz hd] with s h₁ h₂
  rw [h₁, h₂, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem pencilLog_integral {x : ι → ℝ} {z : ℂ} (hz : ∀ i, z ≠ (x i : ℂ))
    {H C : Matrix ι ι ℂ} (hi : Integrable (fun s => pencilLog x z H s - pencilLog x z C s)) :
    (∫ s, pencilLog x z H s - pencilLog x z C s) =
      π * (imagMass (pencil x z H) - imagMass (pencil x z C)) :=
  tendsto_nhds_unique (integral_cauchyCut_limit hi) (pencilLog_limit hz H C)

end Vienna27B
