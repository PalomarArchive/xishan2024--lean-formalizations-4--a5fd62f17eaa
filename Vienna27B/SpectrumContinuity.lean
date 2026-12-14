module

public import Vienna27B.PinchedSpectrum
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

noncomputable section

open Matrix Finset Polynomial Set Filter
open scoped Matrix.Norms.Operator Topology

namespace Vienna27B

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem enumerate_complex (s : Multiset ℂ) {N : ℕ} (h : s.card = N) :
    ∃ e : Fin N → ℂ, s = Multiset.map e univ.val := by
  have he : s.toList.length = N := by simpa using h
  rw [← he]
  refine ⟨s.toList.get, ?_⟩
  rw [Fin.univ_def]
  simp only [Multiset.map_coe, ← List.ofFn_eq_map, List.ofFn_get, Multiset.coe_toList]

theorem charRoots (X : Matrix ι ι ℂ) :
    ∃ e : Fin (Fintype.card ι) → ℂ, X.charpoly.roots = Multiset.map e univ.val := by
  apply enumerate_complex
  exact (IsAlgClosed.splits X.charpoly).natDegree_eq_card_roots.symm.trans
    X.charpoly_natDegree_eq_dim

theorem spectralU_roots {X : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    (h : X.charpoly.roots = Multiset.map e univ.val) :
    spectralU X = ∑ i, stripU (e i).re (e i).im := by
  rw [spectralU, h, Multiset.map_map]
  rfl

theorem root_norm_le {X : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    (h : X.charpoly.roots = Multiset.map e univ.val) (i : Fin (Fintype.card ι)) :
    ‖e i‖ ≤ ‖X‖ := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt i.isLt)
  apply spectrum.norm_le_norm_of_mem (𝕜 := ℂ)
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly,
    ← Polynomial.mem_roots X.charpoly_monic.ne_zero, h]
  exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩

theorem det_roots_prod {X : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    (h : X.charpoly.roots = Multiset.map e univ.val) (z : ℂ) :
    ((scalar ι z)-X).det = ∏ i, (z-e i) := by
  rw [← Matrix.eval_charpoly, (IsAlgClosed.splits X.charpoly).eval_eq_prod_roots_of_monic
    X.charpoly_monic, h, Multiset.map_map]
  rfl

theorem charRoots_limit {X : Matrix ι ι ℂ} {e : Fin (Fintype.card ι) → ℂ}
    {A : ℕ → Matrix ι ι ℂ} {v : ℕ → Fin (Fintype.card ι) → ℂ}
    (hA : Tendsto A atTop (𝓝 X)) (hv : Tendsto v atTop (𝓝 e))
    (h : ∀ n, (A n).charpoly.roots = Multiset.map (v n) univ.val) :
    X.charpoly.roots = Multiset.map e univ.val := by
  have he : X.charpoly = ∏ i, (Polynomial.X - Polynomial.C (e i)) := by
    apply Polynomial.funext
    intro z
    rw [Matrix.eval_charpoly, Polynomial.eval_prod]
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hl : Tendsto (fun n => ((scalar ι z)-A n).det) atTop (𝓝 (((scalar ι z)-X).det)) :=
      ((continuous_const.sub continuous_id).matrix_det.tendsto X).comp hA
    simp_rw [fun n => det_roots_prod (h n) z] at hl
    apply tendsto_nhds_unique hl
    exact tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (tendsto_pi_nhds.mp hv i)
  rw [he, Polynomial.roots_prod]
  · simp
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

theorem spectralU_continuous : Continuous (spectralU (ι := ι)) := by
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
  simp_rw [spectralU_roots h, fun n => spectralU_roots (hv n)]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hi := tendsto_pi_nhds.mp he i
  exact (stripU_continuous.tendsto _).comp
    (((Complex.continuous_re.tendsto _).comp hi).prodMk_nhds
      ((Complex.continuous_im.tendsto _).comp hi))

theorem spectralU_bound (X : Matrix ι ι ℂ) :
    ‖spectralU X‖ ≤ Fintype.card ι * (‖X‖ + 1) := by
  obtain ⟨e,he⟩ := charRoots X
  rw [spectralU_roots he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _ : Fin (Fintype.card ι), (‖X‖+1) := by
      refine sum_le_sum fun i _ => ?_
      rw [Real.norm_eq_abs, abs_le]
      have hb := abs_le.mp (stripU_growth (e i).re (e i).im)
      have hi := (Complex.abs_im_le_norm (e i)).trans (root_norm_le he i)
      constructor <;> linarith [abs_nonneg (e i).im]
    _ = _ := by simp [mul_add]

theorem spectralU_radial (X Y : Matrix ι ι ℂ) :
    Tendsto (fun ρ : ℝ => spectralU ((ρ : ℂ) • X + Complex.I • Y))
      (𝓝[<] 1) (𝓝 (spectralU (X + Complex.I • Y))) := by
  have h : Continuous (fun ρ : ℝ => spectralU ((ρ : ℂ) • X + Complex.I • Y)) :=
    spectralU_continuous.comp ((Complex.continuous_ofReal.smul continuous_const).add
      continuous_const)
  simpa using (h.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))

theorem spectralU_boundary_comparison (b : ι → ℝ) (Y : Matrix ι ι ℂ)
    (h : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      spectralU ((ρ : ℂ) • realDiag b + Complex.I • pinch b Y) ≤
      spectralU ((ρ : ℂ) • realDiag b + Complex.I • Y)) :
    spectralU (realDiag b + Complex.I • pinch b Y) ≤ spectralU (realDiag b + Complex.I • Y) := by
  apply le_of_tendsto_of_tendsto (spectralU_radial _ _) (spectralU_radial _ _)
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with ρ hρ
  exact h ρ hρ

end Vienna27B
