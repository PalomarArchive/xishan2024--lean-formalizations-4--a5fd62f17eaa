module

public import Vienna27B.PlanarExtension

@[expose] public section

noncomputable section

open Matrix Polynomial MeasureTheory Set Filter
open scoped Topology Real Matrix.Norms.Operator

namespace Vienna27B

theorem arcCircleMode_add (m n : ℤ) (t : ℝ) :
    arcCircleMode (m+n) t = arcCircleMode m t * arcCircleMode n t := by
  simp only [arcCircleMode, Int.cast_add, mul_add, add_mul, phase_add]

theorem arcCircleMode_zero (t : ℝ) : arcCircleMode 0 t = 1 := by simp [arcCircleMode]

theorem arcCircleMode_star (m : ℤ) (t : ℝ) :
    star (arcCircleMode m t) = arcCircleMode (-m) t := by
  simp [arcCircleMode, phase_star]

theorem arcCircleMode_nat (m : ℕ) (t : ℝ) :
    arcCircleMode (m : ℤ) t = arcCircleMode 1 t ^ m := by
  rw [arcCircleMode, arcCircleMode, ← phase_nat_mul]
  push_cast
  ring_nf

theorem arcCircleMode_integral (m : ℤ) :
    (∫ t, arcCircleMode m t ∂unitArcMeasure) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, arcCircleMode_zero, unitArcMeasure]
  rw [ite_eq_right hm, unitArcMeasure, ← intervalIntegral.integral_of_le zero_le_one]
  let a := 2 * π * (m : ℝ)
  have h : (a : ℂ) * Complex.I ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr
      (mul_ne_zero (by positivity) (Int.cast_ne_zero.mpr hm))) Complex.I_ne_zero
  have he (t : ℝ) : arcCircleMode m t = Complex.exp ((a : ℂ)*Complex.I*t) := by
    unfold arcCircleMode phase a
    push_cast; ring_nf
  simp_rw [he]
  rw [integral_exp_mul_complex h]
  simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, Complex.exp_zero]
  change (phase a - 1) / _ = _
  rw [phase_integer_turn, sub_self, zero_div]

theorem arc_integrable_of_continuous {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f unitArcMeasure :=
  hf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- A polynomial boundary value and its value at the center of the disk. -/
def PolyArc (f : ℝ → ℂ) (c : ℂ) : Prop :=
  ∃ p : ℂ[X], (∀ t, f t = p.eval (arcCircleMode 1 t)) ∧ p.eval 0 = c

namespace PolyArc

variable {f g : ℝ → ℂ} {c a : ℂ}

theorem const (c : ℂ) : PolyArc (fun _ => c) c := ⟨C c, fun _ => eval_C.symm, eval_C⟩

theorem mode {m : ℕ} (hm : 0 < m) : PolyArc (arcCircleMode m) 0 := by
  refine ⟨X^m, fun t => ?_, ?_⟩
  · rw [arcCircleMode_nat, eval_pow, eval_X]
  · rw [eval_pow, eval_X, zero_pow hm.ne']

theorem add (h : PolyArc f c) (k : PolyArc g a) :
    PolyArc (fun t => f t + g t) (c+a) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p+q, fun t => by simp only [hp, hq, eval_add], eval_add⟩

theorem mul (h : PolyArc f c) (k : PolyArc g a) :
    PolyArc (fun t => f t * g t) (c*a) := by
  obtain ⟨p,hp,rfl⟩ := h
  obtain ⟨q,hq,rfl⟩ := k
  exact ⟨p*q, fun t => by simp only [hp, hq, eval_mul], eval_mul⟩

theorem sum {α : Type*} (s : Finset α) {f : α → ℝ → ℂ} {c : α → ℂ}
    (h : ∀ i ∈ s, PolyArc (f i) (c i)) :
    PolyArc (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem continuous (h : PolyArc f c) : Continuous f := by
  obtain ⟨p,hp,_⟩ := h
  rw [funext hp]
  exact p.continuous.comp (by unfold arcCircleMode phase; fun_prop : Continuous (arcCircleMode 1))

theorem mean (h : PolyArc f c) : (∫ t, f t ∂unitArcMeasure) = c := by
  obtain ⟨p,hp,rfl⟩ := h
  rw [funext hp]
  clear hp
  have hi (q : ℂ[X]) : Integrable (fun t => q.eval (arcCircleMode 1 t)) unitArcMeasure :=
    arc_integrable_of_continuous (PolyArc.continuous ⟨q,fun _ => rfl,rfl⟩)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [integral_add (hi p) (hi q), hp, hq]
  | monomial n a =>
    simp only [eval_monomial, ← arcCircleMode_nat]
    rw [integral_const_mul, arcCircleMode_integral]
    by_cases h : n = 0 <;> simp [h]

end PolyArc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def MatrixArc (A : ℝ → Matrix ι ι ℂ) (B : Matrix ι ι ℂ) : Prop :=
  ∀ i j, PolyArc (fun t => A t i j) (B i j)

namespace MatrixArc

variable {A D : ℝ → Matrix ι ι ℂ} {B E : Matrix ι ι ℂ}

omit [Fintype ι] [DecidableEq ι] in
theorem const (B : Matrix ι ι ℂ) : MatrixArc (fun _ => B) B := fun i j => PolyArc.const (B i j)

omit [Fintype ι] [DecidableEq ι] in
theorem add (h : MatrixArc A B) (k : MatrixArc D E) :
    MatrixArc (fun t => A t + D t) (B+E) := fun i j => (h i j).add (k i j)

omit [DecidableEq ι] in
theorem mul (h : MatrixArc A B) (k : MatrixArc D E) :
    MatrixArc (fun t => A t * D t) (B*E) := by
  intro i j
  exact PolyArc.sum _ fun a _ => (h i a).mul (k a j)

theorem pow (h : MatrixArc A B) (n : ℕ) : MatrixArc (fun t => (A t)^n) (B^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul h

theorem polynomial (h : MatrixArc A B) (p : ℂ[X]) :
    MatrixArc (fun t => aeval (A t) p) (aeval B p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, aeval_C, map_pow, aeval_X]
    exact (const _).mul (h.pow n)

omit [Fintype ι] [DecidableEq ι] in
theorem continuous (h : MatrixArc A B) : Continuous A :=
  continuous_matrix fun i j => (h i j).continuous

omit [DecidableEq ι] in
theorem trace (h : MatrixArc A B) : PolyArc (fun t => (A t).trace) B.trace :=
  PolyArc.sum _ fun i _ => h i i

theorem poly_mean (h : MatrixArc A 0) (p : ℂ[X]) :
    (∫ t, (aeval (A t) p).trace.re ∂unitArcMeasure) = Fintype.card ι * (p.eval 0).re := by
  have ha := (h.polynomial p).trace
  have hi := arc_integrable_of_continuous ha.continuous
  have hr : (∫ t, (aeval (A t) p).trace.re ∂unitArcMeasure) =
      (∫ t, (aeval (A t) p).trace ∂unitArcMeasure).re := integral_re hi
  rw [hr, ha.mean, ← Polynomial.coeff_zero_eq_aeval_zero', Polynomial.coeff_zero_eq_eval_zero, Matrix.algebraMap_eq_diagonal, trace_diagonal]
  simp [Complex.mul_re]

theorem spectral_mean (h : MatrixArc A 0) {ρ : ℝ} (h₀ : 0 ≤ ρ) (h₁ : ρ < 1)
    (hs : ∀ t, StripRange (A t) ρ) :
    (∫ t, spectralU (A t) ∂unitArcMeasure) = Fintype.card ι * stripConstant := by
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
    h.continuous.norm.continuousOn
  have hn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖A t‖ ≤ M :=
    hM (mem_image_of_mem _ ht)
  have hm := (norm_nonneg _).trans (hn 0 ⟨le_rfl,zero_le_one⟩)
  let ε := fun n : ℕ => 1/((n : ℝ)+1)
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp _ hd using fun n => strip_polynomial_approximation h₁ h₀ hm
    (show 0 < ε n by unfold ε; positivity)
  have hi := arc_integrable_of_continuous (spectralU_continuous.comp h.continuous)
  have hu (n : ℕ) : Integrable (fun t => (aeval (A t) (p n)).trace.re) unitArcMeasure :=
    arc_integrable_of_continuous (Complex.continuous_re.comp (h.polynomial (p n)).trace.continuous)
  have ht : Tendsto (fun n => ∫ t, (aeval (A t) (p n)).trace.re ∂unitArcMeasure)
      atTop (𝓝 (∫ t, spectralU (A t) ∂unitArcMeasure)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (g := fun n => (Fintype.card ι : ℝ) * (M^2 * ε n) * unitArcMeasure.real univ)
        (fun _ => norm_nonneg _) (fun n => ?_) ?_)
    · rw [norm_sub_rev, ← integral_sub (show Integrable (fun t => spectralU (A t)) unitArcMeasure
          from hi) (hu n)]
      apply norm_integral_le_of_norm_le_const
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))]
        with t ht
      rw [Real.norm_eq_abs]
      exact spectralU_approximation_on (hd n) (hn t ⟨ht.1.le,ht.2⟩) (hs t).roots
    · simpa only [mul_zero, zero_mul] using
        ((he.const_mul (M^2)).const_mul (Fintype.card ι : ℝ)).mul_const (unitArcMeasure.real univ)
  simp_rw [h.poly_mean, hp, Complex.ofReal_re] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

end MatrixArc
end Vienna27B
