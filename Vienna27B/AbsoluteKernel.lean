module

public import Vienna27B.PlanarMeasure

@[expose] public section

noncomputable section

open Matrix Complex Polynomial MeasureTheory Set Finset

namespace Vienna27B

def absPrimitive (p : ℂ[X]) (u r : ℝ) :=
  ((r:ℂ) - u) * p.derivative.eval (r:ℂ) - p.eval (r:ℂ)

theorem absPrimitive_deriv (p : ℂ[X]) (u r : ℝ) :
    HasDerivAt (absPrimitive p u) (((r:ℂ) - u) * p.derivative.derivative.eval (r:ℂ)) r := by
  have hh := ((((hasDerivAt_id' (r:ℂ)).sub_const (u:ℂ)).mul
    (p.derivative.hasDerivAt r)).sub (p.hasDerivAt r)).comp_ofReal
  simp only [one_mul, add_sub_cancel_left] at hh
  exact hh

def absIntercept (p : ℂ[X]) (L : ℝ) := absPrimitive p 0 L + absPrimitive p 0 (-L)

def absSlope (p : ℂ[X]) (L : ℝ) := -(p.derivative.eval (L:ℂ) + p.derivative.eval ((-L:ℝ):ℂ))

theorem absolute_kernel (p : ℂ[X]) {u L : ℝ} (hu : |u| ≤ L) :
    (∫ r in (-L)..L, (|u-r|:ℝ) * p.derivative.derivative.eval (r:ℂ)) =
      2 * p.eval (u:ℂ) + absIntercept p L + (u:ℂ) * absSlope p L := by
  let f := fun r : ℝ => (|u-r|:ℝ) * p.derivative.derivative.eval (r:ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨hl,hr⟩ := abs_le.mp hu
  have h₁ : (∫ r in (-L)..u, f r) = -absPrimitive p u u - -absPrimitive p u (-L) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun r => -absPrimitive p u r) (fun r h => ?_) (hf.intervalIntegrable ..)
    rw [uIcc_of_le hl] at h
    unfold f
    rw [abs_of_nonneg (sub_nonneg.mpr h.2), ofReal_sub, ← neg_sub (r:ℂ), neg_mul]
    exact (absPrimitive_deriv p u r).neg
  have h₂ : (∫ r in u..L, f r) = absPrimitive p u L - absPrimitive p u u := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := absPrimitive p u) (fun r h => ?_) (hf.intervalIntegrable ..)
    rw [uIcc_of_le hr] at h
    unfold f
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h.1), ofReal_sub]
    exact absPrimitive_deriv p u r
  change (∫ r in (-L)..L, f r) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-L) u)
    (hf.intervalIntegrable u L), h₁, h₂]
  simp only [absIntercept, absSlope, absPrimitive, Complex.ofReal_zero]
  ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {L : ℝ}

theorem hermitian_trace_poly (h : A.IsHermitian) (p : ℂ[X]) :
    (aeval A p).trace = ∑ i, p.eval (h.eigenvalues i : ℂ) := by
  obtain ⟨e,he⟩ := charRoots A
  have hl : (aeval A p).trace = (A.charpoly.roots.map (fun z => p.eval z)).sum := by
    rw [trace_aeval_eq_sum he, he, Multiset.map_map]
    rfl
  rw [hl, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

theorem realMass_continuous_shift (h : A.IsHermitian) :
    Continuous (fun r : ℝ => realMass (A - scalar ι (r:ℂ))) := by
  simp_rw [realMass_shift h]
  fun_prop

theorem realMass_absolute_integral (h : A.IsHermitian) (hl : entrySum A ≤ L) (p : ℂ[X]) :
    (∫ r in (-L)..L, (realMass (A - scalar ι (r:ℂ)):ℂ) * p.derivative.derivative.eval (r:ℂ)) =
      2 * (aeval A p).trace + (Fintype.card ι:ℂ) * absIntercept p L + A.trace * absSlope p L := by
  have hu (i : ι) : |h.eigenvalues i| ≤ L := by
    have he : (h.eigenvalues i:ℂ) ∈ A.charpoly.roots := by
      rw [h.roots_charpoly_eq_eigenvalues]
      exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩
    exact ((entrySum_range A).roots _ he).trans hl
  have hi (i : ι) (_ : i ∈ Finset.univ) :
      IntervalIntegrable (fun r : ℝ => (|h.eigenvalues i-r|:ℝ) * p.derivative.derivative.eval (r:ℂ))
        volume (-L) L :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  simp_rw [realMass_shift h, Complex.ofReal_sum, Finset.sum_mul]
  rw [intervalIntegral.integral_finsetSum hi]
  simp_rw [fun i => absolute_kernel p (hu i)]
  rw [hermitian_trace_poly h, h.trace_eq_sum_eigenvalues]
  simp only [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, sum_const, card_univ, nsmul_eq_mul]
  rfl

theorem realMass_difference_integral (ha : A.IsHermitian) (hb : B.IsHermitian)
    (ht : A.trace = B.trace) (hl : entrySum A ≤ L) (hl' : entrySum B ≤ L) (p : ℂ[X]) :
    (∫ r in (-L)..L, ((realMass (A - scalar ι (r:ℂ)):ℂ) - realMass (B - scalar ι (r:ℂ))) *
        p.derivative.derivative.eval (r:ℂ)) =
      2 * ((aeval A p).trace - (aeval B p).trace) := by
  have hi {C : Matrix ι ι ℂ} (h : C.IsHermitian) :
      IntervalIntegrable (fun r : ℝ => (realMass (C - scalar ι (r:ℂ)):ℂ) *
        p.derivative.derivative.eval (r:ℂ)) volume (-L) L :=
    ((Complex.continuous_ofReal.comp (realMass_continuous_shift h)).mul
      (p.derivative.derivative.continuous.comp Complex.continuous_ofReal)).intervalIntegrable ..
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hi ha) (hi hb), realMass_absolute_integral ha hl,
    realMass_absolute_integral hb hl', ht]
  ring

end Vienna27B
