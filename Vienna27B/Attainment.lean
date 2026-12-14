module

public import Vienna27B.Secant

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder

namespace Vienna27B

variable {n d : ℕ} [NeZero d]

def layerAngle (t : Fin 4) (r s : Fin d) : ℝ :=
  Real.pi * ((r.val : ℝ) - s.val) * t.val / (2 * d)

def phaseShift (h : ℕ) (t : Fin 4) (j : Fin d) :
    Matrix (Fin d × Fin h) (Fin d × Fin h) ℂ :=
  fun x y => if y = (x.1 + j, x.2) then phase (layerAngle t x.1 y.1) else 0

private theorem phaseVector_product (t : Fin 4) (r s a j : Fin d) :
    phase (-2 * Real.pi * j.val * a.val / d) *
      (phaseVector d t a r * star (phaseVector d t a s)) =
    (d : ℂ)⁻¹ * phase (layerAngle t r s) *
      phase (2 * Real.pi * ((s.val : ℝ) - (r+j).val) * a.val / d) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hm : ((r+j).val : ℝ) =
      (r.val : ℝ) + j.val - d * (((r.val+j.val)/d : ℕ) : ℝ) := by
    rw [Fin.val_add]
    exact (eq_sub_iff_add_eq).mpr (by exact_mod_cast Nat.mod_add_div (r.val+j.val) d)
  have hs : (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ) = (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← pow_two, Real.sq_sqrt (by positivity)]
    simp
  let v (x : Fin d) := -(2 * Real.pi * (x.val : ℝ) * ((a.val : ℝ) - t.val / 4) / d)
  have hv (x : Fin d) : phaseVector d t a x =
      (((Real.sqrt d)⁻¹ : ℝ) : ℂ) * phase (v x) := by
    unfold phaseVector phase v
    rw [mul_comm Complex.I]
  have he :
      -2 * Real.pi * j.val * a.val / d + (v r + -v s) =
      layerAngle t r s + 2 * Real.pi * ((s.val : ℝ) - (r+j).val) * a.val / d +
        2 * Real.pi * ((-(((r.val+j.val)/d : ℕ) : ℤ) * a.val : ℤ) : ℝ) := by
    rw [hm]
    unfold v layerAngle
    simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast]
    field_simp
    ring
  rw [hv, hv, star_mul', phase_star, Complex.star_def, Complex.conj_ofReal]
  calc
    _ = ((((Real.sqrt d)⁻¹ : ℝ) : ℂ) * (((Real.sqrt d)⁻¹ : ℝ) : ℂ)) *
        phase (-2 * Real.pi * j.val * a.val / d + (v r + -v s)) := by
          rw [phase_add, phase_add]
          ring
    _ = _ := by rw [hs, he, phase_add_integer_turn, phase_add, ← mul_assoc]

theorem phaseBlock_transform (h : ℕ) (t : Fin 4) (j : Fin d) :
    (∑ a, phase (-2 * Real.pi * j.val * a.val / d) • phaseBlock h t a) =
      phaseShift h t j := by
  ext ⟨r,x⟩ ⟨s,y⟩ : 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, phaseBlock, phaseShift, Prod.mk.injEq]
  by_cases hx : x = y
  · subst y
    simp only [ite_true, and_true, phaseVector_product, ← Finset.mul_sum, phase_orthogonality]
    have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
    split <;> simp_all [mul_right_comm]
  · simp [hx, Ne.symm hx]

omit [NeZero d] in
theorem outcomeTransform_neg (M : POVM n d) (m : ℝ) :
    outcomeTransform M (-m) = (outcomeTransform M m)ᴴ := by
  simp only [outcomeTransform, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    phase_star, fun a => (M.positive a).isHermitian.eq]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  ring

omit [NeZero d] in
private theorem phaseShift_trace {h : ℕ} (W : Matrix (Fin n) (Fin d × Fin h) ℂ)
    (hW : Wᴴ * W = 1) (j : Fin d) (t u : Fin 4) :
    ((W * phaseShift h t j * Wᴴ) * (W * phaseShift h u j * Wᴴ)ᴴ).trace =
    ∑ r : Fin d, ∑ _ : Fin h,
      phase (layerAngle t r (r+j) - layerAngle u r (r+j)) := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, Matrix.mul_assoc (W * _) Wᴴ W, hW, Matrix.mul_one,
    ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW,
    Matrix.one_mul, trace, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r _
  apply Finset.sum_congr rfl
  intro x _
  simp only [diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_eq_single (r+j,x)]
  · simp [phaseShift, phase_star, sub_eq_add_neg, phase_add]
  · intro b _ hb
    simp [phaseShift, hb]
  · simp

private theorem wrap_phase (j r : Fin d) (t : Fin 4) :
    phase (clockAngle j t - clockAngle (0 : Fin d) t) *
        phase (layerAngle t r (r+j) - layerAngle (clockStep t) r (r+j)) =
      if r.val < d-j.val then 1 else -Complex.I := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hnext : ((clockStep t).val : ℝ) = if t = 3 then 0 else (t.val : ℝ)+1 := by
    fin_cases t <;> norm_num [clockStep, nextSetting]
  rw [← phase_add]
  let x := clockAngle j t - clockAngle (0 : Fin d) t +
    (layerAngle t r (r+j) - layerAngle (clockStep t) r (r+j))
  change phase x = _
  split
  next h =>
    have hj : ((r+j).val : ℝ) = (r.val : ℝ) + j.val := by
      rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.cast_add]
    have hx : x = 0 := by
      dsimp only [x, clockAngle, layerAngle]
      rw [hj, hnext]
      by_cases ht : t = 3
      · subst t
        norm_num
        ring
      · simp only [ht, ite_false, Fin.val_zero, Nat.cast_zero]
        ring
    rw [hx, phase_zero]
  next h =>
    have hj : ((r+j).val : ℝ) = (r.val : ℝ) + j.val - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub (by omega), Nat.cast_add]
    have hx : x = -(Real.pi / 2) + 2 * Real.pi * ((if t = 3 then 1 else 0 : ℤ) : ℝ) := by
      dsimp only [x, clockAngle, layerAngle]
      rw [hj, hnext]
      by_cases ht : t = 3
      · subst t
        norm_num
        field_simp
        ring
      · simp only [ht, ite_false, Fin.val_zero, Nat.cast_zero, Int.cast_zero]
        field_simp
        ring
    rw [hx, phase_add_integer_turn, ← phase_star]
    have hi : phase (Real.pi / 2) = Complex.I := by
      simp [phase]
    simp [hi]

omit [NeZero d] in
private theorem layer_sum (j : Fin d) :
    (∑ r : Fin d, if r.val < d-j.val then (1 : ℂ) else -Complex.I) =
      (d : ℂ) - (1 + Complex.I) * j.val := by
  let f (r : ℕ) := if r < d-j.val then (1 : ℂ) else -Complex.I
  rw [Fin.sum_univ_eq_sum_range f, ← Finset.sum_range_add_sum_Ico f
    (Nat.sub_le d j.val)]
  have h₁ : (∑ r ∈ Finset.range (d-j.val), f r) = ∑ _ ∈ Finset.range (d-j.val), (1 : ℂ) := by
    exact Finset.sum_congr rfl fun r hr => ite_eq_left (Finset.mem_range.mp hr)
  have h₂ : (∑ r ∈ Finset.Ico (d-j.val) d, f r) =
      ∑ _ ∈ Finset.Ico (d-j.val) d, -Complex.I := by
    exact Finset.sum_congr rfl fun r hr => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp hr).1)
  rw [h₁, h₂, Finset.sum_const, Finset.sum_const, Nat.card_Ico, Finset.card_range,
    Nat.sub_sub_self j.isLt.le, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub j.isLt.le]
  ring

theorem FourierPhaseForm.correlation {P : Strategy n d} (hp : FourierPhaseForm P)
    (hn : 0 < n) (j : Fin d) :
    normalizedCorrelation P 0 j = 1 - (1 + Complex.I) * (j.val : ℂ) / d := by
  obtain ⟨h, he, W, hw, _, hP⟩ := hp
  have ht (t : Fin 4) : outcomeTransform (P t) j.val =
      W * phaseShift h t j * Wᴴ := by
    rw [← phaseBlock_transform, outcomeTransform]
    simp only [hP, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hsum (t : Fin 4) :
      phase (clockAngle j t - clockAngle (0 : Fin d) t) *
        (outcomeTransform (P t) ((j.val : ℝ) - (0 : Fin d).val) *
          outcomeTransform (P (clockStep t)) (((0 : Fin d).val : ℝ) - j.val)).trace =
      (h : ℂ) * ((d : ℂ) - (1 + Complex.I) * j.val) := by
    rw [Fin.val_zero, Nat.cast_zero, sub_zero, zero_sub, outcomeTransform_neg,
      ht, ht, phaseShift_trace W hw]
    simp only [Finset.mul_sum, wrap_phase]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum, layer_sum]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [normalizedCorrelation, FourierTransport_overlap]
  simp only [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_ofNat]
  field_simp
  rw [he, Nat.cast_mul]
  ring

theorem opposite_val {j : Fin d} (hj : j ≠ 0) : (-j).val = d-j.val := by
  have h : j.val ≠ 0 := fun h => hj (Fin.ext h)
  rw [← zero_sub, Fin.val_sub, Fin.val_zero, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]

/-- A common unitary image of the direct sum in (4) attains (2). -/
theorem bellValue_of_fourierPhaseForm {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    {P : Strategy n d} (hp : FourierPhaseForm P) : bellValue P = fourierValue d := by
  let _ : NeZero d := ⟨by omega⟩
  let f (m : ℕ) := if m = 0 then (0 : ℝ) else
    ((d : ℝ) - m) / Real.cos (Real.pi * m / (2 * d))
  let g (j : Fin d) := f j.val
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hscore (j : Fin d) :
      secantScore j (normalizedCorrelation P 0 j) = (g j + g (-j)) / d := by
    by_cases hj : j = 0
    · simp [hj, secantScore, g, f]
    have h₁ : j.val ≠ 0 := fun h => hj (Fin.ext h)
    have h₂ : d - j.val ≠ 0 := by omega
    have ha : Real.pi * ((d : ℝ) - j.val) / (2 * d) = Real.pi / 2 - frequencyAngle j := by
      unfold frequencyAngle
      field_simp
    rw [hp.correlation hn j]
    simp only [secantScore, hj, ite_false, g, f, opposite_val hj, h₁, h₂,
      Nat.cast_sub j.isLt.le, ha, Real.cos_pi_div_two_sub]
    rw [show (d : ℂ) = ((d : ℝ) : ℂ) by simp, div_eq_mul_inv _ ((_ : ℝ) : ℂ),
      ← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, frequencyAngle]
    field_simp
    ring
  have hg : (∑ j : Fin d, g j) =
      ∑ m ∈ Finset.Ico 1 d, ((d : ℝ)-m) / Real.cos (Real.pi * m / (2*d)) := by
    rw [show (∑ j : Fin d, g j) = ∑ j ∈ Finset.range d, f j from
      Fin.sum_univ_eq_sum_range f d, ← Finset.sum_range_add_sum_Ico f (by omega : 1 ≤ d)]
    have h0 : (∑ k ∈ Finset.range 1, f k) = 0 := by simp [f]
    rw [h0, zero_add]
    apply Finset.sum_congr rfl
    intro m hm
    exact ite_eq_right (Nat.ne_of_gt (Finset.mem_Ico.mp hm).1)
  have hneg : (∑ j : Fin d, g (-j)) = ∑ j : Fin d, g j := Equiv.sum_comp (Equiv.neg _) g
  rw [bellValue_secantScore hn hd, fourierValue]
  simp only [hscore]
  rw [← Finset.sum_div, Finset.sum_add_distrib, hneg, ← hg, div_eq_mul_inv (4 : ℝ), mul_inv]
  ring

end Vienna27B
