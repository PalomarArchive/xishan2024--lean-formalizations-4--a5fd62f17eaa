module

public import Vienna27B.LayerBasis
public import Vienna27B.GapFunctional
public import Vienna27B.Challenge

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

namespace Vienna27B

variable {n d h : ℕ} [NeZero d] {P : Strategy n d} {C : Matrix (Fin n) (Fin h) ℂ}

theorem IsProjective.shift_layer (hp : IsProjective P) (C : Matrix (Fin n) (Fin h) ℂ)
    (r j : Fin d) :
    twistedMode P 0 j.val * layer P C (r+j).rev.val = layer P C r.rev.val := by
  rw [layer, layer, ← Matrix.mul_assoc, ← hp.twisted_add]
  by_cases h : r.val+j.val < d
  · have he : j.val+(r+j).rev.val = r.rev.val := by
      rw [Fin.val_rev, Fin.val_rev, Fin.val_add, Nat.mod_eq_of_lt h]
      omega
    rw [he]
  · have he : j.val+(r+j).rev.val = r.rev.val + d := by
      rw [Fin.val_rev, Fin.val_rev, Fin.val_add, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [he, hp.twisted_add, twistedMode_end P (NeZero.pos d), Fin.val_zero, pow_zero,
      one_smul, Matrix.mul_one]

private theorem phase_shift_wrap (t : Fin 4) (r j : Fin d) :
    phase (Real.pi * t.val * j.val / (2*d)) * phase (layerAngle t r (r+j)) =
      if r.rev.val < j.val then Complex.I ^ t.val else 1 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  rw [← phase_add, Fin.val_rev, layerAngle]
  split
  next h =>
    have hr : ((r+j).val : ℝ) = (r.val : ℝ) + j.val - d := by
      rw [Fin.val_add, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.cast_sub (by omega), Nat.cast_add]
    have hi : phase (Real.pi/2) = Complex.I := by simp [phase]
    rw [hr, ← hi, ← phase_nat_mul]
    congr 1
    field_simp
    ring
  next h =>
    rw [Fin.val_add, Nat.mod_eq_of_lt (by omega), Nat.cast_add, ← phase_zero]
    congr 1
    ring

theorem ZeroCost.twisted_layer (hp : ZeroCost P) (hn : 0 < n)
    (hc : C * Cᴴ = layerProjection P 1) (hw : (layerBasis P C)ᴴ * layerBasis P C = 1)
    (t : Fin 4) (r j : Fin d) :
    twistedMode P t j.val * layer P C (r+j).rev.val =
      (phase (Real.pi * t.val * j.val / (2*d)) * phase (layerAngle t r (r+j))) •
        layer P C r.rev.val := by
  have hB : modePart P j.val = layerProjection P j.val * twistedMode P 0 j.val := by
    rw [layerProjection, Matrix.mul_assoc, (hp.projective.twisted_unitary 0 _).2, Matrix.mul_one]
  rw [hp.interpolate hn t _ j.isLt.le, hB, Matrix.add_mul, Matrix.smul_mul,
      Matrix.mul_assoc (layerProjection _ _), hp.projective.shift_layer,
      hp.layer_action hn hc hw _ _ j.isLt.le r.rev.isLt, phase_shift_wrap]
  split
  · module
  · simp

theorem ZeroCost.intertwine (hp : ZeroCost P) (hn : 0 < n)
    (hc : C * Cᴴ = layerProjection P 1) (hw : (layerBasis P C)ᴴ * layerBasis P C = 1)
    (t : Fin 4) (j : Fin d) :
    outcomeTransform (P t) j.val * layerBasis P C = layerBasis P C * phaseShift h t j := by
  ext x ⟨s,b⟩ : 1
  obtain ⟨r,rfl⟩ := (Equiv.addRight j).surjective s
  change _ = (layerBasis P C * phaseShift h t j) x (r+j,b)
  have he := congrArg (fun M => M x b) (hp.twisted_layer hn hc hw t r j)
  simp only [twistedMode, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc (G := ℂ)] at he
  apply mul_left_cancel₀ (Complex.exp_ne_zero
    (((Real.pi * t.val * j.val / (2*d) : ℝ) : ℂ) * Complex.I))
  change phase _ * (outcomeTransform (P t) j.val * layer P C (r+j).rev.val) x b =
    phase _ * (layerBasis P C * phaseShift h t j) x (r+j,b)
  rw [he, Matrix.mul_apply, sum_eq_single (r,b)]
  · simp [phaseShift, layerBasis, mul_comm]
  · rintro ⟨u,c⟩ _ hu
    have hne : (r+j,b) ≠ (u+j,c) := by
      intro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      exact hu (Prod.ext (add_right_cancel h₁).symm h₂.symm)
    simp only [phaseShift, hne, ite_false, mul_zero]
  · simp

theorem matrix_fourier_ext (F G : Fin d → Op n)
    (h : ∀ j : Fin d, (∑ a, phase (-2 * Real.pi * j.val * a.val / d) • F a) =
      ∑ a, phase (-2 * Real.pi * j.val * a.val / d) • G a) (a : Fin d) : F a = G a := by
  ext x y : 1
  have he (H : Fin d → Op n) (j : Fin d) :
      finiteFourier (fun b => H b x y) j =
        (∑ b, phase (-2 * Real.pi * j.val * b.val / d) • H b) x y := by
    rw [Matrix.sum_apply]
    apply sum_congr rfl
    intro b _
    rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    congr 2
    ring
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  apply mul_left_cancel₀ hd
  rw [← finiteFourier_inversion (fun b => F b x y) a, ← finiteFourier_inversion (fun b => G b x y) a]
  simp only [he, h]

theorem ZeroCost.fourierPhaseForm (hp : ZeroCost P) (hn : 0 < n) : FourierPhaseForm P := by
  obtain ⟨h,C,hc,he,hw,hw'⟩ := hp.exists_layerBasis hn
  refine ⟨h,he,layerBasis P C,hw,hw',?_⟩
  intro t a
  apply matrix_fourier_ext (P t).effect (fun b => layerBasis P C * phaseBlock h t b * (layerBasis P C)ᴴ) _ a
  intro j
  have H := congrArg (fun M => M * (layerBasis P C)ᴴ) (hp.intertwine hn hc hw t j)
  simp only [Matrix.mul_assoc (outcomeTransform _ _), hw', Matrix.mul_one,
    ← phaseBlock_transform, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul] at H
  exact H

/-- Vanishing of the increasing-pair costs characterizes the common unitary form. -/
theorem fourierPhaseForm_iff_zero_cost {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (P : Strategy n d) :
    FourierPhaseForm P ↔ ∀ i j : Fin d, i < j → correlationCost P i j = 0 := by
  let _ : NeZero d := ⟨by omega⟩
  constructor
  · intro hp i j hij
    rw [correlationCost, normalizedCorrelation_sub hd P hij.le, hp.correlation hn,
      show (d : ℂ) = ((d : ℝ) : ℂ) by simp,
      div_eq_mul_inv _ ((_ : ℝ) : ℂ), ← Complex.ofReal_inv]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.add_re, Complex.add_im, Complex.natCast_re, Complex.natCast_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · intro hz
    have hs := correlationCost_pair_sum_ge hn P
    have he (i j : Fin d) : (if i < j then correlationCost P i j else 0) = 0 := by
      split
      next h => exact hz i j h
      next => rfl
    simp only [he, sum_const_zero] at hs
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hd' : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    rw [div_le_iff₀ (by positivity), zero_mul] at hs
    have ht : nonprojectivity P = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hs (by positivity)) (nonprojectivity_nonneg P)
    have hp : ZeroCost P := ⟨projective_of_nonprojectivity_eq_zero P ht,
      fun j hj => hz 0 j (Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))⟩
    exact hp.fourierPhaseForm hn

theorem fourierPhaseForm_of_uniform_equality {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d)
    (P : Strategy n d)
    (hUniform : (1 / (8 * (d : ℝ)^2 * (d + 1))) *
        (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
        scaledBellGap P)
    (hEq : bellValue P = fourierValue d) : FourierPhaseForm P := by
  let _ : NeZero d := ⟨by omega⟩
  have hp := (projective_common_support_of_uniform_equality hn hd P hUniform hEq).1
  have hz : ZeroCost P := ⟨hp, fun j hj =>
    correlationCost_zero_of_uniform_equality hn hd P hUniform hEq 0 j (by
      exact Nat.pos_of_ne_zero (fun h => hj (Fin.ext h)))⟩
  exact hz.fourierPhaseForm hn

/-- Reduction of both clauses of Theorem 1 to (6). -/
theorem theoremOne_of_uniform_cost
    (h : ∀ {n d : ℕ}, 0 < n → 2 ≤ d → ∀ P : Strategy n d,
      (1 / (8 * (d : ℝ)^2 * (d + 1))) *
        (∑ j : Fin d, ∑ k : Fin d, if j < k then correlationCost P j k else 0) ≤
        scaledBellGap P) : TheoremOne := by
  intro n d hn hd P
  exact ⟨deficit_of_uniform_cost hn hd P (h hn hd P),
    fourierPhaseForm_of_uniform_equality hn hd P (h hn hd P),
    bellValue_of_fourierPhaseForm hn hd⟩

end Vienna27B
