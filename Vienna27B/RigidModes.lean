module

public import Vienna27B.Attainment
public import Vienna27B.TraceCost

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

namespace Vienna27B

variable {d n : ℕ}

theorem outcomeTransform_zero (M : POVM n d) : outcomeTransform M 0 = 1 := by
  simp [outcomeTransform, phase_zero, M.complete]

theorem outcomeTransform_add (M : POVM n d) (hp : ∀ a, M.effect a * M.effect a = M.effect a)
    (x y : ℝ) : outcomeTransform M (x+y) = outcomeTransform M x * outcomeTransform M y := by
  unfold outcomeTransform
  rw [Matrix.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Matrix.mul_sum, sum_eq_single a]
  · rw [Matrix.smul_mul, Matrix.mul_smul, hp, smul_smul, ← phase_add]
    congr 2
    ring
  · intro b _ h
    rw [Matrix.smul_mul, Matrix.mul_smul, M.mul_eq_zero_of_ne hp (Ne.symm h), smul_zero, smul_zero]
  · simp

theorem outcomeTransform_period (M : POVM n d) (hd : 0 < d) :
    outcomeTransform M d = 1 := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [← M.complete]
  apply sum_congr rfl
  intro a _
  have he : -2 * Real.pi * (d : ℝ) * a.val / d = 2 * Real.pi * ((-(a.val : ℤ) : ℤ) : ℝ) := by
    push_cast
    field_simp
  rw [he, phase_integer_turn, one_smul]

/-- The j-th power of the phase-corrected measurement unitary. -/
def twistedMode (P : Strategy n d) (t : Fin 4) (j : ℕ) : Op n :=
  phase (Real.pi * t.val * j / (2*d)) • outcomeTransform (P t) j

def IsProjective (P : Strategy n d) : Prop :=
  ∀ t a, (P t).effect a * (P t).effect a = (P t).effect a

theorem twistedMode_zero (P : Strategy n d) (t : Fin 4) : twistedMode P t 0 = 1 := by
  simp [twistedMode, phase_zero, outcomeTransform_zero]

theorem twistedMode_end (P : Strategy n d) (hd : 0 < d) (t : Fin 4) :
    twistedMode P t d = (Complex.I ^ t.val) • (1 : Op n) := by
  have h : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hi : phase (Real.pi / 2) = Complex.I := by simp [phase]
  rw [twistedMode, outcomeTransform_period _ hd,
    show Real.pi * t.val * d / (2*d) = Real.pi / 2 * t.val by field_simp,
    phase_nat_mul, hi]

theorem IsProjective.twisted_add {P : Strategy n d} (hp : IsProjective P) (t : Fin 4) (j k : ℕ) :
    twistedMode P t (j+k) = twistedMode P t j * twistedMode P t k := by
  simp only [twistedMode, Nat.cast_add, outcomeTransform_add _ (hp t),
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← phase_add]
  congr 2
  ring

theorem IsProjective.twisted_unitary {P : Strategy n d} (hp : IsProjective P) (t : Fin 4) (j : ℕ) :
    twistedMode P t j * (twistedMode P t j)ᴴ = 1 ∧
      (twistedMode P t j)ᴴ * twistedMode P t j = 1 := by
  simp only [twistedMode, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← outcomeTransform_neg, ← outcomeTransform_add _ (hp t), add_neg_cancel,
    neg_add_cancel, outcomeTransform_zero, phase_unit, one_smul]
  rw [mul_comm, phase_unit, one_smul]
  exact ⟨trivial, rfl⟩

variable [NeZero d]

theorem twistedMode_edge (P : Strategy n d) (j : Fin d) (t : Fin 4) :
    twistedMode P t j.val * (twistedMode P (clockStep t) j.val)ᴴ =
      phase (clockAngle j t - clockAngle (0 : Fin d) t) •
        (outcomeTransform (P t) (j.val : ℝ) *
          (outcomeTransform (P (clockStep t)) j.val)ᴴ) := by
  simp only [twistedMode, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, phase_star, ← phase_add]
  congr 2
  fin_cases t <;> norm_num [clockAngle, clockStep, nextSetting] <;> ring

theorem twistedMode_trace (P : Strategy n d) (j : Fin d) :
    ((FourierTransport P 0)ᴴ * FourierTransport P j).trace =
      ∑ t : Fin 4, (twistedMode P t j.val * (twistedMode P (clockStep t) j.val)ᴴ).trace := by
  rw [FourierTransport_overlap]
  simp only [twistedMode_edge, trace_smul, smul_eq_mul, Fin.val_zero, Nat.cast_zero, sub_zero,
    zero_sub, outcomeTransform_neg]

omit [NeZero d] in
private theorem zero_square (A : Op n) (h : (A * Aᴴ).trace.re = 0) : A = 0 := by
  apply trace_mul_conjTranspose_self_eq_zero_iff.mp
  exact Complex.ext h (posSemidef_self_mul_conjTranspose A).trace_nonneg.2.symm

omit [NeZero d] in
private theorem mode_identity (A B C D : Op n)
    (ha : A * Aᴴ = 1) (hb : B * Bᴴ = 1) (hc : C * Cᴴ = 1) (hd : D * Dᴴ = 1) :
    let Y := (B + D) - (A + C)
    let Z := (B - D) - Complex.I • (A - C)
    let s := (A * Bᴴ).trace + (B * Cᴴ).trace + (C * Dᴴ).trace + (D * Aᴴ).trace
    (Y * Yᴴ).trace.re + (Z * Zᴴ).trace.re = 2 * (4 * n - s.re + s.im) := by
  have tr (M N : Op n) : (N * Mᴴ).trace = star (M * Nᴴ).trace := by
    rw [← trace_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose]
  dsimp only
  simp only [conjTranspose_sub, conjTranspose_add, conjTranspose_smul, sub_mul, mul_sub,
    add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_sub, trace_smul,
    smul_eq_mul, ha, hb, hc, hd, trace_one, Fintype.card_fin, tr A B, tr B C, tr C D,
    tr D A, tr A C, tr B D, Complex.star_def, Complex.conj_I, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im, Complex.natCast_re, Complex.natCast_im]
  ring

theorem IsProjective.mode_relations {P : Strategy n d} (hp : IsProjective P) (hn : 0 < n)
    (j : Fin d) (hz : correlationCost P 0 j = 0) :
    let X (t : Fin 4) := twistedMode P t j.val
    X 1 + X 3 = X 0 + X 2 ∧ X 1 - X 3 = Complex.I • (X 0 - X 2) := by
  let X (t : Fin 4) := twistedMode P t j.val
  have hx (t) : X t * (X t)ᴴ = 1 := (hp.twisted_unitary t j.val).1
  have h := mode_identity (X 0) (X 1) (X 2) (X 3) (hx 0) (hx 1) (hx 2) (hx 3)
  let Y := (X 1 + X 3) - (X 0 + X 2)
  let Z := (X 1 - X 3) - Complex.I • (X 0 - X 2)
  let s := (X 0 * (X 1)ᴴ).trace + (X 1 * (X 2)ᴴ).trace +
    (X 2 * (X 3)ᴴ).trace + (X 3 * (X 0)ᴴ).trace
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 4 * (n : ℝ) - s.re + s.im = 0 := by
    rw [correlationCost, normalizedCorrelation, twistedMode_trace, Fin.sum_univ_four] at hz
    change (1 - (s / (4*n)).re + (s / (4*n)).im) / 2 = 0 at hz
    rw [show (4*n : ℂ) = ((4*n : ℝ) : ℂ) by simp, div_eq_mul_inv s, ← Complex.ofReal_inv] at hz
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at hz
    field_simp at hz
    linarith
  change (Y * Yᴴ).trace.re + (Z * Zᴴ).trace.re = 2 * (4*n - s.re + s.im) at h
  rw [hs, mul_zero] at h
  have hy : 0 ≤ (Y * Yᴴ).trace.re := (posSemidef_self_mul_conjTranspose Y).trace_nonneg.1
  have hz' : 0 ≤ (Z * Zᴴ).trace.re := (posSemidef_self_mul_conjTranspose Z).trace_nonneg.1
  exact ⟨sub_eq_zero.mp (zero_square Y (by linarith)), sub_eq_zero.mp (zero_square Z (by linarith))⟩

/-- The projection and zero-cost equations used in the equality argument. -/
structure ZeroCost (P : Strategy n d) : Prop where
  projective : IsProjective P
  vanish : ∀ j : Fin d, j ≠ 0 → correlationCost P 0 j = 0

omit [NeZero d] in
def modePart (P : Strategy n d) (j : ℕ) : Op n :=
  (1/2 : ℂ) • (twistedMode P 0 j - twistedMode P 2 j)

theorem ZeroCost.interpolate {P : Strategy n d} (hp : ZeroCost P) (hn : 0 < n)
    (t : Fin 4) (j : ℕ) (hj : j ≤ d) :
    twistedMode P t j = twistedMode P 0 j + (Complex.I ^ t.val - 1) • modePart P j := by
  by_cases h₀ : j = 0
  · simp [h₀, modePart, twistedMode_zero]
  rcases hj.eq_or_lt with hj|hj
  · subst j
    simp only [modePart, twistedMode_end _ (NeZero.pos d), Fin.val_zero, pow_zero, one_smul,
      show (2 : Fin 4).val = 2 by rfl, Complex.I_sq]
    module
  let k : Fin d := ⟨j,hj⟩
  have hk : k ≠ 0 := fun h => h₀ (congrArg Fin.val h)
  obtain ⟨he,ho⟩ := hp.projective.mode_relations hn k (hp.vanish k hk)
  change twistedMode P 1 j + twistedMode P 3 j = twistedMode P 0 j + twistedMode P 2 j at he
  change twistedMode P 1 j - twistedMode P 3 j =
    Complex.I • (twistedMode P 0 j - twistedMode P 2 j) at ho
  have h3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  unfold modePart
  fin_cases t
  · simp
  · change twistedMode P 1 j = _ + (Complex.I ^ 1 - 1) • _
    rw [pow_one]
    calc
      _ = (1/2 : ℂ) • ((twistedMode P 1 j + twistedMode P 3 j) +
          (twistedMode P 1 j - twistedMode P 3 j)) := by module
      _ = _ := by rw [he, ho]; module
  · change twistedMode P 2 j = _ + (Complex.I ^ 2 - 1) • _
    rw [Complex.I_sq]
    module
  · change twistedMode P 3 j = _ + (Complex.I ^ 3 - 1) • _
    rw [h3]
    calc
      _ = (1/2 : ℂ) • ((twistedMode P 1 j + twistedMode P 3 j) -
          (twistedMode P 1 j - twistedMode P 3 j)) := by module
      _ = _ := by rw [he, ho]; module

end Vienna27B
