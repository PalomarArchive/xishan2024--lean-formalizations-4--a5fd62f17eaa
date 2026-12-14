module

public import Vienna15.TraceWitness
public import Vienna15.TraceRepresentation
public import Vienna15.CompactWitness
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

noncomputable section

open scoped BigOperators Matrix
open Matrix

namespace Vienna15

theorem pureProductProjector_conjTranspose {m n : ℕ}
    (a : Fin m → ℂ) (b : Fin n → ℂ) :
    (pureProductProjector a b)ᴴ = pureProductProjector a b := by
  ext i j
  simp [Matrix.conjTranspose_apply, pureProductProjector, mul_comm]

theorem pureProductProjector_trace_one {m n : ℕ}
    (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : IsUnitVector a) (hb : IsUnitVector b) :
    Matrix.trace (pureProductProjector a b) = 1 := by
  unfold IsUnitVector at ha hb
  rw [pureProductProjector_eq_vecMulVec, trace_vecMulVec]
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    productVector, Complex.normSq_mul]
  rw [← Complex.ofReal_sum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, hb, mul_one, ha, Complex.ofReal_one]

theorem orbit_trace_one {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum)
    (U : Matrix.unitaryGroup (LocalPair m n) ℂ) :
    let u : PairOperator m n := U
    Matrix.trace (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ) = 1 := by
  dsimp only
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  change Matrix.trace (((star U : Matrix.unitaryGroup (LocalPair m n) ℂ) :
    PairOperator m n) * (U : PairOperator m n) *
      Matrix.diagonal (fun i => (spectrum i : ℂ))) = 1
  rw [Unitary.coe_star, Unitary.coe_star_mul_self, one_mul, Matrix.trace_diagonal, ← Complex.ofReal_sum, hs.2]
  rfl

/-- Shifting a witness by a real scalar identity shifts every normalized expectation
by that scalar, leaving the strict gap unchanged. -/
theorem traceFunctional_shift {m n : ℕ} (H X : PairOperator m n) (s : ℝ)
    (hX : Matrix.trace X = 1) :
    traceFunctional (H + s • (1 : PairOperator m n)) X = traceFunctional H X + s := by
  simp only [traceFunctional_apply, Matrix.add_mul, Matrix.smul_mul, one_mul,
    Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re, hX, Complex.one_re,
    smul_eq_mul, mul_one]

theorem orbit_conjTranspose {m n : ℕ} (spectrum : LocalPair m n → ℝ)
    (U : Matrix.unitaryGroup (LocalPair m n) ℂ) :
    let u : PairOperator m n := U
    let X := u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ
    Xᴴ = X := by
  dsimp only
  have hd : star (fun i : LocalPair m n => (spectrum i : ℂ)) = fun i => (spectrum i : ℂ) := by
    funext i
    change star (spectrum i : ℂ) = _
    simp
  simp [conjTranspose_mul, Matrix.mul_assoc, hd]

/-- An entangled point on the orbit has a strict Hermitian matrix separator from
the product projectors; conversely such a separator refutes absolute separability. -/
theorem not_absolutelySeparable_iff_hermitian_trace_witness {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) :
    (¬ AbsolutelySeparable spectrum) ↔
      ∃ (U : Matrix.unitaryGroup (LocalPair m n) ℂ) (H : PairOperator m n) (c : ℝ),
        Hᴴ = H ∧
        (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
          traceFunctional H (pureProductProjector a b) < c) ∧
        (let u : PairOperator m n := U
         c < traceFunctional H (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ)) := by
  constructor
  · intro h
    obtain ⟨U,f,c,hp,hu⟩ := strict_support_witness_of_not_absolutelySeparable spectrum h
    obtain ⟨H,hH,hval⟩ := linear_eq_hermitian_trace_on_hermitians f.toLinearMap
    refine ⟨U,H,c,hH,?_,?_⟩
    · intro a b ha hb
      rw [← hval _ (pureProductProjector_conjTranspose a b)]
      exact hp a b ha hb
    · dsimp only at hu ⊢
      rw [← hval _ (orbit_conjTranspose spectrum U)]
      exact hu
  · rintro ⟨U,H,c,_,hp,hu⟩
    exact not_absolutelySeparable_of_strict_support_witness spectrum U (traceFunctional H) c
      (fun a b ha hb => (hp a b ha hb).le) hu

end Vienna15
