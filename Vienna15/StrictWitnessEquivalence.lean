module

public import Vienna15.Polar
public import Vienna15.UnitBallWitness

@[expose] public section

noncomputable section

open scoped Matrix
open Matrix

namespace Vienna15

theorem trace_unitary_conjugate_pair {m n : ℕ}
    (U : Matrix.unitaryGroup (LocalPair m n) ℂ) (A B : PairOperator m n) :
    let u : PairOperator m n := U
    Matrix.trace ((u * A * uᴴ) * (u * B * uᴴ)) = Matrix.trace (A * B) := by
  let u : PairOperator m n := U
  have hU : uᴴ * u = 1 := Unitary.coe_star_mul_self U
  change Matrix.trace ((u * A * uᴴ) * (u * B * uᴴ)) = _
  have hmul : (u * A * uᴴ) * (u * B * uᴴ) = u * (A * B) * uᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc uᴴ u (B * uᴴ), hU, one_mul]
  rw [hmul, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]

/-- The strict-separation reduction holds for the exact open-ball
witness used by the subsequent Hermite forms. Repeated and zero eigenvalues
are allowed; the polar factorization is not assumed nonsingular. -/
theorem not_absolutelySeparable_iff_strict_unit_ball_witness {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum) :
    (¬ AbsolutelySeparable spectrum) ↔
      ∃ (Z : PairOperator m n) (c : ℝ), matrixMass Z < 1 ∧
        (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
          traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧
        c < spectralWitnessValue spectrum Z := by
  constructor
  · exact strict_unit_ball_witness_of_not_absolutelySeparable spectrum hs
  · rintro ⟨Z,c,_,hp,hz⟩
    obtain ⟨U,Y,hy,hZ⟩ := right_polar Z
    let u : PairOperator m n := U
    let Λ : PairOperator m n := diagonal (fun i => (spectrum i : ℂ))
    have hU : uᴴ * u = 1 := Unitary.coe_star_mul_self U
    have hZL : Z * Zᴴ = u * (Y * Y) * uᴴ := by
      rw [hZ, conjTranspose_mul, hy]
      simp only [Matrix.mul_assoc, u]
    have hZR : Zᴴ * Z = Y * Y := by
      rw [hZ, conjTranspose_mul, hy, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (uᴴ) u Y, hU, one_mul]
    refine not_absolutelySeparable_of_strict_support_witness spectrum U (traceFunctional (Z * Zᴴ)) c
      (fun a b ha hb => (hp a b ha hb).le) ?_
    change c < traceFunctional (Z * Zᴴ) (u * Λ * uᴴ)
    rw [traceFunctional_apply, hZL, trace_unitary_conjugate_pair U _ Λ, Matrix.trace_mul_comm]
    simpa only [spectralWitnessValue, hZR, Λ] using hz

end Vienna15
