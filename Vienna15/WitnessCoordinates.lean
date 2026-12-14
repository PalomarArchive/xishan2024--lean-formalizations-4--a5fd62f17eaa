module

public import Vienna15.CoordinatePolynomial

@[expose] public section

noncomputable section
open Matrix MvPolynomial Set
open scoped Matrix.Norms.Elementwise
namespace Vienna15

variable {m n : ℕ}

/-- Real and imaginary coordinates of a square witness. -/
abbrev WitnessCoordinate (m n : ℕ) := LocalPair m n × LocalPair m n × Bool

def witnessVariables (m n : ℕ) : PolynomialOperator (WitnessCoordinate m n) m n :=
  fun i j => complexCoordinate (i,j,false) (i,j,true)

def unpackWitness (z : WitnessCoordinate m n → ℝ) : PairOperator m n :=
  (witnessVariables m n).map (evalComplexAtReal z)

def packWitness (Z : PairOperator m n) : WitnessCoordinate m n → ℝ :=
  fun (i,j,t) => if t then (Z i j).im else (Z i j).re

theorem unpackWitness_apply (z : WitnessCoordinate m n → ℝ) (i j : LocalPair m n) :
    unpackWitness z i j = (z (i,j,false) : ℂ) + Complex.I * (z (i,j,true) : ℂ) := by
  exact eval_complexCoordinate z _ _

@[simp] theorem unpack_packWitness (Z : PairOperator m n) :
    unpackWitness (packWitness Z) = Z := by
  ext i j
  simpa [unpackWitness_apply, packWitness, mul_comm] using Complex.re_add_im (Z i j)

theorem continuous_unpackWitness (m n : ℕ) :
    Continuous (unpackWitness : (WitnessCoordinate m n → ℝ) → PairOperator m n) := by
  have he : (unpackWitness : (WitnessCoordinate m n → ℝ) → PairOperator m n) =
      fun z i j => (z (i,j,false) : ℂ) + Complex.I * (z (i,j,true) : ℂ) :=
    funext fun z => Matrix.ext fun i j => unpackWitness_apply z i j
  rw [he]
  fun_prop

def ballWeight (m n : ℕ) : MvPolynomial (WitnessCoordinate m n) ℝ :=
  witnessBallPolynomial (witnessVariables m n)

theorem ballWeight_degree (m n : ℕ) : (ballWeight m n).totalDegree ≤ 2 :=
  degree_witnessBallPolynomial _ (fun _ _ => degree_complexCoordinate _ _)

theorem eval_ballWeight (z : WitnessCoordinate m n → ℝ) :
    MvPolynomial.eval z (ballWeight m n) = 1 - matrixMass (unpackWitness z) :=
  eval_witnessBallPolynomial _ _

theorem witness_mass_coordinates (z : WitnessCoordinate m n → ℝ) :
    matrixMass (unpackWitness z) = ∑ i, z i ^ 2 := by
  simp only [matrixMass, unpackWitness_apply, Fintype.sum_prod_type, Fintype.sum_bool]
  simp [Complex.normSq_apply, pow_two, add_comm]

def productGap (s : LocalPair m n → ℝ) (Z : PairOperator m n) : Prop :=
  ∃ c : ℝ, (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
    traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧ c < spectralWitnessValue s Z

def omegaSet (s : LocalPair m n → ℝ) : Set (WitnessCoordinate m n → ℝ) :=
  {z | matrixMass (unpackWitness z) < 1 ∧ productGap s (unpackWitness z)}

theorem isOpen_omegaSet (s : LocalPair m n → ℝ) : IsOpen (omegaSet s) :=
  (isOpen_strict_unit_ball_witnesses s).preimage (continuous_unpackWitness m n)

theorem not_absolutelySeparable_iff_omega (s : LocalPair m n → ℝ)
    (hs : ProbabilitySpectrum s) : ¬ AbsolutelySeparable s ↔ (omegaSet s).Nonempty := by
  rw [not_absolutelySeparable_iff_nonempty_open_witnesses s hs]
  constructor
  · rintro ⟨Z,hZ⟩
    refine ⟨packWitness Z, ?_⟩
    simp only [omegaSet, mem_ofPred_eq, unpack_packWitness]
    exact hZ
  · rintro ⟨z,hz⟩
    exact ⟨_,hz⟩

theorem packed_product_sq (a : Fin m → ℂ) (b : Fin n → ℂ)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    ∑ i, packProductCoordinates a b i ^ 2 = 2 := by
  have h (z : ℂ) : z.im ^ 2 + z.re ^ 2 = Complex.normSq z := by
    simp [Complex.normSq_apply, pow_two, add_comm]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_bool, packProductCoordinates, Sum.elim_inl, Sum.elim_inr,
    Bool.false_eq_true, ite_false, ite_true, h]
  unfold IsUnitVector at ha hb
  linarith

theorem packed_product_sixth (a : Fin m → ℂ) (b : Fin n → ℂ)
    (ha : IsUnitVector a) (hb : IsUnitVector b) :
    ∑ i, packProductCoordinates a b i ^ 6 ≤ 2 := by
  have h {k : ℕ} (v : Fin k → ℂ) (hv : IsUnitVector v) (i : Fin k) (t : Bool) :
      (if t then (v i).im else (v i).re) ^ 2 ≤ 1 := by
    have hh := Finset.single_le_sum (f := fun j => Complex.normSq (v j))
      (fun j _ => Complex.normSq_nonneg (v j)) (Finset.mem_univ i)
    rw [show ∑ j, Complex.normSq (v j) = 1 from hv, Complex.normSq_apply] at hh
    cases t <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
      nlinarith [sq_nonneg (v i).im, sq_nonneg (v i).re]
  rw [← packed_product_sq a b ha hb]
  apply Finset.sum_le_sum
  intro i _
  have hi : packProductCoordinates a b i ^ 2 ≤ 1 := by
    rcases i with ⟨i|i,t⟩
    · exact h a ha i t
    · exact h b hb i t
  rw [show 6 = 2 * 3 from rfl, pow_mul]
  exact pow_le_of_le_one (sq_nonneg _) hi (by decide)

end Vienna15
