module

public import Vienna15.FormalDegree
public import Vienna15.TensorSignature

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

abbrev GIndex (m n : ℕ) := Fin (innerT m n + 1) × Fin (innerD m n + 1)
def outerQ (m n : ℕ) := 4 * innerD m n + 3
def outerB (m n : ℕ) :=
  3 * ((outerQ m n - 1) * Fintype.card (WitnessCoordinate m n)) + 4 + 2 * innerD m n
abbrev OuterWeightIndex (m n : ℕ) := weightIndex (InnerIndex m n) (innerT m n)
abbrev OuterBlockIndex (m n : ℕ) :=
  (WitnessCoordinate m n → Fin (outerQ m n)) × OuterWeightIndex m n
abbrev RealWitnessPoly (m n : ℕ) := MvPolynomial (WitnessCoordinate m n) ℝ

variable {m n : ℕ} (s : LocalPair m n → ℝ)

def realG (i j : ℕ) : RealWitnessPoly m n :=
  MvPolynomial.map (evalLambda s) (coefficientG m n i j)

def outerObjective (g : GIndex m n) : RealWitnessPoly m n :=
  ballWeight m n * realG s g.1 g.2 ^ 2

theorem realG_degree (i j : ℕ) : (realG s i j).totalDegree ≤ 2 * innerD m n :=
  (degree_map_le _ _).trans (coefficientG_degree m n i j)

theorem outerObjective_degree (g : GIndex m n) :
    (outerObjective s g).totalDegree ≤ 4 * innerD m n + 2 := by
  unfold outerObjective
  refine (totalDegree_mul _ _).trans ?_
  have h := totalDegree_pow (realG s g.1 g.2) 2
  have := realG_degree s g.1 g.2
  have := ballWeight_degree m n
  omega

def outerTail (g : GIndex m n) (η : ℝ) (i : WitnessCoordinate m n) : RealWitnessPoly m n :=
  C η⁻¹ * pderiv i (outerObjective s g)

theorem outerTail_degree (g : GIndex m n) (η : ℝ) (i : WitnessCoordinate m n) :
    (outerTail s g η i).totalDegree < outerQ m n := by
  unfold outerTail outerQ
  refine (totalDegree_mul _ _).trans_lt ?_
  rw [totalDegree_C, zero_add]
  have := totalDegree_pderiv_le i (outerObjective s g)
  have := outerObjective_degree s g
  omega

abbrev OuterRoot (g : GIndex m n) (η : ℝ) :=
  StationaryPoint (outerQ m n) (outerTail s g η)

@[instance_reducible] def outerPointFintype (g : GIndex m n) (η : ℝ) :
    Fintype (OuterRoot s g η) :=
  stationaryFintype _ _ (outerTail_degree s g η)

def atEpsilon (ε : ℝ) : EpsilonRing m n →+* RealWitnessPoly m n :=
  Polynomial.eval₂RingHom (MvPolynomial.map (evalLambda s)) (C ε)

def witnessMatrix (ε : ℝ) : Matrix (InnerIndex m n) (InnerIndex m n) (RealWitnessPoly m n) :=
  (formalH m n).map (atEpsilon s ε)

def outerWeight (ε : ℝ) :
    Matrix (OuterWeightIndex m n) (OuterWeightIndex m n) (RealWitnessPoly m n) :=
  tensorWeight (ballWeight m n) (witnessMatrix s ε) (innerT m n)

theorem outerWeight_symm (ε : ℝ) : (outerWeight s ε).IsSymm :=
  tensorWeight_symm _ _ ((formalH_symm m n).map (atEpsilon s ε)) _

/-- A single summand of the outer Hermite matrix on the quotient for Gᵢⱼ. -/
def outerBlock (g : GIndex m n) (ε η : ℝ) :
    Matrix (OuterBlockIndex m n) (OuterBlockIndex m n) ℝ :=
  η ^ outerB m n • quotientHermite (outerQ m n) (outerTail s g η)
    (outerTail_degree s g η) (outerWeight s ε)

theorem outerBlock_symm (g : GIndex m n) (ε η : ℝ) : (outerBlock s g ε η).IsSymm := by
  apply Matrix.IsSymm.smul
  apply weightedHermite_isSymm
  exact (outerWeight_symm s ε).map _

theorem outerBlock_signature (g : GIndex m n) (ε η : ℝ) (hη : 0 < η) :
    letI := outerPointFintype s g η
    matrixSignature (outerBlock s g ε η) =
      ∑ x : OuterRoot s g η, matrixSignature ((outerWeight s ε).map (MvPolynomial.eval x.val)) := by
  let _ := outerPointFintype s g η
  rw [outerBlock, matrixSignature_scale _ (pow_pos hη _)]
  exact weightedHermite_sum_stationary_points (outerQ m n) (outerTail s g η)
    (outerTail_degree s g η) (stationaryBasis _ _ (outerTail_degree s g η)) (outerWeight s ε)

end Vienna15
