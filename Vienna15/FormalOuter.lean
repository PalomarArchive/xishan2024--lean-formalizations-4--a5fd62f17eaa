module

public import Vienna15.OuterMatrix

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15

abbrev ParameterRing (m n : ℕ) := Polynomial (Polynomial (LambdaRing m n))
abbrev OuterRing (m n : ℕ) (R : Type) [CommRing R] := MvPolynomial (WitnessCoordinate m n) R

variable {m n : ℕ}

def parameters (s : LocalPair m n → ℝ) (ε η : ℝ) : ParameterRing m n →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom (evalLambda s) η) ε

def includeSpectrum (m n : ℕ) : LambdaRing m n →+* ParameterRing m n :=
  Polynomial.C.comp Polynomial.C

def etaParameter (m n : ℕ) : ParameterRing m n := Polynomial.C Polynomial.X

section OverRing
variable {R : Type} [CommRing R] (f : LambdaRing m n →+* R) (e t : R)

def formalWitnessMap : EpsilonRing m n →+* OuterRing m n R :=
  Polynomial.eval₂RingHom (MvPolynomial.map f) (C e)

def formalW : OuterRing m n R :=
  MvPolynomial.map f (rationalBall m n)

def formalP :
    Matrix (OuterWeightIndex m n) (OuterWeightIndex m n) (OuterRing m n R) :=
  tensorWeight (formalW f) ((formalH m n).map (formalWitnessMap f e)) (innerT m n)

def formalD (g : GIndex m n) : OuterRing m n R :=
  formalW f * (MvPolynomial.map f (coefficientG m n g.1 g.2))^2

def formalOuterTail (g : GIndex m n) (i : WitnessCoordinate m n) : OuterRing m n R :=
  pderiv i (formalD f g)

def formalOuterBlock (g : GIndex m n) :
    Matrix (OuterBlockIndex m n) (OuterBlockIndex m n) R :=
  clearedHermite (outerQ m n) (formalOuterTail f g) t (outerB m n) (formalP f e)

def formalA :
    Matrix (OuterIndex m n) (OuterIndex m n) R :=
  blockDiagonal (fun g => formalOuterBlock f e t g)

theorem formalP_symm : (formalP f e).IsSymm :=
  tensorWeight_symm _ _ ((formalH_symm m n).map _) _

theorem formalA_symm : (formalA f e t).IsSymm :=
  symm_blockDiagonal _ fun _ => clearedHermite_symm _ _ _ _ _ (formalP_symm f e)

theorem formalW_degree : (formalW f).totalDegree ≤ 2 :=
  (degree_map_le f (rationalBall m n)).trans (rationalBall_degree m n)

theorem formalD_degree (g : GIndex m n) :
    (formalD f g).totalDegree ≤ 4 * innerD m n + 2 := by
  let G := MvPolynomial.map f (coefficientG m n g.1 g.2)
  have hg : G.totalDegree ≤ 2 * innerD m n :=
    (degree_map_le _ _).trans (coefficientG_degree m n _ _)
  have h := totalDegree_pow G 2
  have hw := formalW_degree f
  exact (totalDegree_mul (formalW f) (G^2)).trans (by omega)

theorem formalOuterTail_degree (g : GIndex m n) (i : WitnessCoordinate m n) :
    (formalOuterTail f g i).totalDegree < outerQ m n := by
  have h := formalD_degree f g
  unfold formalOuterTail outerQ
  exact (totalDegree_pderiv_le _ _).trans_lt (by omega)

theorem formalWitness_degree (i j : InnerIndex m n) :
    (formalWitnessMap f e (formalH m n i j)).totalDegree ≤ 2 * (innerL m n + 1) := by
  let p := formalH m n i j
  change (Polynomial.eval₂ (MvPolynomial.map f)
    (C e : OuterRing m n R) p).totalDegree ≤ _
  rw [Polynomial.eval₂_eq_sum_range]
  apply mvDegree_sum
  intro k _
  refine (totalDegree_mul _ _).trans ?_
  rw [← map_pow, totalDegree_C, add_zero]
  exact (degree_map_le _ _).trans ((formalH_degree i j).2 k)

theorem formalP_degree (i j : OuterWeightIndex m n) :
    (formalP f e i j).totalDegree ≤ 4 + 2 * innerD m n := by
  have h := tensorWeight_degree (formalW f) ((formalH m n).map (formalWitnessMap f e))
    (2 * (innerL m n + 1)) (formalW_degree f) (formalWitness_degree f e) (innerT m n) i j
  rw [← mul_assoc, mul_comm (innerT m n) 2, mul_assoc] at h
  exact h

end OverRing

end Vienna15
