module

public import Vienna15.FormalOuter

@[expose] public section

noncomputable section
open Matrix MvPolynomial
open scoped Classical
namespace Vienna15
variable {m n : ℕ} {R : Type} [CommRing R]
  (f : LambdaRing m n →+* R) (e t : R) (φ : R →+* ℝ) (s : LocalPair m n → ℝ)
  (hf : φ.comp f = evalLambda s)

include hf in
theorem map_formalW : MvPolynomial.map φ (formalW f) = ballWeight m n := by
  rw [formalW, MvPolynomial.map_map, hf]
  apply MvPolynomial.funext
  intro z
  rw [MvPolynomial.eval_map, eval_ballWeight]
  exact eval_rationalBall s z

include hf in
theorem map_formalD (g : GIndex m n) :
    MvPolynomial.map φ (formalD f g) = outerObjective s g := by
  rw [formalD, map_mul, map_pow, map_formalW f φ s hf, MvPolynomial.map_map, hf]
  rfl

include hf in
theorem map_formalOuterTail (g : GIndex m n) :
    specializedTail (formalOuterTail f g) t φ = outerTail s g (φ t) := by
  funext i
  rw [specializedTail, formalOuterTail, ← pderiv_map, map_formalD f φ s hf]
  rfl

include hf in
theorem map_formalWitnessMap :
    (MvPolynomial.map φ).comp (formalWitnessMap f e) = atEpsilon s (φ e) := by
  apply Polynomial.ringHom_ext
  · intro p
    rw [RingHom.comp_apply, show formalWitnessMap f e (Polynomial.C p) =
      MvPolynomial.map f p from Polynomial.eval₂_C _ _, MvPolynomial.map_map, hf]
    exact (Polynomial.eval₂_C _ _).symm
  · rw [RingHom.comp_apply, show formalWitnessMap f e Polynomial.X = C e from
      Polynomial.eval₂_X _ _, MvPolynomial.map_C]
    exact (Polynomial.eval₂_X _ _).symm

include hf in
theorem map_formalP : (formalP f e).map (MvPolynomial.map φ) = outerWeight s (φ e) := by
  rw [formalP, map_tensorWeight, map_formalW f φ s hf, Matrix.map_map, outerWeight, witnessMatrix]
  have he : ⇑(MvPolynomial.map φ) ∘ ⇑(formalWitnessMap f e) = ⇑(atEpsilon s (φ e)) :=
    congrArg DFunLike.coe (map_formalWitnessMap f e φ s hf)
  rw [he]

include hf in
theorem map_formalOuterBlock (ht : φ t ≠ 0) (g : GIndex m n) :
    (formalOuterBlock f e t g).map φ = outerBlock s g (φ e) (φ t) := by
  have h (i j : OuterWeightIndex m n) :
      3 * ((outerQ m n - 1) * Fintype.card (WitnessCoordinate m n)) +
        (formalP f e i j).totalDegree < outerQ m n + outerB m n * 1 := by
    have hd := formalP_degree f e i j
    have hq : 0 < outerQ m n := by unfold outerQ; omega
    unfold outerB
    rw [mul_one]
    omega
  exact eval_cleared_as _ _ t _ φ (formalOuterTail_degree f g) ht 1
    (fun i => formalOuterTail_degree f g i) _ h _ (outerTail_degree s g (φ t)) _ _ rfl
    (map_formalOuterTail f t φ s hf g) (map_formalP f e φ s hf)

include hf in
theorem map_formalA (ht : φ t ≠ 0) :
    (formalA f e t).map φ = outerMatrix s (φ e) (φ t) := by
  rw [formalA, blockDiagonal_map _ _ (map_zero φ), outerMatrix]
  exact congrArg blockDiagonal (funext (map_formalOuterBlock f e t φ s hf ht))

def rationalA (m n : ℕ) : Matrix (OuterIndex m n) (OuterIndex m n) (ParameterRing m n) :=
  formalA (R := ParameterRing m n) (includeSpectrum m n) Polynomial.X (etaParameter m n)

@[simp] theorem parameters_X (ε η : ℝ) : parameters s ε η Polynomial.X = ε :=
  Polynomial.eval₂_X _ _

@[simp] theorem parameters_eta (ε η : ℝ) : parameters s ε η (etaParameter m n) = η :=
  (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_X _ _)

theorem parameters_inclusion (ε η : ℝ) :
    (parameters s ε η).comp (includeSpectrum m n) = evalLambda s := by
  apply RingHom.ext
  intro p
  exact (Polynomial.eval₂_C _ _).trans (Polynomial.eval₂_C _ _)

theorem eval_rationalA (ε η : ℝ) (hη : η ≠ 0) :
    (rationalA m n).map (parameters s ε η) = outerMatrix s ε η := by
  have h := map_formalA (R := ParameterRing m n) (includeSpectrum m n) Polynomial.X
    (etaParameter m n) (parameters s ε η) s (parameters_inclusion s ε η)
    ((parameters_eta s ε η).trans_ne hη)
  rw [parameters_X, parameters_eta] at h
  exact h

end Vienna15
