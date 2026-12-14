module

public import Vienna15.InnerSignature
public import Vienna15.InnerMinimizer
public import Vienna15.CoordinatePolynomial

@[expose] public section

noncomputable section

open Matrix MvPolynomial

namespace Vienna15

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

def innerQuinticTail (p : MvPolynomial σ ℝ) (ε : ℝ) (i : σ) :
    MvPolynomial σ ℝ := C (-ε⁻¹) * pderiv i p

omit [DecidableEq σ] in
theorem innerQuinticTail_degree (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4) (ε : ℝ) :
    ∀ i, (innerQuinticTail p ε i).totalDegree < 5 := by
  intro i
  have hd := totalDegree_pderiv_le i p
  unfold innerQuinticTail
  exact (totalDegree_mul _ _).trans_lt (by simp only [totalDegree_C, zero_add]; omega)

def innerHermiteForm (p : MvPolynomial σ ℝ) (ε : ℝ)
    (e : Module.Basis ι ℝ (MvPolynomial σ ℝ ⧸ stationaryIdeal 5 (innerQuinticTail p ε))) :
    Matrix (ι × Fin 2) (ι × Fin 2) ℝ :=
  weightedHermite e (Matrix.of fun i j =>
    Ideal.Quotient.mk (stationaryIdeal 5 (innerQuinticTail p ε))
      (innerWeights 1 ε (powerPerturbation p 5 ε) i j))

theorem innerHermiteForm_zero_iff_all (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4)
    (ε : ℝ) (hε : 0 < ε)
    [Fintype (StationaryPoint 5 (innerQuinticTail p ε))]
    (e : Module.Basis ι ℝ (MvPolynomial σ ℝ ⧸ stationaryIdeal 5 (innerQuinticTail p ε)))
    (B : ℝ) (hB : ∀ (y : σ → ℝ) i,
      (y i)^2 ≤ MvPolynomial.eval y (powerPerturbation p 5 ε) + B) :
    matrixSignature (innerHermiteForm p ε e) = 0 ↔
      ∀ x : σ → ℝ, ε < MvPolynomial.eval x (powerPerturbation p 5 ε) := by
  rw [innerHermiteForm, innerHermite_signature_zero_iff _ (innerQuinticTail_degree p hp ε)
    _ _ _ _ (by norm_num)]
  refine ⟨?_, fun h x => h x.val⟩
  intro h x
  obtain ⟨y, hmin, hle⟩ := exists_isMin_of_sq_bound (fun y => MvPolynomial.eval y (powerPerturbation p 5 ε))
    (continuous_polynomial_evaluation (powerPerturbation p 5 ε)) B hB x
  have hstat := stationary_of_local_extremum p 5 hε.ne' y (.inl (hmin.isLocalMin Filter.univ_mem))
  exact (h ⟨y, hstat⟩).trans_le hle

end Vienna15
