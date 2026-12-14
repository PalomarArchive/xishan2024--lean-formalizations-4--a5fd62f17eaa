module

public import Vienna15.OuterMatrix
public import Vienna15.OuterStationary
public import Vienna15.UniformInertia

@[expose] public section

noncomputable section
open Matrix Polynomial Set
open scoped Classical
namespace Vienna15

theorem nonzero_on_open {σ : Type} [Fintype σ] (p : MvPolynomial σ ℝ)
    (hp : p ≠ 0) {U : Set (σ → ℝ)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, MvPolynomial.eval x p ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hu⟩ := Metric.isOpen_iff.mp ho x hx
  by_contra! h
  apply hp
  apply MvPolynomial.funext_set (fun i => Ioo (x i - r) (x i + r))
    (fun i => Ioo_infinite (by linarith))
  intro z hz
  rw [map_zero]
  apply h z
  apply hu
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hi := hz i (mem_univ i)
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hi.1], by linarith [hi.2]⟩

variable {m n : ℕ} (s : LocalPair m n → ℝ)

def coefficientAfterSpectrum (i : ℕ) : Polynomial (RealWitnessPoly m n) :=
  ((formalH m n).charpoly.coeff i).map (MvPolynomial.map (evalLambda s))

theorem coefficientAfterSpectrum_coeff (i j : ℕ) :
    (coefficientAfterSpectrum s i).coeff j = realG s i j :=
  coeff_map _ _

theorem coefficientAfterSpectrum_top : coefficientAfterSpectrum s (innerT m n) = 1 := by
  have h := (formalH m n).charpoly_monic.coeff_natDegree
  rw [charpoly_natDegree_eq_dim] at h
  rw [coefficientAfterSpectrum, innerT, h, Polynomial.map_one]

/-- The first nonzero coefficient is selected after specializing the spectrum. -/
theorem exists_leading_witness :
    ∃ (g : GIndex m n) (p : Polynomial (RealWitnessPoly m n)),
      (∀ l < g.1.val, coefficientAfterSpectrum s l = 0) ∧
      coefficientAfterSpectrum s g.1 = X ^ g.2.val * p ∧
      p.coeff 0 = realG s g.1 g.2 ∧ realG s g.1 g.2 ≠ 0 := by
  have ht : coefficientAfterSpectrum s (innerT m n) ≠ 0 := by
    rw [coefficientAfterSpectrum_top]
    exact one_ne_zero
  have h : ∃ i, coefficientAfterSpectrum s i ≠ 0 := ⟨_,ht⟩
  let i := Nat.find h
  have hi : i ≤ innerT m n := Nat.find_min' h ht
  let c := coefficientAfterSpectrum s i
  have hc : c ≠ 0 := Nat.find_spec h
  let j := c.natTrailingDegree
  have hj : j ≤ innerD m n :=
    c.natTrailingDegree_le_natDegree.trans
      (Polynomial.natDegree_map_le.trans (inner_characteristic_degree m n i).1)
  have hd : X ^ j ∣ c := X_pow_dvd_iff.mpr fun _ hl =>
    coeff_eq_zero_of_lt_natTrailingDegree hl
  obtain ⟨p,hp⟩ := hd
  refine ⟨(⟨i,Nat.lt_succ_of_le hi⟩,⟨j,Nat.lt_succ_of_le hj⟩),p,
    fun l hl => not_not.mp (Nat.find_min h hl),hp,?_,?_⟩
  · change p.coeff 0 = realG s i j
    rw [← coefficientAfterSpectrum_coeff]
    change p.coeff 0 = c.coeff j
    rw [hp]
    simpa only [zero_add] using (coeff_X_pow_mul p j 0).symm
  · change realG s i j ≠ 0
    rw [← coefficientAfterSpectrum_coeff]
    exact trailingCoeff_nonzero_iff_nonzero.mpr hc

def evaluatedH (ε : ℝ) (z : WitnessCoordinate m n → ℝ) :=
  (witnessMatrix s ε).map (MvPolynomial.eval z)

theorem evaluatedH_symm (ε : ℝ) (z : WitnessCoordinate m n → ℝ) :
    (evaluatedH s ε z).IsSymm :=
  ((formalH_symm m n).map _).map _

theorem evaluatedH_coeff (ε : ℝ) (z : WitnessCoordinate m n → ℝ) (i : ℕ) :
    (evaluatedH s ε z).charpoly.coeff i =
      eval₂ (MvPolynomial.eval z) ε (coefficientAfterSpectrum s i) := by
  rw [evaluatedH, Matrix.charpoly_map _ (MvPolynomial.eval z), coeff_map, witnessMatrix,
    Matrix.charpoly_map (formalH m n) (atEpsilon s ε), coeff_map, coefficientAfterSpectrum, eval₂_map]
  have he : (MvPolynomial.eval z).comp (atEpsilon s ε) =
      eval₂RingHom ((MvPolynomial.eval z).comp (MvPolynomial.map (evalLambda s))) ε := by
    apply Polynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, show atEpsilon s ε (Polynomial.C r) =
        MvPolynomial.map (evalLambda s) r from eval₂_C _ _]
      exact (eval₂_C ((MvPolynomial.eval z).comp (MvPolynomial.map (evalLambda s))) ε).symm
    · rw [RingHom.comp_apply, show atEpsilon s ε X = MvPolynomial.C ε from eval₂_X _ _,
        MvPolynomial.eval_C]
      exact (eval₂_X ((MvPolynomial.eval z).comp (MvPolynomial.map (evalLambda s))) ε).symm
  exact DFunLike.congr_fun he _

theorem evaluatedH_factor (ε : ℝ) (z : WitnessCoordinate m n → ℝ) (i j : ℕ)
    (p : Polynomial (RealWitnessPoly m n)) (hp : coefficientAfterSpectrum s i = X ^ j * p) :
    (evaluatedH s ε z).charpoly.coeff i = ε ^ j *
      (MvPolynomial.eval z (p.coeff 0) +
        ∑ l ∈ Finset.range p.natDegree, MvPolynomial.eval z (p.coeff (l+1)) * ε ^ (l+1)) := by
  rw [evaluatedH_coeff, hp, eval₂_mul, eval₂_pow, eval₂_X,
    eval₂_eq_sum_range, Finset.sum_range_succ', pow_zero, mul_one, add_comm]

end Vienna15
