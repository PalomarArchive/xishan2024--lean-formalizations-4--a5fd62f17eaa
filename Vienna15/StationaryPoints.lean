module

public import Vienna15.StationaryQuotient
public import Mathlib.Algebra.MvPolynomial.Eval
public import Vienna15.ArtinianResidues

@[expose] public section

noncomputable section

open MvPolynomial

namespace Vienna15

variable {σ R : Type*} [CommRing R]

/-- A common zero of the pure-power stationary equations. -/
def StationaryPoint (q : ℕ) (tail : σ → MvPolynomial σ R) :=
  {x : σ → R // ∀ i, x i ^ q = MvPolynomial.eval x (tail i)}

def stationaryPointEvaluation (q : ℕ) (tail : σ → MvPolynomial σ R)
    (x : StationaryPoint q tail) :
    ((MvPolynomial σ R) ⧸ stationaryIdeal q tail) →ₐ[R] R :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval x.val) (fun _p hp =>
    RingHom.mem_ker.mp ((stationaryIdeal_le_ker_eval_iff q tail x.val).mpr x.prop hp))

theorem stationaryPointEvaluation_mk (q : ℕ) (tail : σ → MvPolynomial σ R)
    (x : StationaryPoint q tail) (_p : MvPolynomial σ R) :
    stationaryPointEvaluation q tail x (Ideal.Quotient.mk _ _p) = MvPolynomial.eval x.val _p := rfl

/-- Real points (and points in any scalar field) are exactly the scalar-valued
algebra homomorphisms from the stationary quotient. -/
def stationaryPointsEquiv (q : ℕ) (tail : σ → MvPolynomial σ R) :
    StationaryPoint q tail ≃ (((MvPolynomial σ R) ⧸ stationaryIdeal q tail) →ₐ[R] R) where
  toFun := stationaryPointEvaluation q tail
  invFun f := by
    let g := f.comp (Ideal.Quotient.mkₐ R (stationaryIdeal q tail))
    let x := g ∘ MvPolynomial.X
    have h : g = MvPolynomial.aeval x := MvPolynomial.aeval_unique g
    refine ⟨x, fun i => ?_⟩
    have he := congrArg f (stationary_relation q tail i)
    change g (MvPolynomial.X i ^ q) = g (tail i) at he
    rw [h, map_pow, MvPolynomial.aeval_X] at he
    exact he
  left_inv x := by
    apply Subtype.ext
    funext i
    change MvPolynomial.eval x.val (MvPolynomial.X i) = x.val i
    exact MvPolynomial.eval_X i
  right_inv f := by
    apply Ideal.Quotient.algHom_ext
    exact (MvPolynomial.aeval_unique (f.comp (Ideal.Quotient.mkₐ R (stationaryIdeal q tail)))).symm


section RealPoints

variable {A : Type*} [CommRing A] [Algebra ℝ A]

theorem realHom_surjective (f : A →ₐ[ℝ] ℝ) : Function.Surjective f := by
  intro y
  exact ⟨algebraMap ℝ A y, by simp⟩

private theorem realResidue_equiv_unique {D : Type*} [CommRing D] [Algebra ℝ D]
    (u v : D ≃ₐ[ℝ] ℝ) : u = v := by
  ext x
  have hx : algebraMap ℝ D (u x) = x := by
    apply u.injective
    simp
  conv_lhs => rw [← hx]
  conv_rhs => rw [← hx]
  rw [u.commutes, v.commutes]

/-- Each real-valued point determines one maximal ideal with residue field ℝ,
and every such ideal determines exactly one real point. -/
def realPointIdealEquiv :
    (A →ₐ[ℝ] ℝ) ≃ {m : MaximalSpectrum A // Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ)} where
  toFun f :=
    ⟨⟨RingHom.ker f, RingHom.ker_isMaximal_of_surjective f (realHom_surjective f)⟩,
      ⟨Ideal.quotientKerAlgEquivOfSurjective (realHom_surjective f)⟩⟩
  invFun m := ((Classical.choice m.2).toAlgHom).comp (Ideal.Quotient.mkₐ ℝ m.1.asIdeal)
  left_inv f := by
    have h := realResidue_equiv_unique
      (Classical.choice (show Nonempty ((A ⧸ RingHom.ker f) ≃ₐ[ℝ] ℝ) from
        ⟨Ideal.quotientKerAlgEquivOfSurjective (realHom_surjective f)⟩))
      (Ideal.quotientKerAlgEquivOfSurjective (realHom_surjective f))
    ext x
    change (Classical.choice (show Nonempty ((A ⧸ RingHom.ker f) ≃ₐ[ℝ] ℝ) from
        ⟨Ideal.quotientKerAlgEquivOfSurjective (realHom_surjective f)⟩))
      (Ideal.Quotient.mk _ x) = f x
    rw [h, Ideal.quotientKerAlgEquivOfSurjective_mk]
  right_inv m := by
    apply Subtype.ext
    apply MaximalSpectrum.ext
    ext x
    change x ∈ RingHom.ker ((Classical.choice m.2).toAlgHom.comp
      (Ideal.Quotient.mkₐ ℝ m.1.asIdeal)) ↔ x ∈ m.1.asIdeal
    rw [RingHom.mem_ker, AlgHom.comp_apply]
    exact ⟨fun h => Ideal.Quotient.eq_zero_iff_mem.mp ((Classical.choice m.2).injective
      (h.trans (map_zero _).symm)), fun h => by
      rw [show Ideal.Quotient.mkₐ ℝ m.1.asIdeal x = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr h,
        map_zero]⟩

def realStationaryPointIdealEquiv (q : ℕ) (tail : σ → MvPolynomial σ ℝ) :
    StationaryPoint q tail ≃
      {m : MaximalSpectrum ((MvPolynomial σ ℝ) ⧸ stationaryIdeal q tail) //
        Nonempty ((((MvPolynomial σ ℝ) ⧸ stationaryIdeal q tail) ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ)} :=
  (stationaryPointsEquiv q tail).trans realPointIdealEquiv

end RealPoints
end Vienna15
