module

public import Mathlib.RingTheory.Artinian.Ring
public import Vienna15.ComplexResidueInertia
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

namespace Vienna15

variable {A : Type*} [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A]

/-- Chinese remainder decomposition, retaining the nilpotent thickening at every point. -/
theorem exists_primary_decomposition :
    ∃ k : ℕ, 0 < k ∧
      Nonempty (A ≃ₐ[ℝ] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal ^ k) := by
  let : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  have h : nilradical A ^ (n + 1) = (⊥ : Ideal A) := by
    rw [pow_succ, hn]
    exact zero_mul _
  refine ⟨n + 1, Nat.succ_pos _, ⟨?_⟩⟩
  exact (AlgEquiv.quotientBot ℝ A).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℝ h.symm).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi A (n + 1)).restrictScalars ℝ))

/-- The primary isomorphism sends each element to all of its canonical quotients. -/
theorem exists_canonical_primary_decomposition :
    ∃ k : ℕ, 0 < k ∧
      ∃ E : A ≃ₐ[ℝ] ∀ m : MaximalSpectrum A, A ⧸ m.asIdeal ^ k,
        ∀ x m, E x m = Ideal.Quotient.mk _ x := by
  let : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  obtain ⟨n, hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  have h : nilradical A ^ (n + 1) = (⊥ : Ideal A) := by
    rw [pow_succ, hn]
    exact zero_mul _
  refine ⟨n + 1, Nat.succ_pos _, (AlgEquiv.quotientBot ℝ A).symm.trans
    ((Ideal.quotientEquivAlgOfEq ℝ h.symm).trans
      ((IsArtinianRing.quotNilradicalPowEquivPi A (n + 1)).restrictScalars ℝ)), ?_⟩
  intro x m
  rfl

/-- The canonical residue map from the local thickening to its field. -/
def primaryResidue (m : MaximalSpectrum A) {k : ℕ} (hk : k ≠ 0) :
    (A ⧸ m.asIdeal ^ k) →ₐ[ℝ] A ⧸ m.asIdeal :=
  Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_self hk)

omit [Module.Finite ℝ A] in
theorem primaryResidue_nilpotent_kernel (m : MaximalSpectrum A) {k : ℕ}
    (hk : k ≠ 0) (x : A ⧸ m.asIdeal ^ k) (hx : primaryResidue m hk x = 0) :
    x ^ k = 0 := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hm : y ∈ m.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp hx
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow hm k)

/-- Over the real field, the residue field of each finite algebra point is real or complex. -/
theorem residue_real_or_complex (m : MaximalSpectrum A) :
    Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ) ∨ Nonempty ((A ⧸ m.asIdeal) ≃ₐ[ℝ] ℂ) := by
  let : m.asIdeal.IsMaximal := m.isMaximal
  let : Field (A ⧸ m.asIdeal) := Ideal.Quotient.field _
  exact Real.nonempty_algEquiv_or (A ⧸ m.asIdeal)


section Lift

variable {S : Type*} [CommRing S] [Algebra ℝ S]

/-- Lift the imaginary unit across a surjection with nilpotent kernel. -/
theorem lift_imaginary_unit (res : S →ₐ[ℝ] ℂ) (hs : Function.Surjective res)
    (hn : ∀ z, res z = 0 → IsNilpotent z) :
    ∃ x : S, x * x = -1 ∧ res x = Complex.I := by
  let c := algebraMap ℝ S (1 / 2 : ℝ)
  have hc : 2 * c = 1 := by
    change (2 : S) * algebraMap ℝ S (1 / 2 : ℝ) = 1
    rw [← map_ofNat (algebraMap ℝ S) 2, ← map_mul]
    norm_num
  have lift : ∀ n : ℕ, ∀ x : S, res x = Complex.I → (x ^ 2 + 1) ^ n = 0 →
      ∃ y : S, y * y = -1 ∧ res y = Complex.I := by
    intro n
    induction n with
    | zero =>
      intro x hx hz
      have ho : (1 : S) = 0 := by simpa only [pow_zero] using hz
      refine ⟨x, ?_, hx⟩
      have hzero (a : S) : a = 0 := by rw [← mul_one a, ho, mul_zero]
      rw [hzero (x * x), ho, neg_zero]
    | succ n ih =>
      intro x hx hz
      by_cases h0 : n = 0
      · subst n
        have he : x * x + 1 = 0 := by simpa only [Nat.zero_add, pow_one, pow_two] using hz
        exact ⟨x, eq_neg_of_add_eq_zero_left he, hx⟩
      · let e := x ^ 2 + 1
        let y := x * (1 + c * e)
        have hr : res e = 0 := by
          simp only [e, map_add, pow_two, map_mul, map_one, hx, Complex.I_mul_I, neg_add_cancel]
        have hy : res y = Complex.I := by
          simp [y, hx, hr]
        have he : y ^ 2 + 1 = e ^ 2 * (2 * c + c ^ 2 * x ^ 2) := by
          dsimp [y, e]
          linear_combination - (x ^ 2 + 1) * hc
        have hn' : (y ^ 2 + 1) ^ n = 0 := by
          rw [he, mul_pow, ← pow_mul]
          have hz' : e ^ (2 * n) = 0 :=
            pow_eq_zero_of_le (by omega : n + 1 ≤ 2 * n) hz
          rw [hz', zero_mul]
        exact ih y hy hn'
  obtain ⟨x, hx⟩ := hs Complex.I
  have he : res (x ^ 2 + 1) = 0 := by
    simp only [map_add, pow_two, map_mul, map_one, hx, Complex.I_mul_I, neg_add_cancel]
  obtain ⟨n, hz⟩ := hn _ he
  exact lift n x hx hz

theorem complex_section_of_nilpotent_kernel (res : S →ₐ[ℝ] ℂ)
    (hs : Function.Surjective res) (hn : ∀ z, res z = 0 → IsNilpotent z) :
    ∃ inc : ℂ →ₐ[ℝ] S, res.comp inc = AlgHom.id ℝ ℂ := by
  obtain ⟨x, hx, hr⟩ := lift_imaginary_unit res hs hn
  refine ⟨Complex.liftAux x hx, Complex.algHom_ext ?_⟩
  simpa only [AlgHom.comp_apply, Complex.liftAux_apply_I, AlgHom.id_apply] using hr

end Lift

omit [Module.Finite ℝ A] in
theorem primaryResidue_surjective (m : MaximalSpectrum A) {k : ℕ} (hk : k ≠ 0) :
    Function.Surjective (primaryResidue m hk) := by
  intro z
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨Ideal.Quotient.mk _ y, rfl⟩

omit [Module.Finite ℝ A] in
theorem primary_real_deviation_nilpotent (m : MaximalSpectrum A) {k : ℕ} (hk : k ≠ 0)
    (u : (A ⧸ m.asIdeal) ≃ₐ[ℝ] ℝ) (x : A ⧸ m.asIdeal ^ k) :
    let r := (u : (A ⧸ m.asIdeal) →ₐ[ℝ] ℝ).comp (primaryResidue m hk)
    IsNilpotent (x - algebraMap ℝ (A ⧸ m.asIdeal ^ k) (r x)) := by
  intro r
  refine ⟨k, primaryResidue_nilpotent_kernel m hk _ ?_⟩
  apply u.injective
  change r (x - algebraMap ℝ (A ⧸ m.asIdeal ^ k) (r x)) = u 0
  rw [map_zero, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]

omit [Module.Finite ℝ A] in
theorem primary_complex_section (m : MaximalSpectrum A) {k : ℕ} (hk : k ≠ 0)
    (u : (A ⧸ m.asIdeal) ≃ₐ[ℝ] ℂ) :
    let r := (u : (A ⧸ m.asIdeal) →ₐ[ℝ] ℂ).comp (primaryResidue m hk)
    ∃ inc : ℂ →ₐ[ℝ] A ⧸ m.asIdeal ^ k, r.comp inc = AlgHom.id ℝ ℂ := by
  intro r
  apply complex_section_of_nilpotent_kernel r (u.surjective.comp (primaryResidue_surjective m hk))
  intro z hz
  have hz' : primaryResidue m hk z = 0 := by
    apply u.injective
    rw [map_zero]
    exact hz
  exact ⟨k, primaryResidue_nilpotent_kernel m hk z hz'⟩


theorem primary_complex_inertia {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (m : MaximalSpectrum A) {k : ℕ} (hk : k ≠ 0)
    (u : (A ⧸ m.asIdeal) ≃ₐ[ℝ] ℂ)
    (e : Module.Basis I ℝ (A ⧸ m.asIdeal ^ k))
    (B : Matrix J J (A ⧸ m.asIdeal ^ k)) :
    sigPos (weightedHermite e B).toQuadraticForm' =
      sigNeg (weightedHermite e B).toQuadraticForm' := by
  let S := A ⧸ m.asIdeal ^ k
  let r : S →ₐ[ℝ] ℂ := (u : (A ⧸ m.asIdeal) →ₐ[ℝ] ℂ).comp (primaryResidue m hk)
  obtain ⟨inc, hi⟩ := primary_complex_section m hk u
  let : Algebra ℂ S := inc.toRingHom.toAlgebra
  let : IsScalarTower ℝ ℂ S := IsScalarTower.of_algebraMap_eq (fun a => (inc.commutes a).symm)
  let : Module.Finite ℂ S := Module.Finite.of_restrictScalars_finite ℝ ℂ S
  let : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top m.isMaximal.ne_top (Ideal.pow_le_self hk))
  let res : S →ₐ[ℂ] ℂ :=
    { toRingHom := r.toRingHom
      commutes' := fun z => DFunLike.congr_fun hi z }
  apply weightedHermite_complex_inertia_balanced e B res
  intro x
  refine ⟨k, primaryResidue_nilpotent_kernel m hk _ ?_⟩
  apply u.injective
  change r (x - inc (r x)) = u 0
  rw [map_sub, map_zero]
  have hx : r (inc (r x)) = r x := DFunLike.congr_fun hi (r x)
  rw [hx, sub_self]

end Vienna15
