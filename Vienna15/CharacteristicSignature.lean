module

public import Vienna15.Descartes
public import Vienna15.Specification
public import Vienna15.InnerSignature
public import Vienna15.InertiaRank

@[expose] public section

noncomputable section

open Matrix Polynomial QuadraticMap
open Filter
open scoped Topology

namespace Vienna15

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem matrixSignature_congruent_orthogonal (D U : Matrix ι ι ℝ) (hU : Uᵀ * U = 1) :
    matrixSignature (U * D * Uᵀ) = matrixSignature D := by
  have he : (U * D * Uᵀ).toQuadraticForm' = D.toQuadraticForm'.comp Uᵀ.mulVecLin := by
    ext v
    simp only [QuadraticMap.comp_apply, Matrix.toQuadraticForm',
      LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply', Matrix.mulVecLin_apply]
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← transpose_transpose U, dotProduct_transpose_mulVec,
      transpose_transpose, dotProduct_comm]
  have hs : Uᵀ.mulVecLin.comp U.mulVecLin = LinearMap.id := by
    apply LinearMap.ext
    intro v
    change Uᵀ *ᵥ (U *ᵥ v) = v
    rw [mulVec_mulVec, hU, one_mulVec]
  simp only [matrixSignature, he, sigPos_comp_section _ _ _ hs, sigNeg_comp_section _ _ _ hs]

private theorem rootCount_predicate_eq_ncard (M : Matrix ι ι ℝ) (hM : M.IsHermitian)
    (p : ℝ → Prop) [DecidablePred p] :
    M.charpoly.roots.countP p = {i | p (hM.eigenvalues i)}.ncard := by
  classical
  rw [hM.roots_charpoly_eq_eigenvalues, Multiset.countP_map]
  change (Multiset.filter (fun i => p (hM.eigenvalues i)) Finset.univ.val).card = _
  rw [← Finset.filter_val]
  change (Finset.univ.filter fun i => p (hM.eigenvalues i)).card = _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext i
  simp

theorem matrixSignature_eq_charpoly_variations (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    matrixSignature M =
      (variations (polynomialSignedEntries M.charpoly) : ℤ) -
        (variations ((polynomialSignedEntries M.charpoly).map parityFlip) : ℤ) := by
  classical
  have hh : M.IsHermitian := by
    ext i j
    simpa only [Matrix.conjTranspose_apply, Matrix.transpose_apply, star_trivial]
      using congrFun (congrFun hM i) j
  obtain ⟨hp, hn⟩ := descartes_exact_of_splits M.charpoly M.charpoly_monic.ne_zero hh.splits_charpoly
  rw [hp, hn, rootCount_predicate_eq_ncard M hh, rootCount_predicate_eq_ncard M hh]
  let U : Matrix ι ι ℝ := hh.eigenvectorUnitary
  have hstar : star U = Uᵀ := by ext i j; simp
  have hdiag : M = U * Matrix.diagonal hh.eigenvalues * Uᵀ := by
    have he := hh.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] at he
    change M = U * Matrix.diagonal hh.eigenvalues * star U at he
    rwa [hstar] at he
  have hU : Uᵀ * U = 1 := by
    rw [← hstar]
    exact Unitary.coe_star_mul_self hh.eigenvectorUnitary
  calc
    matrixSignature M = matrixSignature (U * Matrix.diagonal hh.eigenvalues * Uᵀ) := congrArg matrixSignature hdiag
    _ = matrixSignature (Matrix.diagonal hh.eigenvalues) := matrixSignature_congruent_orthogonal _ _ hU
    _ = _ := by
      rw [matrixSignature, diagonal_toQuadraticForm, QuadraticForm.sigPos_weightedSumSquares,
        QuadraticForm.sigNeg_weightedSumSquares]

theorem matrixSignature_zero_iff_charpoly_variations (M : Matrix ι ι ℝ) (hM : M.IsSymm) :
    matrixSignature M = 0 ↔ variations (polynomialSignedEntries M.charpoly) =
      variations ((polynomialSignedEntries M.charpoly).map parityFlip) := by
  rw [matrixSignature_eq_charpoly_variations M hM, sub_eq_zero]
  exact Int.natCast_inj


private theorem signedEntries_eq_of_map_eq (l : List ℕ) {f g : ℕ → ℤ}
    (h : l.map f = l.map g) : signedEntries l f = signedEntries l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [signedEntries, List.filterMap_cons, h.1]
    simp only [signedEntries] at ih
    by_cases h0 : g i = 0 <;> simp [h0, ih h.2]

/-- For a real symmetric realization of the nested characteristic
polynomial, the spectrum-only sign test agrees with vanishing
signature in the prescribed iterated order of the perturbations. -/
theorem spectralSignCriterion_eventually_signature {m n : ℕ}
    (χ : SpectrumPolynomial m n) (spectrum : LocalPair m n → ℝ)
    (M : ℝ → ℝ → Matrix ι ι ℝ) (hM : ∀ ε η, (M ε η).IsSymm)
    (hd : ∀ ε η, (M ε η).charpoly.natDegree = χ.natDegree)
    (hc : ∀ ε η i, (M ε η).charpoly.coeff i =
      (((specializeTCoefficient χ spectrum i).map (Polynomial.evalRingHom η)).eval ε)) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      spectralSignCriterion χ spectrum ↔ matrixSignature (M ε η) = 0 := by
  let l := (List.range (χ.natDegree + 1)).reverse
  filter_upwards [eventually_lex_signs_on_list l (specializeTCoefficient χ spectrum)] with η hη
  filter_upwards [hη] with ε hε
  have he := signedEntries_eq_of_map_eq l hε
  have hentries : polynomialSignedEntries (M ε η).charpoly = spectralSigns χ spectrum := by
    unfold polynomialSignedEntries spectralSigns
    rw [hd]
    simp_rw [hc]
    exact he
  rw [matrixSignature_zero_iff_charpoly_variations (M ε η) (hM ε η), hentries]
  rfl

end Vienna15
