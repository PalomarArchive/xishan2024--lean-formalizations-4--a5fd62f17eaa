module

public import Vienna15.RobustnessMaximum

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ)

theorem permuted_orbitState (π : Equiv.Perm (LocalPair m n)) (U : GlobalUnitary m n) :
    ∃ V, orbitState (s ∘ π) U = orbitState s V := by
  let u := U.val
  have hu : u * uᴴ = 1 := U.property.2
  have hv : u.submatrix id π.symm ∈ GlobalUnitary m n := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_submatrix,
      submatrix_mul_equiv, hu, submatrix_id_id]
  refine ⟨⟨_,hv⟩,?_⟩
  let d := fun i => ((s ∘ π) i : ℂ)
  have he : diagonal (fun i => (s i : ℂ)) = (diagonal d).submatrix π.symm π.symm := by
    rw [submatrix_diagonal_equiv]
    simp [d, Function.comp_def]
  change u * diagonal d * uᴴ =
    u.submatrix id π.symm * diagonal (fun i => (s i : ℂ)) * (u.submatrix id π.symm)ᴴ
  rw [he, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

theorem spectralWitnessValue_scale_spectrum (Z : PairOperator m n) (r : ℝ) :
    spectralWitnessValue (r • s) Z = r * spectralWitnessValue s Z := by
  have he : diagonal (fun i => ((r • s) i : ℂ)) =
      r • diagonal (fun i => (s i : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [Complex.real_smul]
    · simp [h]
  rw [spectralWitnessValue, he, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re]
  rfl

theorem spectralWitnessValue_at_polar (Z : PairOperator m n) :
    ∃ U, spectralWitnessValue s Z = traceFunctional (Z * Zᴴ) (orbitState s U) := by
  obtain ⟨U,Y,hy,hZ⟩ := right_polar Z
  let u := U.val
  have hU : uᴴ * u = 1 := U.property.1
  have hZL : Z * Zᴴ = u * (Y * Y) * uᴴ := by
    rw [hZ, conjTranspose_mul, hy]
    simp only [Matrix.mul_assoc, u]
  have hZR : Zᴴ * Z = Y * Y := by
    rw [hZ, conjTranspose_mul, hy, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (uᴴ) u Y, hU, one_mul]
  refine ⟨U,?_⟩
  rw [spectralWitnessValue, hZR, traceFunctional_apply, hZL, orbitState,
    trace_unitary_conjugate_pair, trace_mul_comm]

theorem unit_ball_of_gap (Z : PairOperator m n) (h : productGap s Z) : (omegaSet s).Nonempty := by
  obtain ⟨c,hprod,hgap⟩ := h
  let r := (matrixMass Z + 1)⁻¹
  have hm := matrixMass_nonneg Z
  have hr : 0 < r := inv_pos.mpr (by linarith)
  refine ⟨packWitness (r • Z),?_⟩
  simp only [omegaSet, Set.mem_ofPred_eq, unpack_packWitness]
  refine ⟨?_,r^2*c,?_,?_⟩
  · rw [matrixMass_smul]
    change (matrixMass Z + 1)⁻¹ ^ 2 * matrixMass Z < 1
    rw [inv_pow, inv_mul_eq_div]
    exact (div_lt_one (by positivity)).mpr (by nlinarith)
  · intro a b ha hb
    rw [witnessGram_smul, traceFunctional_smul_left]
    exact mul_lt_mul_of_pos_left (hprod a b ha hb) (pow_pos hr _)
  · rw [spectralWitnessValue_smul]
    exact mul_lt_mul_of_pos_left hgap (pow_pos hr _)

variable (hs : ProbabilitySpectrum s) {r : ℝ}

include hs

theorem scaled_omega_of_lt (hr : 1 < r * robustnessFactor s) :
    (omegaSet (r • s)).Nonempty := by
  obtain ⟨X,U,hx,ht,_⟩ := robustnessFactor_max s hs
  obtain ⟨Y,hy,hY⟩ := psd_exists_hermitian_square X hx.1
  let u := U.val
  let Z := Y * u
  have hu : u * uᴴ = 1 := U.property.2
  have hz : Z * Zᴴ = X := by
    rw [show Z = Y * u from rfl, conjTranspose_mul, hy, Matrix.mul_assoc,
      ← Matrix.mul_assoc u uᴴ, hu, one_mul, ← hY]
  have hd : Zᴴ * Z = uᴴ * X * u := by
    rw [show Z = Y * u from rfl, conjTranspose_mul, hy, Matrix.mul_assoc,
      ← Matrix.mul_assoc Y Y, ← hY, ← Matrix.mul_assoc]
  have he : spectralWitnessValue s Z = robustnessFactor s := by
    rw [← ht, spectralWitnessValue, hd, traceFunctional_apply, orbitState]
    let L := diagonal (fun i => (s i : ℂ))
    change (L * (uᴴ * X * u)).trace.re = (X * (u * L * uᴴ)).trace.re
    rw [← Matrix.mul_assoc L (uᴴ * X) u, trace_mul_comm (L * (uᴴ * X)) u,
      trace_mul_comm X (u * L * uᴴ)]
    simp only [Matrix.mul_assoc]
  obtain ⟨c,hc,hc'⟩ := exists_between hr
  refine unit_ball_of_gap _ Z ⟨c,?_,?_⟩
  · rw [hz]
    exact fun a b ha hb => (hx.2 a b ha hb).trans_lt hc
  · rwa [spectralWitnessValue_scale_spectrum, he]

theorem lt_of_permuted_scaled_omega (hr : 0 < r) (π : Equiv.Perm (LocalPair m n))
    (h : (omegaSet ((r • s) ∘ π)).Nonempty) :
    1 < r * robustnessFactor s := by
  obtain ⟨z,_,c,hc,hgap⟩ := h
  let Z := unpackWitness z
  change c < spectralWitnessValue (r • (s ∘ π)) Z at hgap
  obtain ⟨U,hu⟩ := spectralWitnessValue_at_polar (s ∘ π) Z
  obtain ⟨V,hv⟩ := permuted_orbitState s π U
  rw [spectralWitnessValue_scale_spectrum, hu, hv] at hgap
  have hx := posSemidef_self_mul_conjTranspose Z
  obtain ⟨⟨i,j⟩⟩ := spectrum_nonempty s hs
  have hc0 : 0 < c := lt_of_le_of_lt
    (psd_trace_nonneg hx (posSemidef_vecMulVec_self_star
      (productVector (Pi.single i 1) (Pi.single j 1))))
    (hc _ _ (basisVector_unit i) (basisVector_unit j))
  have ht := orbit_expectation_bound s hs V hx (c := c)
    (fun a b ha hb => (hc a b ha hb).le) hc0.le
  have hh := hgap.trans_le (mul_le_mul_of_nonneg_left ht hr.le)
  rw [← mul_assoc] at hh
  exact lt_of_mul_lt_mul_right (by rwa [one_mul]) hc0.le

end Vienna15
