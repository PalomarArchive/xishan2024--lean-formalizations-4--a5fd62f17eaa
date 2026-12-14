module

public import Vienna15.WitnessNormalization
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

open scoped BigOperators Matrix ComplexOrder
open Matrix

namespace Vienna15

/-- Adding a sufficiently large real multiple of the identity makes a Hermitian
matrix positive semidefinite. The displayed choice bounds every negative eigenvalue. -/
theorem exists_nonnegative_psd_shift {m n : ℕ} (H : PairOperator m n) (hH : H.IsHermitian) :
    ∃ s : ℝ, 0 ≤ s ∧ (H + s • (1 : PairOperator m n)).PosSemidef := by
  classical
  let s : ℝ := ∑ i, |hH.eigenvalues i|
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => abs_nonneg _
  have he (i : LocalPair m n) : 0 ≤ hH.eigenvalues i + s := by
    have h₁ : |hH.eigenvalues i| ≤ s :=
      Finset.single_le_sum (fun j _ => abs_nonneg (hH.eigenvalues j)) (Finset.mem_univ i)
    linarith [neg_le_abs (hH.eigenvalues i)]
  let D : PairOperator m n := diagonal (fun i => (hH.eigenvalues i : ℂ))
  let G : PairOperator m n := diagonal (fun i => ((hH.eigenvalues i + s : ℝ) : ℂ))
  let V := hH.eigenvectorUnitary
  let φ := Unitary.conjStarAlgAut ℂ (PairOperator m n) V
  have hg : G = D + s • (1 : PairOperator m n) := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [D, G, Complex.real_smul]
    · simp [D, G, h]
  have hD : H = φ D := by
    simpa [φ, V, D, Function.comp_def] using hH.spectral_theorem
  have hshift : H + s • (1 : PairOperator m n) = φ G := by
    rw [hg, map_add, hD]
    have hc : (s : ℂ) • (1 : PairOperator m n) = s • (1 : PairOperator m n) := by
      ext i j
      simp [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    rw [← hc, map_smul, map_one]
  refine ⟨s, hs, ?_⟩
  rw [hshift]
  change (Unitary.conjStarAlgAut ℂ (PairOperator m n) V G).PosSemidef
  rw [Unitary.conjStarAlgAut_apply]
  apply (Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff).mpr
  exact Matrix.posSemidef_diagonal_iff.mpr (fun i => RCLike.ofReal_nonneg.mpr (he i))

/-- The strict separation witness may be required to be positive semidefinite,
because every state being compared has trace one. -/
theorem not_absolutelySeparable_iff_psd_trace_witness {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum) :
    (¬ AbsolutelySeparable spectrum) ↔
      ∃ (U : Matrix.unitaryGroup (LocalPair m n) ℂ) (H : PairOperator m n) (c : ℝ),
        H.PosSemidef ∧
        (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
          traceFunctional H (pureProductProjector a b) < c) ∧
        (let u : PairOperator m n := U
         c < traceFunctional H (u * Matrix.diagonal (fun i => (spectrum i : ℂ)) * uᴴ)) := by
  constructor
  · intro h
    obtain ⟨U,H,c,hH,hprod,horb⟩ := (not_absolutelySeparable_iff_hermitian_trace_witness spectrum).mp h
    obtain ⟨s,_,hpsd⟩ := exists_nonnegative_psd_shift H hH
    refine ⟨U,H + s • (1 : PairOperator m n),c+s,hpsd,?_,?_⟩
    · intro a b ha hb
      rw [traceFunctional_shift _ _ _ (pureProductProjector_trace_one a b ha hb)]
      exact add_lt_add_left (hprod a b ha hb) s
    · dsimp only at horb ⊢
      rw [traceFunctional_shift _ _ _ (orbit_trace_one spectrum hs U)]
      exact add_lt_add_left horb s
  · rintro ⟨U,H,c,hh,hp,hu⟩
    exact (not_absolutelySeparable_iff_hermitian_trace_witness spectrum).mpr
      ⟨U,H,c,hh.isHermitian,hp,hu⟩

/-- A positive witness admits an explicit square factorization, including
singular matrices: use a unitary eigenbasis and the diagonal of nonnegative square roots. -/
theorem psd_exists_hermitian_square {m n : ℕ}
    (H : PairOperator m n) (hH : H.PosSemidef) :
    ∃ Z : PairOperator m n, Zᴴ = Z ∧ H = Z * Z := by
  classical
  let V := hH.isHermitian.eigenvectorUnitary
  let D : PairOperator m n := diagonal (fun i => (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ))
  have hd : Dᴴ = D := by
    ext i j
    by_cases e : i = j
    · subst j
      simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, e, Ne.symm e]
  have hsq : D * D = diagonal (fun i => (hH.isHermitian.eigenvalues i : ℂ)) := by
    rw [show D = diagonal (fun i => (Real.sqrt (hH.isHermitian.eigenvalues i) : ℂ)) by rfl,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hH.eigenvalues_nonneg i)]
  let φ := Unitary.conjStarAlgAut ℂ (PairOperator m n) V
  refine ⟨φ D, ?_, ?_⟩
  · change star (φ D) = φ D
    rw [← map_star, Matrix.star_eq_conjTranspose, hd]
  · rw [← map_mul, hsq]
    simpa [φ, V, Function.comp_def] using hH.isHermitian.spectral_theorem

def spectralWitnessValue {m n : ℕ} (spectrum : LocalPair m n → ℝ) (Z : PairOperator m n) : ℝ :=
  (Matrix.trace (Matrix.diagonal (fun i => (spectrum i : ℂ)) * (Zᴴ * Z))).re

/-- The separating PSD matrix can be encoded by a single complex matrix. This
is the direction from an entangled orbit point to a strict Gram witness,
before rescaling into the open unit ball. -/
theorem strict_gram_witness_of_not_absolutelySeparable {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum)
    (h : ¬ AbsolutelySeparable spectrum) :
    ∃ (Z : PairOperator m n) (c : ℝ),
      (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
        traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧
      c < spectralWitnessValue spectrum Z := by
  obtain ⟨U,H,c,hH,hprod,horb⟩ :=
    (not_absolutelySeparable_iff_psd_trace_witness spectrum hs).mp h
  obtain ⟨Y,hY,hY2⟩ := psd_exists_hermitian_square H hH
  let u : PairOperator m n := U
  let Z := Y * u
  have hu : u * uᴴ = 1 := Unitary.coe_mul_star_self U
  have hZ : Z * Zᴴ = H := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc, ← Matrix.mul_assoc u uᴴ Y, hu, one_mul, ← hY2]
  have hZd : Zᴴ * Z = uᴴ * H * u := by
    dsimp [Z]
    rw [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc, ← Matrix.mul_assoc Y Y u,
      ← hY2, ← Matrix.mul_assoc]
  refine ⟨Z,c,?_,?_⟩
  · simpa only [hZ] using hprod
  · dsimp only at horb
    rw [spectralWitnessValue, hZd]
    let Λ : PairOperator m n := Matrix.diagonal (fun i => (spectrum i : ℂ))
    have ht : Matrix.trace (Λ * (uᴴ * H * u)) =
        Matrix.trace (H * (u * Λ * uᴴ)) := by
      rw [← Matrix.mul_assoc Λ (uᴴ * H) u, Matrix.trace_mul_comm (Λ * (uᴴ * H)) u]
      rw [Matrix.trace_mul_comm H (u * Λ * uᴴ)]
      simp only [Matrix.mul_assoc]
    rw [ht]
    exact horb

end Vienna15
