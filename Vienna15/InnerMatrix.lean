module

public import Vienna15.InnerGap
public import Vienna15.WitnessCoordinates
public import Vienna15.CharacteristicSignature
public import Vienna15.ClearedHermite

@[expose] public section

noncomputable section
open Matrix MvPolynomial Filter QuadraticMap
open scoped Topology
namespace Vienna15

@[instance_reducible] def stationaryFintype {σ : Type*} [Fintype σ] (q : ℕ) (tail : σ → MvPolynomial σ ℝ)
    (hd : ∀ i, (tail i).totalDegree < q) : Fintype (StationaryPoint q tail) := by
  classical
  let A := MvPolynomial σ ℝ ⧸ stationaryIdeal q tail
  letI : Module.Finite ℝ A := stationary_finite q tail hd
  letI : IsArtinianRing A := IsArtinianRing.of_finite ℝ A
  letI : Fintype (MaximalSpectrum A) := Fintype.ofFinite _
  exact Fintype.ofEquiv _ (realStationaryPointIdealEquiv q tail).symm

theorem matrixSignature_scale {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) {r : ℝ} (hr : 0 < r) :
    matrixSignature (r • M) = matrixSignature M := by
  have he : (r • M).toQuadraticForm' = r • M.toQuadraticForm' := by
    ext v
    simp only [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, _root_.smul_apply]
  rw [matrixSignature, matrixSignature, he, sigPos_pos_scale _ hr, sigNeg_pos_scale _ hr]

theorem matrixSignature_le_card {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    matrixSignature M ≤ (Fintype.card ι : ℤ) := by
  have hp := sigPos_le_finrank (Q := M.toQuadraticForm')
  rw [Module.finrank_fintype_fun_eq_card] at hp
  unfold matrixSignature
  omega

abbrev InnerIndex (m n : ℕ) := (ProductCoordinate m n → Fin 5) × Fin 2

def innerL (m n : ℕ) := 6 * Fintype.card (ProductCoordinate m n) + 3
def innerT (m n : ℕ) := Fintype.card (InnerIndex m n)
def innerD (m n : ℕ) := innerT m n * (innerL m n + 1)

theorem innerT_eq (m n : ℕ) : innerT m n = 2 * 5 ^ (2 * (m+n)) := by
  simp [innerT, InnerIndex, ProductCoordinate, Nat.mul_comm]

variable {m n : ℕ} (s : LocalPair m n → ℝ) (Z : PairOperator m n)

def innerBasis (ε : ℝ) :=
  stationaryBasis 5 (innerQuinticTail (concreteInnerPolynomial s Z) ε)
    (innerQuinticTail_degree _ (degree_concreteInnerPolynomial s Z) ε)

/-- The two trace blocks on the quintic quotient, in the same box basis
for all spectra and witness matrices. -/
def innerMatrix (ε : ℝ) : Matrix (InnerIndex m n) (InnerIndex m n) ℝ :=
  ε ^ innerL m n • innerHermiteForm (concreteInnerPolynomial s Z) ε (innerBasis s Z ε)

theorem innerMatrix_symm (ε : ℝ) : (innerMatrix s Z ε).IsSymm := by
  apply Matrix.IsSymm.smul
  apply weightedHermite_isSymm
  ext i j
  simp only [transpose_apply, of_apply]
  rw [show innerWeights 1 ε (powerPerturbation (concreteInnerPolynomial s Z) 5 ε) j i =
      innerWeights 1 ε (powerPerturbation (concreteInnerPolynomial s Z) 5 ε) i j from
    congrFun (congrFun (Matrix.isSymm_diagonal _) i) j]

@[instance_reducible] def innerPoints (ε : ℝ) :=
  stationaryFintype 5 (innerQuinticTail (concreteInnerPolynomial s Z) ε)
    (innerQuinticTail_degree _ (degree_concreteInnerPolynomial s Z) ε)

theorem innerMatrix_signature (ε : ℝ) (hε : 0 < ε) :
    letI := innerPoints s Z ε
    matrixSignature (innerMatrix s Z ε) =
      ∑ x : StationaryPoint 5 (innerQuinticTail (concreteInnerPolynomial s Z) ε),
        (1 + coeffSign (ε - MvPolynomial.eval x.val
          (powerPerturbation (concreteInnerPolynomial s Z) 5 ε))) := by
  let _ := innerPoints s Z ε
  rw [innerMatrix, matrixSignature_scale _ (pow_pos hε _), innerHermiteForm,
    weightedHermite_sum_stationary_points _ _
      (innerQuinticTail_degree _ (degree_concreteInnerPolynomial s Z) ε)]
  simp_rw [innerWeights_evaluation, matrixSignature_diagonal, Fin.sum_univ_two]
  simp [coeffSign]

theorem innerMatrix_signature_bounds (ε : ℝ) (hε : 0 < ε) :
    0 ≤ matrixSignature (innerMatrix s Z ε) ∧
    matrixSignature (innerMatrix s Z ε) ≤ (innerT m n : ℤ) := by
  refine ⟨?_, matrixSignature_le_card _⟩
  rw [innerMatrix_signature s Z ε hε]
  exact Finset.sum_nonneg fun _ _ => coeffSign_add_one_nonneg _

theorem innerMatrix_cutoff_of_nonneg (hs : ∀ i, 0 ≤ s i) (hZ : matrixMass Z ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    matrixSignature (innerMatrix s Z ε) = 0 ↔
      ∀ x, ε < MvPolynomial.eval x (powerPerturbation (concreteInnerPolynomial s Z) 5 ε) := by
  let _ := innerPoints s Z ε
  rw [innerMatrix, matrixSignature_scale _ (pow_pos hε _)]
  exact concreteInnerHermite_zero_iff_of_nonneg s hs Z hZ ε hε _

theorem innerMatrix_cutoff (hs : ProbabilitySpectrum s) (hZ : matrixMass Z ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    matrixSignature (innerMatrix s Z ε) = 0 ↔
      ∀ x, ε < MvPolynomial.eval x (powerPerturbation (concreteInnerPolynomial s Z) 5 ε) :=
  innerMatrix_cutoff_of_nonneg s Z hs.1 hZ ε hε

/-- At every positive cutoff, signature zero already yields a uniform
strict separating gap. A product attaining equality prevents it. -/
theorem productGap_of_innerMatrix_zero_of_nonneg (hs : ∀ i, 0 ≤ s i) (hZ : matrixMass Z ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (h : matrixSignature (innerMatrix s Z ε) = 0) :
    productGap s Z := by
  refine ⟨spectralWitnessValue s Z - ε/2, ?_, by linarith⟩
  intro a b ha hb
  have hx := (innerMatrix_cutoff_of_nonneg s Z hs hZ ε hε).mp h (packProductCoordinates a b)
  have hbnd := mul_le_mul_of_nonneg_left (packed_product_sixth a b ha hb)
    (show (0 : ℝ) ≤ ε / 6 by positivity)
  rw [powerPerturbation, map_add, map_mul, eval_C, map_sum, eval_concreteInnerPolynomial] at hx
  simp only [map_pow, eval_X] at hx
  unfold IsUnitVector at ha hb
  rw [ha,hb,innerValue] at hx
  norm_num at hx
  linarith

theorem productGap_of_innerMatrix_zero (hs : ProbabilitySpectrum s) (hZ : matrixMass Z ≤ 1)
    (ε : ℝ) (hε : 0 < ε) (h : matrixSignature (innerMatrix s Z ε) = 0) :
    productGap s Z :=
  productGap_of_innerMatrix_zero_of_nonneg s Z hs.1 hZ ε hε h

theorem eventually_innerMatrix_zero_iff_of_nonneg (hs : ∀ i, 0 ≤ s i) (hZ : matrixMass Z ≤ 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (innerMatrix s Z ε) = 0 ↔ productGap s Z := by
  by_cases hg : productGap s Z
  · obtain ⟨c,hc,hgap⟩ := hg
    obtain ⟨δ,hδ,hbound⟩ := concreteInner_positive_gap s Z c
      (fun a b ha hb => (hc a b ha hb).le) hgap
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
      with ε hε he
    refine iff_of_true ((innerMatrix_cutoff_of_nonneg s Z hs hZ ε hε).mpr ?_) ⟨c,hc,hgap⟩
    intro x
    exact lt_of_lt_of_le (show ε < δ from he) ((hbound x).trans
      (eval_sextic_ge _ _ (show 0 < ε from hε).le _))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ⟨productGap_of_innerMatrix_zero_of_nonneg s Z hs hZ ε hε, fun h => (hg h).elim⟩

theorem eventually_innerMatrix_zero_iff (hs : ProbabilitySpectrum s) (hZ : matrixMass Z ≤ 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (innerMatrix s Z ε) = 0 ↔ productGap s Z :=
  eventually_innerMatrix_zero_iff_of_nonneg s Z hs.1 hZ

theorem not_absolutelySeparable_iff_innerMatrix (hs : ProbabilitySpectrum s) :
    ¬ AbsolutelySeparable s ↔ ∃ Z : PairOperator m n, matrixMass Z < 1 ∧
      ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (innerMatrix s Z ε) = 0 := by
  rw [not_absolutelySeparable_iff_nonempty_open_witnesses s hs]
  constructor
  · rintro ⟨Z,hZ,hg⟩
    exact ⟨Z,hZ,(eventually_innerMatrix_zero_iff s Z hs hZ.le).mono fun _ h => h.mpr hg⟩
  · rintro ⟨Z,hZ,h⟩
    obtain ⟨ε,he,heq⟩ := (h.and (eventually_innerMatrix_zero_iff s Z hs hZ.le)).exists
    exact ⟨Z,hZ,heq.mp he⟩

end Vienna15
