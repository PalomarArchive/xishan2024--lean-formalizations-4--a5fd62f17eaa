module

public import Vienna15.GeneralizedRobustness
public import Vienna15.WitnessCoordinates

@[expose] public section

noncomputable section
open Matrix Set Metric
open scoped ComplexOrder
namespace Vienna15
variable {m n : ℕ}

theorem trace_gram_mass (Z : PairOperator m n) :
    (Z * Zᴴ).trace = (matrixMass Z : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.mul_conj, matrixMass]

theorem compact_mass_bound (m n : ℕ) (r : ℝ) :
    IsCompact {Z : PairOperator m n | matrixMass Z ≤ r} := by
  refine ((isCompact_closedBall 0 (Real.sqrt r)).image (continuous_unpackWitness m n)).of_isClosed_subset
    (isClosed_le (show Continuous (matrixMass : PairOperator m n → ℝ) from
      continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
        Complex.continuous_normSq.comp (continuous_id.matrix_elem i j)))) continuous_const) ?_
  intro Z hZ
  refine ⟨packWitness Z, ?_,unpack_packWitness Z⟩
  have h : ∑ i, packWitness Z i ^ 2 ≤ r := by
    rw [← witness_mass_coordinates, unpack_packWitness]
    exact hZ
  rw [mem_closedBall, dist_pi_le_iff (Real.sqrt_nonneg _)]
  intro i
  have hi := (Finset.single_le_sum (f := fun j => packWitness Z j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hi

def dualWitnesses (m n : ℕ) : Set (PairOperator m n) :=
  {X | X.PosSemidef ∧ ProductBound X 1}

theorem identity_dual (m n : ℕ) : (1 : PairOperator m n) ∈ dualWitnesses m n := by
  refine ⟨PosSemidef.one,fun a b ha hb => ?_⟩
  rw [traceFunctional_apply, one_mul, pureProductProjector_trace_one a b ha hb]
  exact le_rfl

theorem compact_dualWitnesses (m n : ℕ) : IsCompact (dualWitnesses m n) := by
  have hc : Continuous (fun Z : PairOperator m n => Z * Zᴴ) :=
    continuous_id.matrix_mul continuous_id.matrix_conjTranspose
  refine ((compact_mass_bound m n (↑(m*n))).image hc).of_isClosed_subset ?_ ?_
  · rw [dualWitnesses, ofPred_and]
    apply IsClosed.inter (psd_cone_closed m n)
    simp only [ProductBound, ofPred_forall]
    refine isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact Complex.continuous_re.comp (continuous_id.matrix_mul
      (continuous_const (y := pureProductProjector a b))).matrix_trace
  · intro X hx
    obtain ⟨Z,hz,he⟩ := psd_exists_hermitian_square _ hx.1
    have he' : Z * Zᴴ = X := by rw [hz, ← he]
    refine ⟨Z,?_,he'⟩
    have hh := hx.2.trace_le
    rw [← he', trace_gram_mass, Complex.ofReal_re, mul_one] at hh
    exact hh

theorem compact_globalUnitary (m n : ℕ) :
    IsCompact {U : PairOperator m n | U ∈ GlobalUnitary m n} := by
  refine (compact_mass_bound m n (↑(m*n))).of_isClosed_subset ?_ ?_
  · simp only [GlobalUnitary, mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_conjTranspose) continuous_const
  · intro U hu
    have he : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hu
    have ht := trace_gram_mass U
    rw [he, trace_one, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      ← Complex.ofReal_natCast] at ht
    exact (Complex.ofReal_injective ht).symm.le

theorem continuous_orbitState (s : LocalPair m n → ℝ) : Continuous (orbitState s) :=
  (continuous_subtype_val.matrix_mul continuous_const).matrix_mul
    continuous_subtype_val.matrix_conjTranspose

theorem SeparableMajorant.of_dual_le [Nonempty (LocalPair m n)] (ρ : PairOperator m n) (hρ : ρ.IsHermitian)
    {t : ℝ} (ht : 0 < t) (h : ∀ X ∈ dualWitnesses m n, traceFunctional X ρ ≤ t) :
    SeparableMajorant ρ t := by
  apply (separableMajorant_iff ρ hρ t ht).mpr
  intro X c hx hc
  by_cases he : X = 0
  · subst X
    obtain ⟨i⟩ := ‹Nonempty (LocalPair m n)›
    have hh := hc _ _ (basisVector_unit i.1) (basisVector_unit i.2)
    simp [traceFunctional_apply] at hh ⊢
    exact mul_nonneg ht.le hh
  have hp := hc.pos_of_ne_zero hx he
  have hmem : c⁻¹ • X ∈ dualWitnesses m n := by
    refine ⟨hx.smul (inv_nonneg.mpr hp.le),fun a b ha hb => ?_⟩
    rw [traceFunctional_smul_left, inv_mul_le_iff₀ hp, mul_one]
    exact hc a b ha hb
  have hr := h _ hmem
  rw [traceFunctional_smul_left, inv_mul_le_iff₀ hp, mul_comm] at hr
  exact hr

variable (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)

include hs in
theorem spectrum_nonempty : Nonempty (LocalPair m n) := by
  apply Fintype.card_pos_iff.mp
  simpa [LocalPair] using spectrum_dim_pos s hs

include hs in
theorem orbit_expectation_bound (U : GlobalUnitary m n) {X : PairOperator m n}
    (hx : X.PosSemidef) {c : ℝ} (hc : ProductBound X c) (hc0 : 0 ≤ c) :
    traceFunctional X (orbitState s U) ≤ robustnessFactor s * c := by
  have hr := generalizedRobustness_nonneg (orbitState s U)
  exact ((orbit_optimal_majorant s hs U).bound (by linarith) hx hc).trans
    (mul_le_mul_of_nonneg_right (orbit_robustness_le_factor s hs U) hc0)

include hs in
theorem robustnessFactor_max :
    ∃ (X : PairOperator m n) (U : GlobalUnitary m n),
      X ∈ dualWitnesses m n ∧ traceFunctional X (orbitState s U) = robustnessFactor s ∧
      1 + generalizedRobustness (orbitState s U) = robustnessFactor s := by
  let : Nonempty (LocalPair m n) := spectrum_nonempty s hs
  let : CompactSpace (GlobalUnitary m n) :=
    isCompact_iff_compactSpace.mp (compact_globalUnitary m n)
  let S := dualWitnesses m n ×ˢ (univ : Set (GlobalUnitary m n))
  let f := fun p : PairOperator m n × GlobalUnitary m n => traceFunctional p.1 (orbitState s p.2)
  have hc : Continuous f := Complex.continuous_re.comp
    (continuous_fst.matrix_mul ((continuous_orbitState s).comp continuous_snd)).matrix_trace
  obtain ⟨⟨X,U⟩,hx,hm⟩ := ((compact_dualWitnesses m n).prod
    (isCompact_univ (X := GlobalUnitary m n))).exists_isMaxOn
      (show S.Nonempty from ⟨(1,1),identity_dual m n,mem_univ _⟩) hc.continuousOn
  let t := traceFunctional X (orbitState s U)
  have hmax (Y : PairOperator m n) (hy : Y ∈ dualWitnesses m n) (V : GlobalUnitary m n) :
      traceFunctional Y (orbitState s V) ≤ t := hm (a := (Y,V)) ⟨hy,mem_univ _⟩
  have ht := hmax 1 (identity_dual m n) U
  rw [traceFunctional_apply, Matrix.one_mul, show (orbitState s U).trace = 1 from
    orbit_trace_one s hs U, Complex.one_re] at ht
  have hle : robustnessFactor s ≤ t := by
    apply robustnessFactor_le
    intro V
    have hp := orbitState_psd s hs V
    exact robustness_le_of_majorant hp (orbit_trace_one s hs V) ht
      (SeparableMajorant.of_dual_le _ hp.isHermitian (zero_lt_one.trans_le ht)
        fun Y hy => hmax Y hy V)
  have hh := (orbit_optimal_majorant s hs U).bound
    (add_nonneg zero_le_one (generalizedRobustness_nonneg _)) hx.1.1 hx.1.2
  rw [mul_one] at hh
  have hl := orbit_robustness_le_factor s hs U
  exact ⟨X,U,hx.1,le_antisymm (hh.trans hl) hle,le_antisymm hl (hle.trans hh)⟩

end Vienna15
