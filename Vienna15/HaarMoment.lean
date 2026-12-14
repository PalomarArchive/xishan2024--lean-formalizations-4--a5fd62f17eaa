module

public import Vienna15.HaarTensor

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical ComplexOrder
namespace Vienna15

variable {m n : ℕ} (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s)
  (X : PairOperator m n) (hx : X.PosSemidef)

def haarMoment (k : ℕ) :=
  ∫ U, (traceFunctional X (orbitState s U)) ^ k ∂unitaryHaar m n

def orbitSupport : ℝ :=
  sSup (Set.range fun U => traceFunctional X (orbitState s U))

theorem continuous_orbit_expectation :
    Continuous (fun U => traceFunctional X (orbitState s U)) :=
  Complex.continuous_re.comp (continuous_const.matrix_mul (continuous_orbitState s)).matrix_trace

theorem orbitSupport_max :
    (∀ V, traceFunctional X (orbitState s V) ≤ orbitSupport s X) ∧
    ∃ U, traceFunctional X (orbitState s U) = orbitSupport s X := by
  obtain ⟨U,_,hu⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_orbit_expectation s X).continuousOn
  have he : orbitSupport s X = traceFunctional X (orbitState s U) := by
    apply IsGreatest.csSup_eq
    exact ⟨⟨U,rfl⟩,by rintro _ ⟨V,rfl⟩; exact hu (Set.mem_univ V)⟩
  rw [he]
  exact ⟨fun V => hu (Set.mem_univ V),U,rfl⟩

include hs hx

theorem haarMoment_pointwise (U : GlobalUnitary m n) (k : ℕ) :
    traceFunctional X (orbitState s U) ^ k ≤ momentB m n k * haarMoment s X k := by
  obtain ⟨A,ha,he⟩ := psd_exists_hermitian_square X hx
  have hd : (diagonal (fun i => (s i : ℂ))).PosSemidef :=
    posSemidef_diagonal_iff.mpr fun i => RCLike.ofReal_nonneg.mpr (hs.1 i)
  obtain ⟨B,hb,hb'⟩ := psd_exists_hermitian_square _ hd
  have ht (V : GlobalUnitary m n) :
      traceFunctional X (orbitState s V) = matrixMass (A * V.val * B) := by
    have hv : orbitState s V = (V.val * B) * (V.val * B)ᴴ := by
      rw [orbitState, hb', conjTranspose_mul, hb]
      simp only [Matrix.mul_assoc]
    rw [he, hv, traceFunctional_apply, trace_mul_comm, ← traceFunctional_apply,
      gram_expectation_mass _ A ha, Matrix.mul_assoc]
  simp_rw [haarMoment, ht]
  exact haar_matrixMass_bound A B U k

theorem haarMoment_nonneg (k : ℕ) : 0 ≤ haarMoment s X k :=
  integral_nonneg fun U => pow_nonneg (psd_trace_nonneg hx (orbitState_psd s hs U)) _

theorem haarMoment_le (k : ℕ) {p : ℝ}
    (h : ∀ U, traceFunctional X (orbitState s U) ≤ p) :
    haarMoment s X k ≤ p^k := by
  have hint : Integrable (fun U => traceFunctional X (orbitState s U) ^ k) (unitaryHaar m n) :=
    ((continuous_orbit_expectation s X).pow k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have ht := integral_mono hint (integrable_const (p^k)) fun U =>
    pow_le_pow_left₀ (psd_trace_nonneg hx (orbitState_psd s hs U)) (h U) k
  rw [integral_const, probReal_univ, one_smul] at ht
  exact ht

theorem haarMoment_bounds (k : ℕ) :
    orbitSupport s X ^ k / momentB m n k ≤ haarMoment s X k ∧
    haarMoment s X k ≤ orbitSupport s X ^ k := by
  obtain ⟨hp,U,he⟩ := orbitSupport_max s X
  have hb : (0 : ℝ) < momentB m n k := Nat.cast_pos.mpr
    (symmetricDimension_pos (pow_pos (spectrum_dim_pos s hs) _) _)
  refine ⟨(div_le_iff₀' hb).mpr ?_,haarMoment_le s hs X hx k hp⟩
  rw [← he]
  exact haarMoment_pointwise s hs X hx U k

end Vienna15
