module

public import Vienna15.WitnessLipschitz

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Vienna15

def gridDelta (k : ℕ) : ℝ := 1 / (4 * k)

theorem gridDelta_bounds {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ gridDelta k ∧ gridDelta k ≤ 1 := by
  have h : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold gridDelta
  exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem gridDelta_powers {k : ℕ} (hk : 1 ≤ k) :
    1/2 ≤ (1-gridDelta k)^(2*k) ∧ (1+gridDelta k)^(2*k) ≤ 2 := by
  obtain ⟨ha,hb⟩ := gridDelta_bounds hk
  have h : (1/2 : ℝ) ≤ (1-gridDelta k)^(2*k) := by
    have hc := one_add_mul_le_pow (show -2 ≤ -(gridDelta k) by linarith) (2*k)
    rw [← sub_eq_add_neg] at hc
    refine le_trans (le_of_eq ?_) hc
    unfold gridDelta
    push_cast
    field_simp
    ring
  refine ⟨h,?_⟩
  have hh : ((1-gridDelta k)*(1+gridDelta k))^(2*k) ≤ 1 :=
    pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hb) (by linarith)) (by nlinarith)
  rw [mul_pow] at hh
  have ht := mul_le_mul_of_nonneg_right h
    (show 0 ≤ (1+gridDelta k)^(2*k) by positivity)
  linarith

theorem rounded_expectation_power {k : ℕ} (hk : 1 ≤ k) {r x : ℝ} (hr : 1 ≤ r)
    (hx : 0 ≤ x) (h : Real.sqrt r - Real.sqrt x ≤ gridDelta k) :
    r^k ≤ 2 * x^k := by
  have hs : 1 ≤ Real.sqrt r := by simpa using Real.sqrt_le_sqrt hr
  have hr0 := zero_le_one.trans hr
  obtain ⟨ha,hb⟩ := gridDelta_bounds hk
  have hle : (1-gridDelta k)*Real.sqrt r ≤ Real.sqrt x := by nlinarith
  have hp := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hb)
    (Real.sqrt_nonneg r)) hle (2*k)
  rw [mul_pow, pow_mul (Real.sqrt r), pow_mul (Real.sqrt x), Real.sq_sqrt hr0,
    Real.sq_sqrt hx] at hp
  have ht := mul_le_mul_of_nonneg_right (gridDelta_powers hk).1 (pow_nonneg hr0 k)
  linarith

variable {m n k : ℕ}

def gridGram (A : MomentGrid m n k) : PairOperator m n :=
  fun i j => ∑ u : Option (LocalPair m n), GaussianInt.toComplex (gridMatrix A i u) *
    star (GaussianInt.toComplex (gridMatrix A j u))

theorem gridGram_psd (A : MomentGrid m n k) : (gridGram A).PosSemidef :=
  posSemidef_self_mul_conjTranspose
    (fun i u => GaussianInt.toComplex (gridMatrix A i u) :
      Matrix (LocalPair m n) (Option (LocalPair m n)) ℂ)

theorem gridGram_of_padded (A : MomentGrid m n k) (h : ∀ i, gridMatrix A i none = 0) :
    gridGram A = gridSquare A * (gridSquare A)ᴴ := by
  ext i j
  simp [gridGram, Fintype.sum_option, h, Matrix.mul_apply, gridSquare, Matrix.conjTranspose_apply]

theorem rounded_product_bound (Z W : PairOperator m n) (hz : ProductBound (Z * Zᴴ) 1)
    (he : Real.sqrt (matrixMass (Z - W)) ≤ gridDelta k) :
    ProductBound (W * Wᴴ) ((1 + gridDelta k)^2) := by
  intro a b ha hb
  have h := (sqrt_product_lipschitz Z W a b ha hb).trans he
  have hh := Real.sqrt_le_sqrt (hz a b ha hb)
  rw [Real.sqrt_one] at hh

  exact (Real.sqrt_le_iff.mp (show Real.sqrt
    (traceFunctional (W * Wᴴ) (pureProductProjector a b)) ≤ 1 + gridDelta k by
      linarith [(abs_le.mp h).1])).2

/-- A single Gaussian grid summand retains the factor of one quarter
for the kth power of the witness ratio. -/
theorem grid_ratio_lower (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) (hk : 1 ≤ k) :
    ∃ (A : MomentGrid m n k) (U : GlobalUnitary m n) (c : ℝ), 0 < c ∧
      ProductBound (gridGram A) c ∧
      (robustnessFactor s)^k * c^k ≤
        4 * (traceFunctional (gridGram A) (orbitState s U))^k := by
  obtain ⟨X,U,hx,ho,_⟩ := robustnessFactor_max s hs
  obtain ⟨Z,hz,hh⟩ := psd_exists_hermitian_square X hx.1
  have heq : Z * Zᴴ = X := by rw [hz, ← hh]
  have hr := one_le_robustnessFactor s hs
  have hm : traceFunctional X (orbitState s U) ≤ (X.trace).re :=
    orbitState_expectation_le_trace s hs U hx.1
  have hd := hx.2.trace_le
  rw [← heq, trace_gram_mass, Complex.ofReal_re, mul_one] at hd
  rw [ho, ← heq, trace_gram_mass, Complex.ofReal_re] at hm
  obtain ⟨A,r,hp,hA,herr⟩ := approximate_dual_factor hk (spectrum_dim_pos s hs) Z
    (zero_lt_one.trans_le (hr.trans hm)) hd
  let W := r • gridSquare A
  have hw : W * Wᴴ = r^2 • gridGram A := by
    rw [gridGram_of_padded A hA, ← witnessGram_smul]
  have hb := rounded_product_bound (k := k) Z W (heq.symm ▸ hx.2) herr
  have he := (sqrt_orbit_lipschitz Z W s hs U).trans herr
  rw [heq, ho] at he
  have hpow := rounded_expectation_power hk hr
    (psd_trace_nonneg (posSemidef_self_mul_conjTranspose W) (orbitState_psd s hs U))
    (abs_le.mp he).2
  rw [hw, traceFunctional_smul_left, mul_pow] at hpow
  let c := (1 + gridDelta k)^2 / r^2
  have hc : 0 < c := by unfold c gridDelta; positivity
  refine ⟨A,U,c,hc,?_,?_⟩
  · intro a b ha hbb
    have h := hb a b ha hbb
    rw [hw, traceFunctional_smul_left] at h
    exact (le_div_iff₀' (by positivity : 0 < r^2)).mpr h
  · have hmul := mul_le_mul_of_nonneg_left (gridDelta_powers hk).2
      (pow_nonneg (zero_le_one.trans hr) k)
    rw [pow_mul] at hmul
    unfold c
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith

end Vienna15
