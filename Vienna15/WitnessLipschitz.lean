module

public import Vienna15.GridRounding
public import Vienna15.InnerCoercivity

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder
namespace Vienna15
variable {m n : ℕ}

theorem sqrt_mass_sub_le (A B : PairOperator m n) :
    |Real.sqrt (matrixMass A) - Real.sqrt (matrixMass B)| ≤ Real.sqrt (matrixMass (A - B)) := by
  let v (W : PairOperator m n) : EuclideanSpace ℂ (LocalPair m n × LocalPair m n) :=
    WithLp.toLp 2 (fun i => W i.1 i.2)
  have h (W : PairOperator m n) : Real.sqrt (matrixMass W) = ‖v W‖ := by
    rw [EuclideanSpace.norm_eq, Fintype.sum_prod_type]
    simp only [v, matrixMass, Complex.normSq_eq_norm_sq]
  rw [h, h, h]
  exact abs_norm_sub_norm_le (v A) (v B)

theorem gram_expectation_mass (Z W : PairOperator m n) (hw : Wᴴ = W) :
    traceFunctional (Z * Zᴴ) (W * W) = matrixMass (W * Z) := by
  have he : (Z * Zᴴ * (W * W)).trace = (W * Z * (W * Z)ᴴ).trace := by
    rw [conjTranspose_mul, hw, ← Matrix.mul_assoc (Z * Zᴴ), trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [traceFunctional_apply, he, trace_gram_mass, Complex.ofReal_re]

theorem sqrt_expectation_lipschitz (A B : PairOperator m n)
    {ρ : PairOperator m n} (hp : ρ.PosSemidef)
    (hb : traceFunctional ((A-B) * (A-B)ᴴ) ρ ≤ matrixMass (A-B)) :
    |Real.sqrt (traceFunctional (A * Aᴴ) ρ) - Real.sqrt (traceFunctional (B * Bᴴ) ρ)| ≤
      Real.sqrt (matrixMass (A - B)) := by
  obtain ⟨W,hw,rfl⟩ := psd_exists_hermitian_square ρ hp
  rw [gram_expectation_mass A W hw, gram_expectation_mass B W hw]
  rw [gram_expectation_mass _ W hw, Matrix.mul_sub] at hb
  exact (sqrt_mass_sub_le _ _).trans (Real.sqrt_le_sqrt hb)

theorem sqrt_orbit_lipschitz (A B : PairOperator m n)
    (s : LocalPair m n → ℝ) (hs : ProbabilitySpectrum s) (U : GlobalUnitary m n) :
    |Real.sqrt (traceFunctional (A * Aᴴ) (orbitState s U)) -
      Real.sqrt (traceFunctional (B * Bᴴ) (orbitState s U))| ≤
        Real.sqrt (matrixMass (A - B)) := by
  apply sqrt_expectation_lipschitz A B (orbitState_psd s hs U)
  have h := orbitState_expectation_le_trace s hs U (posSemidef_self_mul_conjTranspose (A-B))
  rwa [trace_gram_mass, Complex.ofReal_re] at h

theorem sqrt_product_lipschitz (A B : PairOperator m n)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : IsUnitVector a) (hb : IsUnitVector b) :
    |Real.sqrt (traceFunctional (A * Aᴴ) (pureProductProjector a b)) -
      Real.sqrt (traceFunctional (B * Bᴴ) (pureProductProjector a b))| ≤
        Real.sqrt (matrixMass (A - B)) := by
  apply sqrt_expectation_lipschitz A B (posSemidef_vecMulVec_self_star (productVector a b))
  have h := traceFunctional_gram_product_bound (A-B) a b
  unfold IsUnitVector at ha hb
  rwa [ha,hb,one_mul,mul_one] at h

theorem approximate_dual_factor {k : ℕ} (hk : 1 ≤ k) (hd : 0 < m*n)
    (Z : PairOperator m n) (hz : 0 < matrixMass Z) (hb : matrixMass Z ≤ ↑(m*n)) :
    ∃ (A : MomentGrid m n k) (r : ℝ), 0 < r ∧ (∀ i, gridMatrix A i none = 0) ∧
      Real.sqrt (matrixMass (Z - r • gridSquare A)) ≤ 1 / (4 * k) := by
  let a := Real.sqrt (matrixMass Z)
  let d : ℝ := ↑(m*n)
  have ha : 0 < a := Real.sqrt_pos.mpr hz
  have ha2 : a^2 = matrixMass Z := Real.sq_sqrt hz.le
  have hd1 : 1 ≤ d := by unfold d; exact_mod_cast hd
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have had : a ≤ d := (sq_le_sq₀ ha.le hd0.le).mp
    (ha2.trans_le (hb.trans (by nlinarith)))
  have hh : matrixMass (a⁻¹ • Z) = 1 := by
    rw [matrixMass_smul, inv_pow, ha2, inv_mul_cancel₀ hz.ne']
  obtain ⟨A,hA,he⟩ := exists_grid_approximation _ hh hd hk
  let c := (gridRadius (m*n) k : ℝ)⁻¹
  have hc : 0 < c := by unfold c gridRadius; positivity
  refine ⟨A,a*c,mul_pos ha hc,hA,?_⟩
  have heq : Z - (a*c) • gridSquare A = a • (a⁻¹ • Z - c • gridSquare A) := by
    rw [smul_sub, smul_inv_smul₀ ha.ne', smul_smul]
  rw [heq, matrixMass_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  refine (mul_le_mul_of_nonneg_left he ha.le).trans ?_
  change a * (1 / (4 * d * k)) ≤ 1 / (4 * k)
  refine (mul_le_mul_of_nonneg_right had (by positivity : 0 ≤ 1 / (4 * d * k))).trans_eq ?_
  field_simp

end Vienna15
