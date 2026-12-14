module

public import Vienna15.LeadingWitness

@[expose] public section

noncomputable section
open Set Filter Metric MvPolynomial
open scoped Classical Topology
namespace Vienna15
variable {m n : ℕ} (s : LocalPair m n → ℝ)
  (g : GIndex m n) (p : Polynomial (RealWitnessPoly m n))
  (hl : ∀ l < g.1.val, coefficientAfterSpectrum s l = 0)
  (hf : coefficientAfterSpectrum s g.1 = Polynomial.X ^ g.2.val * p)
  (hp : p.coeff 0 = realG s g.1 g.2)

include hl hf hp in
theorem local_signature_constant {x : WitnessCoordinate m n → ℝ}
    (hx : MvPolynomial.eval x (realG s g.1 g.2) ≠ 0) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ᶠ ε : ℝ in 𝓝[>] 0,
      matrixSignature (innerMatrix s (unpackWitness x) ε) =
      matrixSignature (innerMatrix s (unpackWitness y) ε) := by
  have ho := isOpen_ne_fun (continuous_polynomial_evaluation (realG s g.1 g.2))
    (continuous_const (y := (0 : ℝ)))
  obtain ⟨r,hr,hrg⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  let K := closedBall x r
  have hk : x ∈ K := mem_closedBall_self hr.le
  let : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x r)
  let : PreconnectedSpace K :=
    isPreconnected_iff_preconnectedSpace.mp (convex_closedBall x r).isPreconnected
  let : Nonempty K := ⟨⟨x,hk⟩⟩
  obtain ⟨δ,hδ,hu⟩ := uniform_matrix_inertia
    (fun ε (z : K) => evaluatedH s ε z.val) g.1 g.2 p.natDegree
    (fun l z => MvPolynomial.eval z.val (p.coeff l))
    (fun ε i j => (continuous_polynomial_evaluation (witnessMatrix s ε i j)).comp
      continuous_subtype_val)
    (fun ε z => evaluatedH_symm s ε z.val)
    (fun l => (continuous_polynomial_evaluation (p.coeff l)).comp continuous_subtype_val)
    (fun z => by rw [hp]; exact hrg z.property)
    (fun ε z l h => by rw [evaluatedH_coeff, hl l h, Polynomial.eval₂_zero])
    (fun ε z => evaluatedH_factor s ε z.val _ _ p hf)
  refine ⟨K,closedBall_mem_nhds x hr,fun y hy => ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with ε he hd
  have hε : 0 < ε := he
  have h := hu ε hε hd ⟨x,hk⟩ ⟨y,hy⟩
  have hh : matrixSignature (evaluatedH s ε x) = matrixSignature (evaluatedH s ε y) := by
    rw [matrixSignature, matrixSignature, h.1, h.2]
  rwa [evaluatedH, evaluatedH, eval_witnessMatrix s x hε.ne',
    eval_witnessMatrix s y hε.ne'] at hh

def samplingRegion :=
  omegaSet s ∩ {x | MvPolynomial.eval x (realG s g.1 g.2) ≠ 0}

theorem samplingRegion_open : IsOpen (samplingRegion s g) :=
  (isOpen_omegaSet s).inter (isOpen_ne_fun
    (continuous_polynomial_evaluation (realG s g.1 g.2)) continuous_const)

theorem samplingRegion_compact_closure : IsCompact (closure (samplingRegion s g)) := by
  refine (isCompact_closedBall 0 1).of_isClosed_subset isClosed_closure
    (closure_minimal ?_ isClosed_closedBall)
  intro z hz
  have h := hz.1.1
  rw [witness_mass_coordinates] at h
  rw [mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  have hsq := Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Pi.zero_apply, dist_zero_right, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

include hl hf hp in
theorem outerObjective_frontier_of_nonneg (hs : ∀ i, 0 ≤ s i)
    (x : WitnessCoordinate m n → ℝ) (hx : x ∈ frontier (samplingRegion s g)) :
    MvPolynomial.eval x (outerObjective s g) = 0 := by
  rw [(samplingRegion_open s g).frontier_eq] at hx
  rw [outerObjective, map_mul, map_pow, eval_ballWeight]
  by_cases hG : MvPolynomial.eval x (realG s g.1 g.2) = 0
  · rw [hG, zero_pow (by decide : 2 ≠ 0), mul_zero]
  have hb : closure (samplingRegion s g) ⊆
      {z | (0 : ℝ) ≤ MvPolynomial.eval z (ballWeight m n)} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_polynomial_evaluation _))
    intro z hz
    change 0 ≤ MvPolynomial.eval z (ballWeight m n)
    rw [eval_ballWeight]
    exact sub_nonneg.mpr hz.1.1.le
  have hw : 0 ≤ MvPolynomial.eval x (ballWeight m n) := hb hx.1
  rw [eval_ballWeight] at hw
  rcases hw.eq_or_lt with h | h
  · rw [← h, zero_mul]
  obtain ⟨V,hV,hc⟩ := local_signature_constant s g p hl hf hp hG
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp hx.1 V hV
  have hm := sub_pos.mp h
  obtain ⟨ε,he,hxε,hyε⟩ := ((hc y hy).and
    ((eventually_innerMatrix_zero_iff_of_nonneg s (unpackWitness x) hs hm.le).and
      (eventually_innerMatrix_zero_iff_of_nonneg s (unpackWitness y) hs hy'.1.1.le))).exists
  exact (hx.2 ⟨⟨hm,hxε.mp (he.trans (hyε.mpr hy'.1.2))⟩,hG⟩).elim

include hl hf hp in
theorem outerObjective_frontier (hs : ProbabilitySpectrum s)
    (x : WitnessCoordinate m n → ℝ) (hx : x ∈ frontier (samplingRegion s g)) :
    MvPolynomial.eval x (outerObjective s g) = 0 :=
  outerObjective_frontier_of_nonneg s g p hl hf hp hs.1 x hx

/-- A strict separating witness produces a sampled strict witness for all
sufficiently small positive outer perturbations. -/
theorem eventually_totalOuterCount_pos_of_nonneg (hs : ∀ i, 0 ≤ s i)
    (h : (omegaSet s).Nonempty) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < totalOuterCount s η := by
  obtain ⟨g,p,hl,hf,hp,hg⟩ := exists_leading_witness s
  obtain ⟨x,hx,hxg⟩ := nonzero_on_open _ hg (isOpen_omegaSet s) h
  have hd : 0 < MvPolynomial.eval x (outerObjective s g) := by
    rw [outerObjective, map_mul, map_pow, eval_ballWeight]
    exact mul_pos (sub_pos.mpr hx.1) (sq_pos_of_ne_zero hxg)
  have hq : Even (outerQ m n + 1) := ⟨2 * innerD m n + 2, by unfold outerQ; omega⟩
  obtain ⟨δ,hδ,hu⟩ := exists_outer_stationary (outerObjective s g) (outerQ m n) hq
    (samplingRegion_open s g) (samplingRegion_compact_closure s g)
    (outerObjective_frontier_of_nonneg s g p hl hf hp hs) ⟨hx,hxg⟩ hd
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)]
    with η hη hηδ
  obtain ⟨y,hy,hr⟩ := hu η hη hηδ
  exact (totalOuterCount_pos s η).mpr ⟨g,⟨y,hr⟩,hy.1⟩

theorem eventually_totalOuterCount_pos (hs : ProbabilitySpectrum s)
    (h : ¬ AbsolutelySeparable s) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < totalOuterCount s η :=
  eventually_totalOuterCount_pos_of_nonneg s hs.1 ((not_absolutelySeparable_iff_omega s hs).mp h)

end Vienna15
