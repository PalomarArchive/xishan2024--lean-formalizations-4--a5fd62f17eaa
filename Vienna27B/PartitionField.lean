module

public import Vienna27B.PartitionPair

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace Vienna27B

/-- The ordered arcs after cutting the circle at zero. Half-open intervals
avoid ambiguity in the associated matrix field. -/
structure OrderedArcs (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  lower_nonneg : ∀ i, 0 ≤ lower i
  upper_le_one : ∀ i, upper i ≤ 1
  ordered : ∀ i j, i < j → upper i ≤ lower j
  cover : ∀ x ∈ Ioc (0 : ℝ) 1, ∃! i, x ∈ Ioc (lower i) (upper i)

def OrderedArcs.interval {d : ℕ} (A : OrderedArcs d) (i : Fin d) : Set ℝ :=
  Ioc (A.lower i) (A.upper i)

theorem OrderedArcs.interval_subset {d : ℕ} (A : OrderedArcs d) (i : Fin d) :
    A.interval i ⊆ Ioc (0 : ℝ) 1 :=
  fun _ h => ⟨(A.lower_nonneg i).trans_lt h.1,h.2.trans (A.upper_le_one i)⟩

theorem OrderedArcs.mem_interval_unique {d : ℕ} (A : OrderedArcs d) {x : ℝ} {i j : Fin d}
    (hi : x ∈ A.interval i) (hj : x ∈ A.interval j) : i = j := by
  obtain ⟨k,_,hk⟩ := A.cover x (A.interval_subset i hi)
  exact (hk i hi).trans (hk j hj).symm

/-- The matrix field on the circle for a fixed strategy and partition. -/
def steppedTransportField {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d) (x : ℝ) :
    Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ :=
  phase (-(Real.pi*x/2)) •
    ∑ i : Fin d, (A.interval i).indicator (fun _ => (FourierTransport P i)ᴴ) x

theorem steppedTransportField_apply {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d)
    {x : ℝ} (i : Fin d) (hi : x ∈ A.interval i) :
    steppedTransportField A P x = phase (-(Real.pi*x/2)) • (FourierTransport P i)ᴴ := by
  unfold steppedTransportField
  congr 1
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hj
    exact indicator_of_notMem (fun hj' => hj (A.mem_interval_unique hj' hi)) _
  · simp

/-- Fixed support field used as the reference in the Abel subtraction. -/
def steppedReferenceField {n d : ℕ} (P : Strategy n d) (j : Fin d) (x : ℝ) :
    Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ :=
  phase (-(Real.pi*x/2)) • FourierSupport P j

private theorem trace_covariance_adjoint_flip {I : Type*} [Fintype I]
    (X Y : Matrix I I ℂ) : (X * Yᴴ).trace = star ((Xᴴ * Y).trace) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-- Exact covariance after subtracting the fixed-rank reference, on
an ordered pair of arcs. In particular the diagonal arc term vanishes. -/
theorem steppedTransport_covariance_sub {n d : ℕ} (hn : 0 < n) (A : OrderedArcs d)
    (P : Strategy n d) (j₀ i j : Fin d) {s t : ℝ} (hs : s ∈ A.interval i) (ht : t ∈ A.interval j) :
    (((steppedTransportField A P s)ᴴ * steppedTransportField A P t).trace -
      ((steppedReferenceField P j₀ s)ᴴ * steppedReferenceField P j₀ t).trace) / (4*n) =
      (star (normalizedCorrelation P i j)-1) * phase (-(Real.pi*(t-s)/2)) := by
  rw [steppedTransportField_apply A P i hs, steppedTransportField_apply A P j ht]
  unfold steppedReferenceField
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [trace_covariance_adjoint_flip, (FourierSupport_positive P j₀).isHermitian.eq,
    FourierSupport_sq, FourierSupport_trace]
  have hphase : star (phase (-(Real.pi*s/2)))*phase (-(Real.pi*t/2)) =
      phase (-(Real.pi*(t-s)/2)) := by
    rw [phase_star, ← phase_add]
    congr 1
    ring
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold normalizedCorrelation
  simp only [star_div₀, star_mul', star_ofNat, star_natCast, ← mul_assoc]
  rw [show phase (-(Real.pi*t/2)) * star (phase (-(Real.pi*s/2))) =
      phase (-(Real.pi*(t-s)/2)) by rw [mul_comm, hphase]]
  field_simp

theorem normalizedCorrelation_diagonal {n d : ℕ} (hn : 0 < n) (P : Strategy n d) (j : Fin d) :
    normalizedCorrelation P j j = 1 := by
  unfold normalizedCorrelation
  rw [FourierTransport_star_mul, FourierSupport_trace, div_self]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  exact mul_ne_zero (by norm_num) hn'

private theorem negativeAbelKernel_star (r x : ℝ) :
    negativeAbelKernel r (-x) = star (negativeAbelKernel r x) := by
  unfold negativeAbelKernel
  have hr : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal _
  simp only [star_div₀, star_mul', star_sub, star_one, hr, phase_star]
  rw [show 2*Real.pi*(-x) = -(2*Real.pi*x) by ring]

theorem weightedTwisted_swap (z : ℂ) (r x : ℝ) :
    weightedTwisted (star z) r (-x) = star (weightedTwisted z r x) := by
  unfold weightedTwisted twistedNegativeKernel
  simp only [negativeAbelKernel_star, star_sub, star_one, star_mul', star_star, phase_star]
  congr 3; ring

theorem steppedTransport_diagonal_kernel_zero {n d : ℕ} (hn : 0 < n)
    (P : Strategy n d) (j : Fin d) (r x : ℝ) :
    weightedTwisted (normalizedCorrelation P j j) r x = 0 := by
  rw [normalizedCorrelation_diagonal hn]
  simp [weightedTwisted]


/-- Real boundary contribution of the strictly ordered pairs in a partition. -/
theorem tendsto_orderedArcs_pairSum {d : ℕ} (A : OrderedArcs d)
    (z : Fin d → Fin d → ℂ) :
    Tendsto (fun r : ℝ => ∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
      2 * (∫ p, rectangleDifferenceIntegrand (A.lower i) (A.upper i)
        (A.lower j) (A.upper j) (weightedTwisted (z i j) r) p
        ∂(volume : Measure ℝ).prod volume).re) (𝓝[Iio 1] 1)
      (𝓝 (∑ i : Fin d, ∑ j ∈ Finset.Ioi i,
        ∫ x in Ioo (0 : ℝ) 1,
          rectangleSectionLength (A.lower i) (A.upper i) (A.lower j) (A.upper j) x *
            (((Real.cos (Real.pi*x/2))⁻¹ * (1-(z i j).re) +
              (Real.cos (Real.pi*(1-x)/2))⁻¹ * (z i j).im)/2))) := by
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j hj
  exact tendsto_rectanglePair_real (z i j) (A.lower_nonneg i)
    (A.ordered i j (Finset.mem_Ioi.mp hj)) (A.upper_le_one j)

end Vienna27B
