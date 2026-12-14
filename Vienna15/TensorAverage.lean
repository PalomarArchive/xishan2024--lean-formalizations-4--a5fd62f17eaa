module

public import Vienna15.HaarMoment
public import Vienna15.YoungTrace

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical ComplexOrder
namespace Vienna15

variable {m n : ℕ} {α β γ : Type} (I : Type) [Fintype I] [DecidableEq I]

def unitaryMean (F : GlobalUnitary m n → Matrix α β ℂ) : Matrix α β ℂ :=
  Matrix.of fun i j => ∫ U, F U i j ∂unitaryHaar m n

theorem unitaryMean_mul [Fintype β] (F : GlobalUnitary m n → Matrix α β ℂ)
    (hF : Continuous F) (A : Matrix β γ ℂ) :
    unitaryMean (fun U => F U * A) = unitaryMean F * A := by
  ext i j
  simp only [unitaryMean, of_apply, mul_apply]
  rw [integral_finsetSum]
  · simp only [integral_mul_const]
  · exact fun l _ => ((hF.matrix_elem i l).mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem mul_unitaryMean [Fintype β] (A : Matrix α β ℂ) (F : GlobalUnitary m n → Matrix β γ ℂ)
    (hF : Continuous F) :
    unitaryMean (fun U => A * F U) = A * unitaryMean F := by
  ext i j
  simp only [unitaryMean, of_apply, mul_apply]
  rw [integral_finsetSum]
  · simp only [integral_const_mul]
  · exact fun l _ => (continuous_const.mul (hF.matrix_elem l j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem unitaryMean_trace [Fintype α] (F : GlobalUnitary m n → Matrix α α ℂ) (hF : Continuous F) :
    (unitaryMean F).trace = ∫ U, (F U).trace ∂unitaryHaar m n := by
  simp only [unitaryMean, Matrix.trace, diag_apply, of_apply]
  rw [integral_finsetSum _ (fun i _ => (hF.matrix_elem i i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _))]

theorem wordOperator_trace [Fintype α] (A : Matrix α α ℂ) :
    (wordOperator I A).trace = A.trace ^ Fintype.card I := by
  simpa only [Matrix.trace, diag_apply, wordOperator, of_apply, Finset.prod_const,
    Finset.card_univ] using (Fintype.prod_sum (fun (_ : I) (i : α) => A i i)).symm

variable (s : LocalPair m n → ℝ)

def orbitTensor (U : GlobalUnitary m n) := wordOperator I (orbitState s U)

omit [DecidableEq I] in
theorem continuous_orbitTensor : Continuous (orbitTensor I s) :=
  continuous_matrix fun v w => continuous_finsetProd _ fun i _ =>
    (continuous_orbitState s).matrix_elem (v i) (w i)

def tensorAverage := unitaryMean (orbitTensor I s)

theorem haarMoment_trace (hs : ProbabilitySpectrum s) (X : PairOperator m n) (hx : X.PosSemidef) :
    (haarMoment s X (Fintype.card I) : ℂ) = (wordOperator I X * tensorAverage I s).trace := by
  rw [tensorAverage, ← mul_unitaryMean _ _ (continuous_orbitTensor I s),
    unitaryMean_trace _ (continuous_const.matrix_mul (continuous_orbitTensor I s)),
    haarMoment, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with U
  have he : (traceFunctional X (orbitState s U) : ℂ) = (X * orbitState s U).trace := by
    rw [traceFunctional_apply]
    apply Complex.conj_eq_iff_re.mp
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hx.isHermitian.eq,
      (orbitState_psd s hs U).isHermitian.eq, trace_mul_comm]
  rw [Complex.ofReal_pow, he, orbitTensor, ← wordOperator_mul, wordOperator_trace]

theorem tensorAverage_placePermutation (π : Equiv.Perm I) :
    placePermutation (LocalPair m n) π * tensorAverage I s =
      tensorAverage I s * placePermutation (LocalPair m n) π := by
  rw [tensorAverage, ← mul_unitaryMean _ _ (continuous_orbitTensor I s),
    ← unitaryMean_mul _ (continuous_orbitTensor I s)]
  exact congrArg unitaryMean (funext fun U => placePermutation_wordOperator π (orbitState s U))

theorem tensorAverage_unitary (V : GlobalUnitary m n) :
    wordOperator I V.val * tensorAverage I s = tensorAverage I s * wordOperator I V.val := by
  have he (U : GlobalUnitary m n) : V.val * orbitState s U = orbitState s (V * U) * V.val := by
    rw [orbitState, orbitState, show (V * U).val = V.val * U.val from rfl, conjTranspose_mul]
    simp only [Matrix.mul_assoc, show V.valᴴ * V.val = 1 from V.property.1, Matrix.mul_one]
  rw [tensorAverage, ← mul_unitaryMean _ _ (continuous_orbitTensor I s),
    ← unitaryMean_mul _ (continuous_orbitTensor I s)]
  ext i j
  simp only [unitaryMean, of_apply, orbitTensor, ← wordOperator_mul, he]
  exact integral_mul_left_eq_self
    (fun U => wordOperator I (orbitState s U * V.val) i j) V

end Vienna15
