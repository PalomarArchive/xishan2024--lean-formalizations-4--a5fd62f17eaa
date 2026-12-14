module
public import Vienna27B.SpectralPinching
public import Mathlib.Analysis.Fourier.AddCircle

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators

namespace Vienna27B

theorem steppedTransportField_entry_memLp {n d : ℕ} (A : OrderedArcs d)
    (P : Strategy n d) (i j : Fin 4 × (Fin d × Fin n)) (p : ENNReal) :
    MemLp (fun x => steppedTransportField A P x i j) p unitArcMeasure := by
  let C := ∑ k : Fin d, ‖(FourierTransport P k)ᴴ i j‖
  refine MemLp.of_bound (steppedTransportField_entry_integrable A P i j).aestronglyMeasurable C ?_
  have h := ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
  filter_upwards [h] with x hx
  obtain ⟨k,hk,_⟩ := A.cover x hx
  rw [steppedTransportField_apply A P k hk, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_phase, one_mul]
  exact Finset.single_le_sum (f := fun l => ‖(FourierTransport P l)ᴴ i j‖)
    (fun l _ => norm_nonneg _) (Finset.mem_univ k)

theorem steppedReferenceField_entry_memLp {n d : ℕ} (P : Strategy n d)
    (j₀ : Fin d) (i j : Fin 4 × (Fin d × Fin n)) (p : ENNReal) :
    MemLp (fun x => steppedReferenceField P j₀ x i j) p unitArcMeasure := by
  refine MemLp.of_bound (steppedReferenceField_entry_integrable P j₀ i j).aestronglyMeasurable
    ‖FourierSupport P j₀ i j‖ (.of_forall ?_)
  intro x
  rw [steppedReferenceField, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_phase, one_mul]

def arcCircleMode (k : ℤ) (t : ℝ) : ℂ := phase (2*Real.pi*(k : ℝ)*t)

def arcFourierCoeff (f : ℝ → ℂ) (m : ℤ) : ℂ := ∫ t, arcCircleMode (-m) t * f t ∂unitArcMeasure

theorem arcFourierCoeff_eq_fourierCoeffOn (f : ℝ → ℂ) (m : ℤ) :
    arcFourierCoeff f m = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f m := by
  rw [fourierCoeffOn_eq_integral]
  simp only [arcFourierCoeff, unitArcMeasure, sub_zero, div_one, one_smul]
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t _
  dsimp only
  rw [smul_eq_mul]
  congr 1
  rw [fourier_coe_apply]
  unfold arcCircleMode phase
  push_cast
  ring_nf

theorem arcFourier_parseval (f : ℝ → ℂ) (hf : MemLp f 2 unitArcMeasure) :
    HasSum (fun m : ℤ => ‖arcFourierCoeff f m‖^2) (∫ t, ‖f t‖^2 ∂unitArcMeasure) := by
  simp only [arcFourierCoeff_eq_fourierCoeffOn]
  simpa only [unitArcMeasure, sub_zero, inv_one, one_smul,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)] using
    hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hf

def arcFourierMatrix {ι κ : Type*} (F : ℝ → Matrix ι κ ℂ) (m : ℤ) : Matrix ι κ ℂ :=
  fun i j => arcFourierCoeff (fun t => F t i j) m

def frobeniusSq {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) : ℝ :=
  ∑ i : ι, ∑ j : κ, ‖X i j‖^2

theorem frobeniusSq_eq_trace {ι κ : Type*} [Fintype ι] [Fintype κ] (X : Matrix ι κ ℂ) :
    frobeniusSq X = (Xᴴ*X).trace.re := by
  rw [trace_pair_entries]
  simp only [frobeniusSq, Complex.re_sum, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.sq_norm, Complex.ofReal_re]


private theorem hasSum_finiteFamily {α : Type*} (s : Finset α) (f : α → ℤ → ℝ)
    (c : α → ℝ) (hs : ∀ i ∈ s, HasSum (f i) (c i)) :
    HasSum (fun m => ∑ i ∈ s, f i m) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hs i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

private theorem arcIntegral_finiteParseval {α : Type*} [Fintype α]
    (f : α → ℝ → ℂ) (h : ∀ i, MemLp (f i) 2 unitArcMeasure) :
    HasSum (fun m : ℤ => ∑ i, ‖arcFourierCoeff (f i) m‖^2)
      (∫ t, ∑ i, ‖f i t‖^2 ∂unitArcMeasure) := by
  have hn (i : α) : Integrable (fun t => ‖f i t‖^2) unitArcMeasure :=
    (h i).integrable_norm_pow (by norm_num)
  rw [integral_finsetSum Finset.univ (fun i _ => hn i)]
  exact hasSum_finiteFamily Finset.univ
    (fun i m => ‖arcFourierCoeff (f i) m‖^2)
    (fun i => ∫ t, ‖f i t‖^2 ∂unitArcMeasure)
    (fun i _ => arcFourier_parseval (f i) (h i))

theorem arcFourierMatrix_parseval {ι κ : Type*} [Fintype ι] [Fintype κ]
    (F : ℝ → Matrix ι κ ℂ) (hF : ∀ i j, MemLp (fun x => F x i j) 2 unitArcMeasure) :
    HasSum (fun m : ℤ => frobeniusSq (arcFourierMatrix F m)) (∫ t, frobeniusSq (F t) ∂unitArcMeasure) := by
  have hh := arcIntegral_finiteParseval (fun (i : ι × κ) t => F t i.1 i.2)
    (fun i => hF i.1 i.2)
  simpa only [Fintype.sum_prod_type, frobeniusSq, arcFourierMatrix] using hh

theorem frobeniusSq_steppedTransport {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) : frobeniusSq (steppedTransportField A P t) = 4*n := by
  obtain ⟨j,hj,_⟩ := A.cover t ht
  rw [steppedTransportField_apply A P j hj, frobeniusSq_eq_trace]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, FourierTransport_mul_star]
  rw [mul_comm, phase_unit, one_smul, FourierSupport_trace]
  norm_num [Complex.mul_re]

theorem actualTransport_parseval {n d : ℕ} (A : OrderedArcs d) (P : Strategy n d) :
    HasSum (fun m : ℤ => frobeniusSq (arcFourierMatrix (steppedTransportField A P) m)) (4*n) := by
  have h := arcFourierMatrix_parseval (steppedTransportField A P)
    (fun i j => steppedTransportField_entry_memLp A P i j 2)
  convert h using 1
  have he : (∫ t, frobeniusSq (steppedTransportField A P t) ∂unitArcMeasure) =
      ∫ _ : ℝ, (4*n : ℝ) ∂unitArcMeasure := by
    apply integral_congr_ae
    have hmem := ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    filter_upwards [hmem] with t ht
    exact frobeniusSq_steppedTransport A P ht
  rw [he]
  simp [unitArcMeasure]

end Vienna27B
