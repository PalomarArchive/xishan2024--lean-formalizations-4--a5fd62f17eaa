module

public import Vienna27B.NegativeEnergy

@[expose] public section

noncomputable section

open MeasureTheory Set Filter AddCircle Matrix
open scoped ENNReal

namespace Vienna27B

variable {ι κ : Type*} {F G : ℝ → Matrix ι κ ℂ}

/-- The sign of the lifted frequency 4m+1. -/
def liftSign (m : ℤ) : ℂ := if m < 0 then -1 else 1

theorem liftSign_eq (m : ℤ) : liftSign m = if 4*m+1 < 0 then -1 else 1 := by
  simp only [liftSign, show 4*m+1 < 0 ↔ m < 0 by omega]

theorem arc_synthesis {a : ℤ → ℂ} (ha : Summable fun m => ‖a m‖^2) :
    ∃ f : ℝ → ℂ, MemLp f 2 unitArcMeasure ∧ ∀ m, arcFourierCoeff f m = a m := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hl : Memℓp a 2 := by
    apply (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mpr
    simpa using ha
  let v : lp (fun _ : ℤ => ℂ) 2 := ⟨a,hl⟩
  let g : Lp ℂ 2 (haarAddCircle (T := 1)) := fourierBasis.repr.symm v
  refine ⟨(fun t : ℝ => g (t : AddCircle (1 : ℝ))), ?_, fun m => ?_⟩
  · have h := (memLp_haarAddCircle_iff.mp (Lp.memLp g)).comp_measurePreserving
      (AddCircle.measurePreserving_mk 1 0)
    simpa only [zero_add, Function.comp_def, unitArcMeasure] using h
  · have he : fourierCoeff (g : AddCircle (1 : ℝ) → ℂ) m = a m := by
      rw [← fourierBasis_repr]
      change fourierBasis.repr (fourierBasis.repr.symm v) m = a m
      rw [LinearIsometryEquiv.apply_symm_apply]
    rw [← he, fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul,
      intervalIntegral.integral_of_le zero_le_one]
    apply integral_congr_ae
    filter_upwards with t
    rw [smul_eq_mul, fourier_coe_apply]
    unfold arcCircleMode phase
    push_cast
    ring_nf

def ArcL2 (F : ℝ → Matrix ι κ ℂ) : Prop :=
  ∀ i j, MemLp (fun x => F x i j) 2 unitArcMeasure

structure SignedSpectrum (F G : ℝ → Matrix ι κ ℂ) : Prop where
  source : ArcL2 F
  target : ArcL2 G
  coeff : ∀ m, arcFourierMatrix G m = liftSign m • arcFourierMatrix F m

theorem ArcL2.signed (hf : ArcL2 F) : ∃ G, SignedSpectrum F G := by
  have h (i : ι) (j : κ) : ∃ g : ℝ → ℂ, MemLp g 2 unitArcMeasure ∧
      ∀ m, arcFourierCoeff g m = liftSign m * arcFourierCoeff (fun x => F x i j) m := by
    apply arc_synthesis
    exact (arcFourier_parseval _ (hf i j)).summable.congr fun m => by
      simp only [liftSign, norm_mul]
      split <;> simp
  choose g hg hc using h
  refine ⟨(fun x i j => g i j x), hf, hg, fun m => ?_⟩
  ext i j : 1
  exact hc i j m

theorem arcCircleMode_norm (m : ℤ) (x : ℝ) : ‖arcCircleMode m x‖ = 1 :=
  norm_phase _

theorem arcFourier_integrable {f : ℝ → ℂ} (hf : MemLp f 2 unitArcMeasure) (m : ℤ) :
    Integrable (fun t => arcCircleMode m t * f t) unitArcMeasure := by
  have hm : Continuous (arcCircleMode m) := by unfold arcCircleMode phase; fun_prop
  exact (hf.integrable (by norm_num)).bdd_mul (c := 1) hm.aestronglyMeasurable
    (Eventually.of_forall fun t => (arcCircleMode_norm m t).le)

theorem ArcL2.sub (hf : ArcL2 F) (hg : ArcL2 G) : ArcL2 (F-G) :=
  fun i j => (hf i j).sub (hg i j)

theorem ArcL2.coeff_sub (hf : ArcL2 F) (hg : ArcL2 G) (m : ℤ) :
    arcFourierMatrix (F-G) m = arcFourierMatrix F m - arcFourierMatrix G m := by
  ext i j : 1
  simp only [arcFourierMatrix, arcFourierCoeff, Pi.sub_apply, Matrix.sub_apply, mul_sub]
  exact integral_sub (arcFourier_integrable (hf i j) _) (arcFourier_integrable (hg i j) _)

variable [Fintype ι] [Fintype κ]

theorem ArcL2.integrable_sq (hf : ArcL2 F) :
    Integrable (fun t => frobeniusSq (F t)) unitArcMeasure :=
  integrable_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hf i j).integrable_norm_pow (by norm_num)

theorem SignedSpectrum.isometry (h : SignedSpectrum F G) :
    (∫ t, frobeniusSq (G t) ∂unitArcMeasure) = ∫ t, frobeniusSq (F t) ∂unitArcMeasure := by
  apply (arcFourierMatrix_parseval G h.target).unique
  apply (arcFourierMatrix_parseval F h.source).congr_fun
  intro m
  rw [h.coeff]
  simp only [frobeniusSq, liftSign, Matrix.smul_apply, smul_eq_mul, norm_mul]
  split <;> simp

theorem SignedSpectrum.difference_sq (h : SignedSpectrum F G) :
    (∫ t, frobeniusSq (F t - G t) ∂unitArcMeasure) = 4 * negativeEnergy F := by
  let a := fun m => frobeniusSq (arcFourierMatrix (F-G) m)
  let j := fun k : ℕ => -((k+1 : ℕ) : ℤ)
  have hj : Function.Injective j := by intro k l hkl; dsimp [j] at hkl; omega
  have hz : ∀ m ∉ Set.range j, a m = 0 := by
    intro m hm
    have hp : ¬ m < 0 := fun h' => hm ⟨(-m-1).toNat, by dsimp [j]; omega⟩
    simp [a, h.source.coeff_sub h.target, h.coeff, liftSign, hp, frobeniusSq]
  have hs := (hj.hasSum_iff hz).mpr (arcFourierMatrix_parseval (F-G) (h.source.sub h.target))
  apply hs.unique
  apply ((negativePower_summable F h.source).hasSum.mul_left 4).congr_fun
  intro k
  change a (j k) = 4 * negativePower F k
  have hm : j k < 0 := by dsimp [j]; omega
  unfold a
  rw [h.source.coeff_sub h.target, h.coeff, liftSign, ite_eq_left hm, neg_smul, one_smul,
    sub_neg_eq_add, ← two_smul ℂ]
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_ofNat, mul_pow,
    negativePower, j, Finset.mul_sum]
  norm_num

theorem frobeniusSq_pair (X Y : Matrix ι κ ℂ) :
    (Xᴴ * Y).trace.re = (frobeniusSq X + frobeniusSq Y - frobeniusSq (X-Y))/2 := by
  have he : (Yᴴ*X).trace.re = (Xᴴ*Y).trace.re := by
    have he := congrArg Complex.re (Matrix.trace_conjTranspose (Xᴴ*Y))
    simpa [Complex.star_def] using he
  simp only [frobeniusSq_eq_trace, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, Complex.sub_re, he]
  ring

theorem SignedSpectrum.integral_pair (h : SignedSpectrum F G) :
    (∫ t, ((F t)ᴴ * G t).trace.re ∂unitArcMeasure) =
      (∫ t, frobeniusSq (F t) ∂unitArcMeasure) - 2 * negativeEnergy F := by
  simp_rw [frobeniusSq_pair]
  have hi : Integrable (fun t => frobeniusSq (F t) + frobeniusSq (G t)) unitArcMeasure :=
    h.source.integrable_sq.add h.target.integrable_sq
  have hj : Integrable (fun t => frobeniusSq (F t-G t)) unitArcMeasure :=
    (h.source.sub h.target).integrable_sq
  rw [integral_div, integral_sub hi hj, integral_add h.source.integrable_sq h.target.integrable_sq,
    h.isometry, h.difference_sq]
  ring

end Vienna27B
