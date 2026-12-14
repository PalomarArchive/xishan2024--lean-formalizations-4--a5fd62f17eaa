module

public import Vienna27B.Dilation

@[expose] public section

noncomputable section

open Matrix
open scoped BigOperators

namespace Vienna27B

section Band

variable {T I J K : Type*} [DecidableEq T]

/-- Block matrix with possible nonzero blocks only in positions `(t, f t)`. -/
def band (f : T → T) (M : T → Matrix I J ℂ) :
    Matrix (T × I) (T × J) ℂ :=
  fun i j => if f i.1 = j.1 then M i.1 i.2 j.2 else 0

theorem band_mul [Fintype T] [Fintype J] (f g : T → T)
    (A : T → Matrix I J ℂ) (B : T → Matrix J K ℂ) :
    band f A * band g B = band (g ∘ f) (fun t => A t * B (f t)) := by
  ext ⟨t,i⟩ ⟨u,k⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ a, band f A (t,i) (f t,a) * band g B (f t,a) (u,k) := by
      apply Finset.sum_eq_single (f t)
      · intro s _ h
        simp [band, Ne.symm h]
      · simp
    _ = _ := by
      by_cases h : g (f t) = u
      · simp [band, h, Matrix.mul_apply]
      · simp [band, h]

theorem band_conjTranspose (e : T ≃ T) (A : T → Matrix I J ℂ) :
    (band e A)ᴴ = band e.symm (fun t => (A (e.symm t))ᴴ) := by
  ext ⟨t,j⟩ ⟨u,i⟩
  by_cases h : e u = t
  · have hu : e.symm t = u := by rw [← h, e.symm_apply_apply]
    simp [band, Matrix.conjTranspose_apply, h, hu]
  · have hu : e.symm t ≠ u := fun he => h (by rw [← he, e.apply_symm_apply])
    simp [band, Matrix.conjTranspose_apply, h, hu]

theorem band_trace [Fintype T] [Fintype I] (A : T → Matrix I I ℂ) :
    trace (band id A) = ∑ t, trace (A t) := by
  simp [Matrix.trace, Fintype.sum_prod_type, band]

end Band

/-- Clockwise rotation of the four settings. -/
def clockStep : Fin 4 ≃ Fin 4 where
  toFun := nextSetting
  invFun t := ⟨(t.val + 3) % 4, Nat.mod_lt _ (by decide)⟩
  left_inv := by decide
  right_inv := by decide

section Clock

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def transport (Z : Fin 4 → Matrix I J ℂ) (w : Fin 4 → ℂ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℂ :=
  band clockStep (fun t => w t • (Z t * (Z (clockStep t))ᴴ))

def cycleSupport (Z : Fin 4 → Matrix I J ℂ) :
    Matrix (Fin 4 × I) (Fin 4 × I) ℂ :=
  band id (fun t => Z t * (Z t)ᴴ)

omit [DecidableEq I] in
private theorem cancelMiddle (A B C : Matrix I J ℂ) (h : Bᴴ * B = 1) :
    (A * Bᴴ) * (B * Cᴴ) = A * Cᴴ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Bᴴ, h, Matrix.one_mul]

theorem transport_fourth (Z : Fin 4 → Matrix I J ℂ) (w : Fin 4 → ℂ)
    (hZ : ∀ t, (Z t)ᴴ * Z t = 1)
    (hw : ∀ t, (w t * w (clockStep t)) *
      (w (clockStep (clockStep t)) * w (clockStep (clockStep (clockStep t)))) = 1) :
    transport Z w ^ 4 = cycleSupport Z := by
  have ht : ∀ t : Fin 4, clockStep (clockStep (clockStep (clockStep t))) = t := by decide
  have hh : transport Z w ^ 2 = band (clockStep ∘ clockStep)
      (fun t => (w t * w (clockStep t)) • (Z t * (Z (clockStep (clockStep t)))ᴴ)) := by
    rw [pow_two, transport, band_mul]
    congr 1
    funext t
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, cancelMiddle _ _ _ (hZ _)]
  change transport Z w ^ (2 + 2) = _
  rw [pow_add, hh, band_mul]
  have he : (clockStep ∘ clockStep) ∘ (clockStep ∘ clockStep) = id := funext ht
  unfold cycleSupport
  rw [he]
  congr 1
  funext t
  simp only [Function.comp_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cancelMiddle _ _ _ (hZ _), ht]
  rw [mul_comm, hw, one_smul]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem transport_conjTranspose (Z : Fin 4 → Matrix I J ℂ) (w : Fin 4 → ℂ) :
    (transport Z w)ᴴ =
      band clockStep.symm (fun t =>
        star (w (clockStep.symm t)) • (Z t * (Z (clockStep.symm t))ᴴ)) := by
  unfold transport
  rw [band_conjTranspose]
  congr 1
  funext t
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul]

omit [DecidableEq I] in
theorem transport_star_mul (Z : Fin 4 → Matrix I J ℂ) (w : Fin 4 → ℂ)
    (hZ : ∀ t, (Z t)ᴴ * Z t = 1) (hw : ∀ t, star (w t) * w t = 1) :
    (transport Z w)ᴴ * transport Z w = cycleSupport Z := by
  rw [transport_conjTranspose, transport, band_mul]
  unfold cycleSupport
  have he : (clockStep : Fin 4 → Fin 4) ∘ clockStep.symm = id :=
    funext clockStep.apply_symm_apply
  rw [he]
  congr 1
  funext t
  simp only [Equiv.apply_symm_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cancelMiddle _ _ _ (hZ _)]
  rw [mul_comm, hw, one_smul]

omit [DecidableEq I] in
theorem transport_mul_star (Z : Fin 4 → Matrix I J ℂ) (w : Fin 4 → ℂ)
    (hZ : ∀ t, (Z t)ᴴ * Z t = 1) (hw : ∀ t, star (w t) * w t = 1) :
    transport Z w * (transport Z w)ᴴ = cycleSupport Z := by
  rw [transport_conjTranspose, transport, band_mul]
  unfold cycleSupport
  have he : (clockStep.symm : Fin 4 → Fin 4) ∘ clockStep = id :=
    funext clockStep.symm_apply_apply
  rw [he]
  congr 1
  funext t
  simp only [Equiv.symm_apply_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    cancelMiddle _ _ _ (hZ _), hw, one_smul]

omit [DecidableEq I] in
theorem cycleSupport_trace (Z : Fin 4 → Matrix I J ℂ)
    (hZ : ∀ t, (Z t)ᴴ * Z t = 1) :
    (cycleSupport Z).trace = 4 * (Fintype.card J : ℂ) := by
  unfold cycleSupport
  rw [band_trace]
  simp_rw [trace_mul_comm (Z _), hZ, trace_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Clock


/-- Real-parameter complex phases. -/
def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_star (x : ℝ) : star (phase x) = phase (-x) := by
  simp only [phase, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

theorem phase_unit (x : ℝ) : star (phase x) * phase x = 1 := by
  rw [phase_star, ← phase_add, neg_add_cancel, phase_zero]

/-- The outcome-dependent phases of the square-root dilation. -/
def FourierDilation {n d : ℕ} (P : Strategy n d) (j : Fin d) (t : Fin 4) :
    Matrix (Fin d × Fin n) (Fin n) ℂ :=
  dilation (P t) (fun a => phase (-2 * Real.pi * j.val * a.val / d))

/-- The transport phase contains the twist on the closing edge. -/
def clockAngle {d : ℕ} (j : Fin d) (t : Fin 4) : ℝ :=
  -(Real.pi * j.val / (2 * d)) + if t = 3 then 2 * Real.pi * j.val / d else 0

def FourierTransport {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ :=
  transport (FourierDilation P j) (fun t => phase (clockAngle j t))

def FourierSupport {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    Matrix (Fin 4 × (Fin d × Fin n)) (Fin 4 × (Fin d × Fin n)) ℂ :=
  cycleSupport (FourierDilation P j)

theorem FourierDilation_isometry {n d : ℕ} (P : Strategy n d) (j : Fin d) (t : Fin 4) :
    (FourierDilation P j t)ᴴ * FourierDilation P j t = 1 :=
  dilation_isometry _ _ (fun _ => phase_unit _)

private theorem clockAngles_cancel {d : ℕ} (j : Fin d) (t : Fin 4) :
    (clockAngle j t + clockAngle j (clockStep t)) +
      (clockAngle j (clockStep (clockStep t)) +
        clockAngle j (clockStep (clockStep (clockStep t)))) = 0 := by
  let u : ℝ := Real.pi * j.val / (2 * d)
  have he : 2 * Real.pi * j.val / d = 4 * u := by
    by_cases h : (d : ℝ) = 0
    · simp [h, u]
    · dsimp [u]
      field_simp
      ring
  simp only [clockAngle, he, ← show u = Real.pi * (j.val : ℝ) / (2 * d) from rfl]
  fin_cases t <;>
    simp only [clockStep, nextSetting, Equiv.coe_fn_mk] <;>
    norm_num <;> ring

theorem FourierTransport_fourth {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    FourierTransport P j ^ 4 = FourierSupport P j := by
  apply transport_fourth _ _ (FourierDilation_isometry P j)
  intro t
  simp only [← phase_add, clockAngles_cancel, phase_zero]

theorem FourierTransport_star_mul {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    (FourierTransport P j)ᴴ * FourierTransport P j = FourierSupport P j :=
  transport_star_mul _ _ (FourierDilation_isometry P j) (fun _ => phase_unit _)

theorem FourierTransport_mul_star {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    FourierTransport P j * (FourierTransport P j)ᴴ = FourierSupport P j :=
  transport_mul_star _ _ (FourierDilation_isometry P j) (fun _ => phase_unit _)

theorem FourierSupport_trace {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    (FourierSupport P j).trace = 4 * (n : ℂ) := by
  simpa [FourierSupport] using cycleSupport_trace _ (FourierDilation_isometry P j)


/-- The Hilbert–Schmidt overlap of support projections reduces to
the sum of the squared Hilbert–Schmidt norms of the compressed blocks. -/
theorem cycleSupport_overlap {I J : Type*} [Fintype I] [Fintype J]
    (Z W : Fin 4 → Matrix I J ℂ) :
    (cycleSupport Z * cycleSupport W).trace =
      ∑ t, ((Z t)ᴴ * W t * ((Z t)ᴴ * W t)ᴴ).trace := by
  unfold cycleSupport
  rw [band_mul]
  change (band id _).trace = _
  rw [band_trace]
  apply Finset.sum_congr rfl
  intro t _
  simp only [id_eq, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  calc
    ((Z t * (Z t)ᴴ) * (W t * (W t)ᴴ)).trace =
        (Z t * ((Z t)ᴴ * (W t * (W t)ᴴ))).trace := by rw [Matrix.mul_assoc]
    _ = (((Z t)ᴴ * (W t * (W t)ᴴ)) * Z t).trace := trace_mul_comm _ _
    _ = ((Z t)ᴴ * W t * ((W t)ᴴ * Z t)).trace := by
      simp only [Matrix.mul_assoc]


/-- The Fourier sum of the measurement effects at the signed frequency difference. -/
def outcomeTransform {n d : ℕ} (M : POVM n d) (m : ℝ) : Op n :=
  ∑ a, phase (-2 * Real.pi * m * a.val / d) • M.effect a

theorem FourierDilation_overlap {n d : ℕ} (P : Strategy n d)
    (j k : Fin d) (t : Fin 4) :
    (FourierDilation P j t)ᴴ * FourierDilation P k t =
      outcomeTransform (P t) ((k.val : ℝ) - j.val) := by
  unfold FourierDilation outcomeTransform
  rw [dilation_overlap]
  apply Finset.sum_congr rfl
  intro a _
  rw [phase_star, ← phase_add]
  congr 2
  ring

theorem FourierSupport_overlap {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    (FourierSupport P j * FourierSupport P k).trace =
      ∑ t, (outcomeTransform (P t) ((k.val : ℝ) - j.val) *
        (outcomeTransform (P t) ((k.val : ℝ) - j.val))ᴴ).trace := by
  unfold FourierSupport
  rw [cycleSupport_overlap]
  simp only [FourierDilation_overlap]

/-- Each trace contribution for the two transports is an overlap
along one edge of the settings cycle. -/
theorem transport_overlap {I J : Type*} [Fintype I] [Fintype J]
    (Z W : Fin 4 → Matrix I J ℂ) (v w : Fin 4 → ℂ) :
    ((transport Z v)ᴴ * transport W w).trace =
      ∑ t, (star (v t) * w t) *
        (((Z t)ᴴ * W t) * ((W (clockStep t))ᴴ * Z (clockStep t))).trace := by
  rw [trace_mul_comm, transport_conjTranspose, transport, band_mul]
  have he : (clockStep.symm : Fin 4 → Fin 4) ∘ clockStep = id :=
    funext clockStep.symm_apply_apply
  rw [he, band_trace]
  apply Finset.sum_congr rfl
  intro t _
  simp only [Equiv.symm_apply_apply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
    smul_eq_mul]
  congr 1
  calc
    ((W t * (W (clockStep t))ᴴ) * (Z (clockStep t) * (Z t)ᴴ)).trace =
      (W t * ((W (clockStep t))ᴴ * (Z (clockStep t) * (Z t)ᴴ))).trace := by
        rw [Matrix.mul_assoc]
    _ = (((W (clockStep t))ᴴ * (Z (clockStep t) * (Z t)ᴴ)) * W t).trace :=
      trace_mul_comm _ _
    _ = ((W (clockStep t))ᴴ * (Z (clockStep t) * ((Z t)ᴴ * W t))).trace := by
      simp only [Matrix.mul_assoc]
    _ = (((Z t)ᴴ * W t) * ((W (clockStep t))ᴴ * Z (clockStep t))).trace := by
      rw [← Matrix.mul_assoc, trace_mul_comm]

theorem FourierTransport_overlap {n d : ℕ} (P : Strategy n d) (j k : Fin d) :
    ((FourierTransport P j)ᴴ * FourierTransport P k).trace =
      ∑ t, phase (clockAngle k t - clockAngle j t) *
        (outcomeTransform (P t) ((k.val : ℝ) - j.val) *
          outcomeTransform (P (clockStep t)) ((j.val : ℝ) - k.val)).trace := by
  unfold FourierTransport
  rw [transport_overlap]
  simp only [FourierDilation_overlap, phase_star, ← phase_add, neg_add_eq_sub]

end Vienna27B
