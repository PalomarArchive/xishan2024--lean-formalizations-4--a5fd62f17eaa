module

public import Vienna27B.AnalyticKernel
public import Vienna27B.PartitionEnergy
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section

open Filter Set MeasureTheory Matrix
open scoped Topology BigOperators ComplexOrder

namespace Vienna27B

/-- Interior form of the trace comparison, given the positive planar integral
representation for the difference of the two spectral sums. -/
theorem spectralPinching_interior_of_planarRepresentation
    (μ : Measure (ℝ × ℝ)) (unpinched pinched : ℂ)
    (hstrip : ∀ᵐ w ∂μ, |w.1| < 1)
    (hint : Integrable (fun w : ℝ × ℝ =>
      (Complex.cos ((Real.pi : ℂ) * ((w.1 : ℂ) + (w.2 : ℂ)*Complex.I) / 2))⁻¹) μ)
    (hrepresentation : unpinched - pinched =
      ∫ w : ℝ × ℝ,
        (Complex.cos ((Real.pi : ℂ) * ((w.1 : ℂ) + (w.2 : ℂ)*Complex.I) / 2))⁻¹ ∂μ) :
    pinched.re ≤ unpinched.re := by
  have he : unpinched.re - pinched.re =
      ∫ w : ℝ × ℝ,
        (Complex.cos ((Real.pi : ℂ) * ((w.1 : ℂ) + (w.2 : ℂ)*Complex.I) / 2))⁻¹.re ∂μ := by
    rw [← Complex.sub_re, hrepresentation]
    exact (integral_re hint).symm
  apply sub_nonneg.mp
  rw [he]
  apply integral_nonneg_of_ae
  filter_upwards [hstrip] with w hw
  exact (strip_secant_real_pos _ (by simpa [Complex.add_re, Complex.mul_re] using hw)).le

/-- Boundary version: the weak inequality survives the inward spectral scaling
once the two continuous spectral limits have been established. -/
theorem spectralPinching_boundary_of_planarRepresentation
    {α : Type*} {l : Filter α} [NeBot l] (unpinched pinched : α → ℂ) (u p : ℂ)
    (hu : Tendsto unpinched l (𝓝 u)) (hp : Tendsto pinched l (𝓝 p))
    (hcomparison : ∀ᶠ t in l, (pinched t).re ≤ (unpinched t).re) :
    p.re ≤ u.re :=
  le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hp)
    (Complex.continuous_re.continuousAt.tendsto.comp hu) hcomparison


/-- Exact lower bound for the pinched operator on a joint diagonal basis:
the zero support contributes the strip centre bound and every active sign
contributes a term majorizing its signed trace pairing. -/
theorem stripPinched_diagonal_bound {ι : Type*} [Fintype ι] (u : ℝ → ℝ → ℝ)
    (c : ℝ) (a b y : ι → ℝ)
    (ha : ∀ i, a i = -1 ∨ a i = 0 ∨ a i = 1)
    (hb : ∀ i, b i = -1 ∨ b i = 0 ∨ b i = 1)
    (hsq : ∀ i, a i^2 = b i^2)
    (hneg : ∀ v, u (-1) v = |v|) (hpos : ∀ v, u 1 v = |v|)
    (hcenter : ∀ v, c ≤ u 0 v) :
    (∑ i : ι, (if b i = 0 then c else 0)) + (∑ i : ι, a i*y i) ≤
      ∑ i : ι, u (b i) (y i) := by
  classical
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have ha' : a i*y i ≤ |y i| := by
    rcases ha i with h|h|h
    · simpa [h] using neg_le_abs (y i)
    · simp [h]
    · simpa [h] using le_abs_self (y i)
  rcases hb i with h|h|h
  · simpa [h, hneg] using ha'
  · have hzero : a i = 0 := by simpa [h, pow_eq_zero_iff] using hsq i
    simpa [h, hzero] using hcenter (y i)
  · simpa [h, hpos] using ha'


def cycleStripA {N : Type*} (W : Matrix N N ℂ) : Matrix N N ℂ :=
  ((1-Complex.I)/2) • W + ((1+Complex.I)/2) • Wᴴ

def cycleStripB {N : Type*} (W : Matrix N N ℂ) : Matrix N N ℂ :=
  ((1+Complex.I)/2) • W + ((1-Complex.I)/2) • Wᴴ

theorem cycleStrip_hermitian {N : Type*} (W : Matrix N N ℂ) :
    (cycleStripA W).IsHermitian ∧ (cycleStripB W).IsHermitian := by
  unfold Matrix.IsHermitian cycleStripA cycleStripB
  constructor <;> simp [Matrix.conjTranspose_smul, star_div₀] <;> abel

/-- Algebraic reduction behind the spectral strip argument. -/
theorem cycleStrip_sq_commute {N : Type*} [Fintype N] [DecidableEq N]
    (W Q : Matrix N N ℂ)
    (hm : W*Wᴴ = Q) (hs : Wᴴ*W = Q) 
    (hws : W*Q = W) (hqs : Q*Wᴴ = Wᴴ) (hf : W^4 = Q) :
    cycleStripA W * cycleStripA W = Q ∧ cycleStripB W * cycleStripB W = Q ∧
      Commute (cycleStripA W) (cycleStripB W) := by
  let u : ℂ := (1-Complex.I)/2
  let v : ℂ := (1+Complex.I)/2
  have hww : W*W* (Wᴴ*Wᴴ) = Q := calc
    _ = W*(W*Wᴴ)*Wᴴ := by noncomm_ring
    _ = Q := by rw [hm, hws, hm]
  have hss : W*W = Wᴴ*Wᴴ := calc
    _ = W*W*Q := by rw [mul_assoc, hws]
    _ = W*W*(W*W*(Wᴴ*Wᴴ)) := by rw [hww]
    _ = W^4*(Wᴴ*Wᴴ) := by noncomm_ring
    _ = _ := by rw [hf, ← mul_assoc, hqs]
  have huv : u*v = (1/2 : ℂ) := by
    dsimp [u,v]
    linear_combination (-1/4 : ℂ)*Complex.I_sq
  have hsuv : u*u + v*v = 0 := by
    dsimp [u,v]
    linear_combination (1/2 : ℂ)*Complex.I_sq
  have hc : u*v + v*u = 1 := by rw [mul_comm v u, huv]; norm_num
  unfold cycleStripA cycleStripB
  change (u • W + v • Wᴴ) * (u • W + v • Wᴴ) = Q ∧
    (v • W + u • Wᴴ) * (v • W + u • Wᴴ) = Q ∧
    Commute (u • W + v • Wᴴ) (v • W + u • Wᴴ)
  simp only [Commute, SemiconjBy, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hm, hs, hss]
  constructor
  · rw [show (u*u) • (Wᴴ*Wᴴ) + (u*v) • Q + ((v*u) • Q + (v*v) • (Wᴴ*Wᴴ)) =
      (u*u + v*v) • (Wᴴ*Wᴴ) + (u*v+v*u) • Q by simp only [add_smul]; abel,
      hsuv, hc, zero_smul, one_smul, zero_add]
  constructor
  · rw [show (v*v) • (Wᴴ*Wᴴ) + (v*u) • Q + ((u*v) • Q + (u*u) • (Wᴴ*Wᴴ)) =
      (u*u + v*v) • (Wᴴ*Wᴴ) + (u*v+v*u) • Q by simp only [add_smul]; abel,
      hsuv, hc, zero_smul, one_smul, zero_add]
  · rw [mul_comm v u]; abel


theorem cycleStrip_sq_commute_of_projection {N : Type*} [Fintype N] [DecidableEq N]
    (W Q : Matrix N N ℂ) (hm : W*Wᴴ = Q) (hs : Wᴴ*W = Q)
    (hq : Q*Q = Q) (hf : W^4 = Q) :
    cycleStripA W * cycleStripA W = Q ∧ cycleStripB W * cycleStripB W = Q ∧
      Commute (cycleStripA W) (cycleStripB W) := by
  have hherm : Qᴴ = Q := by rw [← hm, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hA : (W*Q-W)ᴴ*(W*Q-W) = 0 := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hherm, sub_mul, mul_sub]
    rw [show Q * Wᴴ * (W*Q) = Q * (Wᴴ*W) * Q by noncomm_ring,
      show Wᴴ * (W*Q) = (Wᴴ*W)*Q by noncomm_ring,
      show Q * Wᴴ * W = Q*(Wᴴ*W) by noncomm_ring,
      hs]
    simp only [hq]
    abel
  have hws : W*Q = W := sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hA)
  have hqs : Q*Wᴴ = Wᴴ := by
    simpa only [Matrix.conjTranspose_mul, hherm] using congrArg Matrix.conjTranspose hws
  exact cycleStrip_sq_commute W Q hm hs hws hqs hf

theorem fourierTransport_cycleStrip {n d : ℕ} (P : Strategy n d) (j : Fin d) :
    let W := (FourierTransport P j)ᴴ
    let Q := FourierSupport P j
    (cycleStripA W).IsHermitian ∧ (cycleStripB W).IsHermitian ∧
    cycleStripA W * cycleStripA W = Q ∧ cycleStripB W * cycleStripB W = Q ∧
      Commute (cycleStripA W) (cycleStripB W) := by
  dsimp only
  obtain ⟨ha,hb⟩ := cycleStrip_hermitian (FourierTransport P j)ᴴ
  refine ⟨ha,hb,cycleStrip_sq_commute_of_projection _ _ ?_ ?_ (FourierSupport_sq P j) ?_⟩
  · simpa only [Matrix.conjTranspose_conjTranspose] using FourierTransport_star_mul P j
  · simpa only [Matrix.conjTranspose_conjTranspose] using FourierTransport_mul_star P j
  · rw [← Matrix.conjTranspose_pow, FourierTransport_fourth]
    exact (FourierSupport_positive P j).isHermitian.eq

end Vienna27B
