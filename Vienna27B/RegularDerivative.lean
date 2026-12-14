module

public import Vienna27B.LargeSeries
public import Vienna27B.CotangentSeries
public import Mathlib.Analysis.Calculus.SmoothSeries

@[expose] public section

noncomputable section

open Real Set Filter
open scoped Topology

namespace Vienna27B.RationalCertificate

variable {x : ℝ}

def sigma (x : ℝ) := 1 / cos (π*x/2)

def regularProduct (x : ℝ) := x*(1-x)*sigma x - 2*x/π

def bCorrection (x : ℝ) := -(deriv (deriv regularProduct) x)/2

def productTerm (i : ℕ) (x : ℝ) :=
  rCoeff i * ((1-x)^(2*i+2) - (1-x)^(2*i+3))

def firstTerm (i : ℕ) (x : ℝ) :=
  rCoeff i * ((2*(i : ℝ)+3)*(1-x)^(2*i+2) - (2*(i : ℝ)+2)*(1-x)^(2*i+1))

def secondTerm (i : ℕ) (x : ℝ) :=
  rCoeff i * ((2*(i : ℝ)+2)*(2*i+1)*(1-x)^(2*i) -
    (2*(i : ℝ)+3)*(2*i+2)*(1-x)^(2*i+1))

theorem sigma_eq_regular (x : ℝ) :
    sigma x = regularCsc (1-x) + 2/(π*(1-x)) := by
  rw [regularCsc, sub_add_cancel, show π*(1-x)/2 = π/2-π*x/2 by ring, sin_pi_div_two_sub]
  rfl

theorem regularProduct_series (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun i => productTerm i x) (regularProduct x) := by
  have hp := sub_pos.mpr hx.2
  have hs := (regularCsc_hasSum hp (by linarith [hx.1])).mul_left (x*(1-x))
  have he : regularProduct x = x*(1-x)*regularCsc (1-x) := by
    rw [regularProduct, sigma_eq_regular x, mul_add]
    field_simp
    ring
  rw [he]
  apply hs.congr_fun
  intro i
  rw [productTerm, pow_succ _ (2*i+2), pow_succ _ (2*i+1)]
  ring

theorem productTerm_hasDeriv (i : ℕ) (x : ℝ) :
    HasDerivAt (productTerm i) (firstTerm i x) x := by
  have h := (hasDerivAt_id' x).const_sub 1
  have ha := (((h.pow (2*i+2)).sub (h.pow (2*i+3))).const_mul (rCoeff i))
  convert ha using 1
  · rfl
  unfold firstTerm
  simp only [show 2*i+2-1=2*i+1 by omega, show 2*i+3-1=2*i+2 by omega,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem firstTerm_hasDeriv (i : ℕ) (x : ℝ) :
    HasDerivAt (firstTerm i) (secondTerm i x) x := by
  have h := (hasDerivAt_id' x).const_sub 1
  have ha := ((((h.pow (2*i+2)).const_mul (2*(i : ℝ)+3)).sub
    ((h.pow (2*i+1)).const_mul (2*(i : ℝ)+2))).const_mul (rCoeff i))
  convert ha using 1
  · rfl
  unfold secondTerm
  simp only [show 2*i+2-1=2*i+1 by omega, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

theorem pow_unit (hx : x ∈ Ioo (0 : ℝ) 1) (n : ℕ) : |(1-x)^n| ≤ 1 := by
  have hp := sub_pos.mpr hx.2
  rw [abs_of_nonneg (pow_nonneg hp.le _)]
  exact pow_le_one₀ hp.le (by linarith [hx.1])

private theorem diff_bound {a b : ℝ} (i j k : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 8*(weight i : ℝ)) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖rCoeff i * (a*(1-x)^j - b*(1-x)^k)‖ ≤ 8*majorant i := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (rCoeff_nonneg i), majorant, mul_left_comm 8]
  apply mul_le_mul_of_nonneg_left _ (rCoeff_nonneg i)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha (pow_unit hx j))
    (mul_le_of_le_one_right hb (pow_unit hx k))).trans hab

theorem firstTerm_bound (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖firstTerm i x‖ ≤ 8 * majorant i := by
  apply diff_bound i _ _ (by positivity) (by positivity) _ hx
  unfold weight
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem secondTerm_bound (i : ℕ) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
    ‖secondTerm i x‖ ≤ 8 * majorant i := by
  apply diff_bound i _ _ (by positivity) (by positivity) _ hx
  unfold weight
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) i]

theorem regularProduct_deriv (hx : x ∈ Ioo (0 : ℝ) 1) :
    deriv regularProduct x = ∑' i, firstTerm i x := by
  have h := hasDerivAt_tsum_of_isPreconnected (g := productTerm) (g' := firstTerm)
    (majorant_sum.1.mul_left 8) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => productTerm_hasDeriv i y) firstTerm_bound hx
    (regularProduct_series hx).summable hx
  apply HasDerivAt.deriv
  apply h.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact (regularProduct_series hy).tsum_eq.symm

theorem secondTerm_series (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun i => secondTerm i x) (deriv (deriv regularProduct) x) := by
  have hs : Summable (fun i => firstTerm i x) :=
    Summable.of_norm_bounded (majorant_sum.1.mul_left 8) (fun i => firstTerm_bound i x hx)
  have hd := hasDerivAt_tsum_of_isPreconnected (g := firstTerm) (g' := secondTerm)
    (majorant_sum.1.mul_left 8) isOpen_Ioo isPreconnected_Ioo
    (fun i y _ => firstTerm_hasDeriv i y) secondTerm_bound hx hs hx
  have he : deriv regularProduct =ᶠ[𝓝 x] fun y => ∑' i, firstTerm i y := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact regularProduct_deriv hy
  rw [(hd.congr_of_eventuallyEq he).deriv]
  exact (Summable.of_norm_bounded (majorant_sum.1.mul_left 8)
    (fun i => secondTerm_bound i x hx)).hasSum

theorem bCorrection_series (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasSum (fun i => -secondTerm i x / 2) (bCorrection x) :=
  (secondTerm_series hx).neg.div_const 2

end Vienna27B.RationalCertificate
