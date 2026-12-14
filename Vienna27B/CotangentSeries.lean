module

public import Vienna27B.SeriesCoefficients
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

@[expose] public section

noncomputable section

open Real
namespace Vienna27B.RationalCertificate

variable {x : ℝ}

private theorem cot_poles (hx : 0 < x) (h : x < 1) :
    HasSum (fun n : ℕ => 2*x / (((n : ℝ)+1)^2 - x^2)) (1/x - π*cot (π*x)) := by
  have hz : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨m, hm⟩
    have e : (m : ℝ) = x := by exact_mod_cast hm
    have hl : 0 < m := by exact_mod_cast (show (0 : ℝ) < m by linarith)
    have hu : m < 1 := by exact_mod_cast (show (m : ℝ) < 1 by linarith)
    omega
  apply Complex.hasSum_ofReal.mp
  have hc := (summable_cotTerm hz).hasSum.neg
  rw [show (∑' n : ℕ, cotTerm (x : ℂ) n) = π * Complex.cot (π * x) - 1 / (x : ℂ)
    from (cot_series_rep' hz).symm, neg_sub] at hc
  push_cast
  apply hc.congr_fun
  intro n
  rw [cotTerm_identity hz, show ((n : ℂ)+1)^2 - x^2 =
    -(((x : ℂ)+(n+1))*(x-(n+1))) by ring, div_neg, div_eq_mul_one_div]

private def poleTerm (x : ℝ) (n i : ℕ) : ℝ := 2*x^(2*i+1) * (1/((n : ℝ)+1)^(2*i+2))

private theorem pole_geometric (hx : 0 < x) (h : x < 1) (n : ℕ) :
    HasSum (poleTerm x n) (2*x / (((n : ℝ)+1)^2 - x^2)) := by
  have h₁ : x < (n : ℝ)+1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have h₂ : x^2 < ((n : ℝ)+1)^2 := by gcongr
  have hg := (hasSum_geometric_of_lt_one
    (by positivity : 0 ≤ x^2 / ((n : ℝ)+1)^2) ((div_lt_one (by positivity)).mpr h₂)).mul_left
    (2*x/((n : ℝ)+1)^2)
  rw [show 2*x/((n : ℝ)+1)^2 * (1 - x^2/((n : ℝ)+1)^2)⁻¹ =
    2*x/(((n : ℝ)+1)^2-x^2) by
    rw [one_sub_div (by positivity : ((n : ℝ)+1)^2 ≠ 0), inv_div]
    field_simp] at hg
  apply hg.congr_fun
  intro i
  rw [poleTerm, div_pow, ← pow_mul, ← pow_mul, pow_succ, pow_add ((n : ℝ)+1)]
  field_simp

def evenZeta (i : ℕ) : ℝ :=
  2^(2*i+1) * π^(2*i+2) * |(bernoulli (2*i+2) : ℝ)| / ((2*i+2).factorial : ℝ)

theorem hasSum_evenZeta (i : ℕ) :
    HasSum (fun n : ℕ => 1/((n : ℝ)+1)^(2*i+2)) (evenZeta i) := by
  have hz := hasSum_zeta_nat (Nat.succ_ne_zero i)
  rw [show 2*(i+1) = 2*i+2 by omega, show 2*i+2-1 = 2*i+1 by omega] at hz
  have he := abs_of_nonneg (hz.nonneg (by intro n; positivity))
  simp only [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos pi_pos,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2*i+2).factorial)] at he
  rw [← he] at hz
  simpa [evenZeta] using (hasSum_nat_add_iff' 1).mpr hz

theorem cot_hasSum (hx : 0 < x) (h : x < 1) :
    HasSum (fun i : ℕ => 2*x^(2*i+1) * evenZeta i) (1/x - π*cot (π*x)) := by
  have hr (n : ℕ) := pole_geometric hx h n
  have hc (i : ℕ) : HasSum (fun n : ℕ => poleTerm x n i) (2*x^(2*i+1) * evenZeta i) :=
    (hasSum_evenZeta i).mul_left _
  have hf : Summable (Function.uncurry (poleTerm x)) := by
    apply (summable_prod_of_nonneg (by
      rintro ⟨n,i⟩
      change 0 ≤ poleTerm x n i
      unfold poleTerm
      positivity)).mpr
    refine ⟨fun n => (hr n).summable, ?_⟩
    exact (cot_poles hx h).summable.congr fun n => (hr n).tsum_eq.symm
  have hs := hf.prod_symm.prod.hasSum
  change HasSum (fun i => ∑' n, poleTerm x n i) (∑' i, ∑' n, poleTerm x n i) at hs
  rw [hf.tsum_comm, show (∑' n, ∑' i, poleTerm x n i) = 1/x - π*cot (π*x) by
    simp_rw [show ∀ n, ∑' i, poleTerm x n i = 2*x / (((n : ℝ)+1)^2 - x^2) from
      fun n => (hr n).tsum_eq]
    exact (cot_poles hx h).tsum_eq] at hs
  exact hs.congr_fun fun i => (hc i).tsum_eq.symm

private theorem double_cot (hx : 0 < x) (h : x < π/2) :
    cot x - cot (2*x) = 1/sin (2*x) := by
  have h₁ := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have h₂ := cos_pos_of_mem_Ioo (x := x) ⟨by linarith [pi_pos], h⟩
  rw [cot_eq_cos_div_sin, cot_eq_cos_div_sin, sin_two_mul, cos_two_mul]
  field_simp
  ring

def regularCsc (x : ℝ) := 1 / sin (π*x/2) - 2/(π*x)

theorem regularCsc_hasSum (hx : 0 < x) (hu : x ≤ 1) :
    HasSum (fun i : ℕ => rCoeff i * x^(2*i+1)) (regularCsc x) := by
  have hp := pi_pos
  have hs := ((cot_hasSum (x := x/2) (by positivity) (by linarith)).sub
    (cot_hasSum (x := x/4) (by positivity) (by linarith))).div_const π
  have hc := double_cot (x := π*(x/4)) (by positivity)
    (by nlinarith [mul_le_mul_of_nonneg_left hu hp.le])
  rw [show 2*(π*(x/4)) = π*(x/2) by ring, ← mul_div_assoc π x 2] at hc
  have ha : (1/(x/2) - π*cot (π*(x/2)) - (1/(x/4) - π*cot (π*(x/4)))) / π =
      regularCsc x := by
    rw [regularCsc, ← hc, ← mul_div_assoc π x 2]
    field_simp
    ring
  rw [ha] at hs
  apply hs.congr_fun
  intro i
  rw [rCoeff, evenZeta, div_pow, div_pow, div_pow, show (4 : ℝ) = 2*2 by norm_num,
    mul_pow, pow_succ π (2*i+1)]
  have hf : (0 : ℝ) < (2*i+2).factorial := by exact_mod_cast Nat.factorial_pos _
  field_simp

end Vienna27B.RationalCertificate
