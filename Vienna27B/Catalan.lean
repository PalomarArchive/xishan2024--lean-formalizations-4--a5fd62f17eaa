module

public import Vienna27B.ReferenceEnergy
public import Mathlib.NumberTheory.ZetaValues

@[expose] public section

noncomputable section

open Real

namespace Vienna27B

def oddSquare (m : ℕ) : ℝ := 1/(2*(m : ℝ)+1)^2

def catalanConstant : ℝ := ∑' m : ℕ, (-1 : ℝ)^m * oddSquare m

def stripConstant : ℝ := 8*catalanConstant/π^2

def negativeRate : ℝ := (1-stripConstant)/2

theorem oddSquare_hasSum : HasSum oddSquare (π^2/8) := by
  have ho : Summable oddSquare := by
    have h := hasSum_zeta_two.summable.comp_injective
      (i := fun m : ℕ => 2*m+1) (by intro i j hij; dsimp at hij; omega)
    unfold oddSquare
    simpa [Function.comp_def] using h
  have he : HasSum (fun m : ℕ => (1 : ℝ)/((↑(2*m) : ℝ)^2)) (π^2/6/4) := by
    apply (hasSum_zeta_two.div_const 4).congr_fun
    intro m
    push_cast
    rw [mul_pow, show (2 : ℝ)^2 = 4 by norm_num, mul_comm (4 : ℝ), div_mul_eq_div_div]
  have h := HasSum.even_add_odd (f := fun n : ℕ => 1/(n : ℝ)^2) he
    (show HasSum (fun m : ℕ => (1 : ℝ)/(↑(2*m+1) : ℝ)^2) (∑' n, oddSquare n) from
      ho.hasSum.congr_fun (by intro m; simp [oddSquare]))
  have hs := h.unique hasSum_zeta_two
  rw [show π^2/8 = ∑' n, oddSquare n by linarith]
  exact ho.hasSum

theorem catalan_hasSum :
    HasSum (fun m : ℕ => (-1 : ℝ)^m * oddSquare m) catalanConstant := by
  have hs : Summable (fun m : ℕ => (-1 : ℝ)^m * oddSquare m) := by
    refine Summable.of_norm_bounded oddSquare_hasSum.summable ?_
    intro m
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by unfold oddSquare; positivity : 0 ≤ oddSquare m)]
  exact hs.hasSum

theorem thirdResidue_hasSum :
    HasSum (fun m : ℕ => oddSquare (2*m+1)) ((π^2/8 - catalanConstant)/2) := by
  have h := (oddSquare_hasSum.sub catalan_hasSum).div_const 2
  have hs : Summable (fun m : ℕ => oddSquare (2*m+1)) :=
    oddSquare_hasSum.summable.comp_injective (i := fun m : ℕ => 2*m+1)
      (by intro i j hij; dsimp at hij; omega)
  have he : HasSum (fun m : ℕ =>
      (oddSquare (2*m) - (-1 : ℝ)^(2*m) * oddSquare (2*m))/2) 0 := by
    simp [pow_mul]
  have ho : HasSum (fun m : ℕ =>
      (oddSquare (2*m+1) - (-1 : ℝ)^(2*m+1) * oddSquare (2*m+1))/2)
      (∑' m : ℕ, oddSquare (2*m+1)) := by
    apply hs.hasSum.congr_fun
    intro m
    rw [pow_succ, pow_mul]
    norm_num
  have ht := (HasSum.even_add_odd
    (f := fun m : ℕ => (oddSquare m - (-1 : ℝ)^m * oddSquare m)/2) he ho).unique h
  rw [← ht, zero_add]
  exact hs.hasSum

theorem negativeRate_hasSum :
    HasSum (fun m : ℕ => 8/(π^2 * (4 * (m+1 : ℕ) - 1)^2)) negativeRate := by
  have he : negativeRate = 8/π^2*((π^2/8-catalanConstant)/2) := by
    rw [negativeRate, stripConstant]
    field_simp
  rw [he]
  apply (thirdResidue_hasSum.mul_left (8/π^2)).congr_fun
  intro m
  rw [oddSquare, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, show 4*((m : ℝ)+1)-1 = 2*(2*(m : ℝ)+1)+1 by ring]
  rw [div_mul_eq_div_div, one_div, div_eq_mul_inv (8/π^2)]

end Vienna27B
