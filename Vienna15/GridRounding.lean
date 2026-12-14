module

public import Vienna15.MomentGrowth
public import Vienna15.RobustnessMaximum

@[expose] public section

noncomputable section
open Matrix
namespace Vienna15

theorem round_in_box {R : ℕ} {x : ℝ} (hx : |x| ≤ R) :
    round x ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  obtain ⟨ha,hb⟩ := abs_le.mp (abs_sub_round x)
  rw [Finset.mem_Icc]
  constructor
  · by_contra! h
    have h' : (round x : ℝ) + 1 ≤ -(R : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt h)
    linarith
  · by_contra! h
    have h' : (R : ℝ) + 1 ≤ (round x : ℝ) := by exact_mod_cast (Int.add_one_le_of_lt h)
    linarith

variable {m n k : ℕ}
theorem mass_entry_le (Z : PairOperator m n) (hz : matrixMass Z = 1)
    (i j : LocalPair m n) : Complex.normSq (Z i j) ≤ 1 := by
  rw [← hz, matrixMass]
  exact (Finset.single_le_sum (f := fun b => Complex.normSq (Z i b))
    (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i))

theorem rounded_entry (d k : ℕ) (z : ℂ) (hz : Complex.normSq z ≤ 1) :
    ∃ p : GridEntry d k, Complex.normSq ((gridRadius d k : ℝ) • z -
      (GaussianInt.toComplex ⟨p.1.val,p.2.val⟩)) ≤ 1 := by
  let R : ℝ := gridRadius d k
  have hr : 0 ≤ R := Nat.cast_nonneg _
  rw [Complex.normSq_apply] at hz
  have hr' : |R * z.re| ≤ R := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mp
      (by nlinarith [sq_nonneg z.im])) hr).trans_eq (mul_one _)
  have hi' : |R * z.im| ≤ R := by
    rw [abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left ((sq_le_one_iff_abs_le_one _).mp
      (by nlinarith [sq_nonneg z.re])) hr).trans_eq (mul_one _)
  refine ⟨(⟨_,round_in_box hr'⟩,⟨_,round_in_box hi'⟩),?_⟩
  have hsq (x : ℝ) : (x - round x : ℝ)^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr ((abs_sub_round x).trans (le_abs_self _))
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  change (R * z.re - (round (R*z.re) : ℝ)) * (R * z.re - (round (R*z.re) : ℝ)) +
    (R * z.im - (round (R*z.im) : ℝ)) * (R * z.im - (round (R*z.im) : ℝ)) ≤ 1
  nlinarith [hsq (R*z.re),hsq (R*z.im)]

def gridSquare (Z : MomentGrid m n k) : PairOperator m n :=
  fun i j => GaussianInt.toComplex (gridMatrix Z i (some j))

theorem exists_grid_approximation (Z : PairOperator m n) (hz : matrixMass Z = 1)
    (hd : 0 < m*n) (hk : 1 ≤ k) :
    ∃ A : MomentGrid m n k, (∀ i, gridMatrix A i none = 0) ∧
      Real.sqrt (matrixMass (Z - (gridRadius (m*n) k : ℝ)⁻¹ • gridSquare A)) ≤
        1 / (4 * (↑(m*n) : ℝ) * k) := by
  let d := Fintype.card (LocalPair m n)
  have he : d = m*n := localPair_card m n
  have hd' : 0 < d := he.symm ▸ hd
  let R : ℝ := gridRadius d k
  have hR : R = 4 * (d : ℝ)^2 * k := by simp [R,gridRadius]
  have hr : 0 < R := by rw [hR]; positivity
  choose P hP using fun i j => rounded_entry d k (Z i j) (mass_entry_le Z hz i j)
  let W : PairOperator m n :=
    fun i j => GaussianInt.toComplex ⟨(P i j).1.val,(P i j).2.val⟩
  have hb : matrixMass (R • Z - W) ≤ (d : ℝ)^2 := by
    calc
      _ ≤ ∑ _i : LocalPair m n, ∑ _j : LocalPair m n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hP i j
      _ = _ := by simp [d, sq]
  let T : GridArray (LocalPair m n) k :=
    fun i j => Option.elim j (gridZero d k) (P i)
  have hn : T ≠ fun _ _ => gridZero d k := by
    intro h
    have hw : W = 0 := by
      apply Matrix.ext
      intro i j
      have hp : P i j = gridZero d k := congrFun (congrFun h i) (some j)
      unfold W
      rw [hp]
      exact map_zero GaussianInt.toComplex
    rw [hw,sub_zero,matrixMass_smul,hz,mul_one] at hb
    have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd'
    have h2 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hh := mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 4 * (d:ℝ)^2 by positivity)
    nlinarith [hR,(sq_le_sq₀ hr.le (Nat.cast_nonneg d)).mp hb]
  let A : MomentGrid m n k := ⟨T,hn⟩
  refine ⟨A, fun _ => rfl, ?_⟩
  have hw : gridSquare A = W := rfl
  rw [hw, ← he, show Z - R⁻¹ • W = R⁻¹ • (R • Z - W) from by
    rw [smul_sub,inv_smul_smul₀ hr.ne'], matrixMass_smul]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq ?_
  rw [hR]
  field_simp

end Vienna15
