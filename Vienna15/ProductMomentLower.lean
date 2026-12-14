module

public import Vienna15.TensorWords

@[expose] public section

noncomputable section
open Matrix
open scoped Classical
namespace Vienna15
variable {m n k : ℕ}

theorem grid_product_score (A : MomentGrid m n k) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    traceFunctional (gridGram A) (pureProductProjector a b) =
      ∑ j, Complex.normSq (columnScore (gridMatrix A) (productVector a b) j) := by
  let Z : Matrix (LocalPair m n) (Option (LocalPair m n)) ℂ :=
    fun i j => GaussianInt.toComplex (gridMatrix A i j)
  let v := productVector a b
  have h : star v ᵥ* Z = star (Zᴴ *ᵥ v) := by rw [star_mulVec, conjTranspose_conjTranspose]
  rw [traceFunctional_product]
  change (star v ⬝ᵥ ((Z * Zᴴ) *ᵥ v)).re = ∑ j, Complex.normSq ((Zᴴ *ᵥ v) j)
  rw [← mulVec_mulVec, dotProduct_mulVec, h]
  have hc (x : ℂ) : (star x * x).re = Complex.normSq x := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  simp only [dotProduct, Complex.re_sum, Pi.star_apply, hc]

theorem productAmplitude_bound (A : MomentGrid m n k)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : IsUnitVector a) (hb : IsUnitVector b)
    (w : Fin k → Option (LocalPair m n)) :
    (k.factorial : ℝ)^4 * Complex.normSq
      (tensorWord (columnScore (gridMatrix A) (productVector a b)) w) ≤
      ∑ v : Fin k → LocalPair m n, ((productAmplitude (gridMatrix A) v w).norm : ℝ) := by
  have h := complex_sum_bound
    (fun v => GaussianInt.toComplex (productAmplitude (gridMatrix A) v w))
    (fun v : Fin k → LocalPair m n => tensorWord (productVector a b) v)
  rw [productAmplitude_pair, tensorWord_mass, productVector_mass,
    show ∑ i, Complex.normSq (a i) = 1 from ha, show ∑ i, Complex.normSq (b i) = 1 from hb,
    one_mul, one_pow, mul_one, map_mul, map_pow, Complex.normSq_natCast] at h
  simp only [GaussianInt.intCast_real_norm]
  rwa [show (k.factorial : ℝ)^4 = (k.factorial * (k.factorial : ℝ))^2 by ring]

theorem productMoment_lower (A : MomentGrid m n k)
    (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : IsUnitVector a) (hb : IsUnitVector b) :
    (traceFunctional (gridGram A) (pureProductProjector a b))^k ≤
      (productMoment k (gridMatrix A) : ℝ) := by
  rw [grid_product_score, ← tensorWord_mass, productMoment]
  push_cast
  rw [le_div_iff₀' (by exact pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) _),
    Finset.mul_sum, Finset.sum_comm (s := Finset.univ (α := Fin k → LocalPair m n))]
  exact Finset.sum_le_sum fun w _ => productAmplitude_bound A a b ha hb w

end Vienna15
