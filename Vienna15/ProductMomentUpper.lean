module

public import Vienna15.DoubleAverage

@[expose] public section

noncomputable section
open Matrix
open scoped Classical ComplexOrder
namespace Vienna15
variable {m n k : ℕ}

theorem gridAmplitude_bound (A : MomentGrid m n k) {c : ℝ}
    (h : ProductBound (gridGram A) c) (a : Fin m → ℂ) (b : Fin n → ℂ) :
    (∑ w, Complex.normSq (wordValue (fun v => wordValue (gridAmplitude A w v) b) a)) ≤
      (k.factorial : ℝ)^4 * c^k * ((∑ j, Complex.normSq (a j)) * ∑ j, Complex.normSq (b j))^k := by
  have hx := gridGram_psd A
  obtain ⟨Z,hz,he⟩ := psd_exists_hermitian_square _ hx
  have he' : Z * Zᴴ = gridGram A := by rw [hz, ← he]
  have hh := gram_score_le_unit_bound Z c (by rw [he']; exact h) a b
  rw [he',grid_product_score] at hh
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
    Complex.normSq_nonneg (columnScore (gridMatrix A) (productVector a b) j))
  simp only [gridAmplitude_apply, map_mul, map_pow, Complex.normSq_natCast,
    ← Finset.mul_sum, tensorWord_mass]
  rw [show ((k.factorial : ℝ) * k.factorial)^2 = (k.factorial : ℝ)^4 by ring,
    mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn hh _) (by positivity)

theorem gridAmplitude_mass (A : MomentGrid m n k) :
    (∑ w, ∑ v, ∑ u, Complex.normSq (gridAmplitude A w v u)) =
      (productMoment k (gridMatrix A) : ℝ) * (k.factorial : ℝ)^4 := by
  rw [productMoment]
  push_cast
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))),
    Finset.sum_comm (s := Finset.univ (α := Fin k → LocalPair m n))]
  apply Finset.sum_congr rfl
  intro w _
  rw [← Equiv.sum_comp pairWords, Fintype.sum_prod_type]
  simp only [gridAmplitude, Complex.star_def, Complex.normSq_conj, GaussianInt.intCast_real_norm]

theorem productMoment_upper (hm : 0 < m) (hn : 0 < n) (A : MomentGrid m n k) {c : ℝ}
    (h : ProductBound (gridGram A) c) :
    (productMoment k (gridMatrix A) : ℝ) ≤ momentC m n k * c^k := by
  have hh := double_symmetric_bound (α := Fin m) (β := Fin n)
    (by simpa) (by simpa) (gridAmplitude A) (gridAmplitude_permute A)
    _ (gridAmplitude_bound A h)
  rw [gridAmplitude_mass, Fintype.card_fin, Fintype.card_fin] at hh
  apply le_of_mul_le_mul_right _ (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos k) :
    (0:ℝ) < k.factorial) 4)
  exact hh.trans_eq (by rw [momentC, Nat.cast_mul]; ring)

def productSupport (X : PairOperator m n) : ℝ :=
  sSup {c | ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a ∧ IsUnitVector b ∧
    traceFunctional X (pureProductProjector a b) = c}

theorem productSupport_max (hm : 0 < m) (hn : 0 < n) (X : PairOperator m n) :
    ProductBound X (productSupport X) ∧
    ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a ∧ IsUnitVector b ∧
      traceFunctional X (pureProductProjector a b) = productSupport X := by
  let f := fun p : (Fin m → ℂ) × (Fin n → ℂ) => traceFunctional X (pureProductProjector p.1 p.2)
  have hf : Continuous f := by
    have hh : Continuous (fun p : (Fin m → ℂ) × (Fin n → ℂ) => pureProductProjector p.1 p.2) := by
      unfold pureProductProjector
      fun_prop
    exact Complex.continuous_re.comp (continuous_const.matrix_mul hh).matrix_trace
  obtain ⟨⟨a,b⟩,⟨ha,hb⟩,hh⟩ := ((compact_local_unit_vectors m).prod
    (compact_local_unit_vectors n)).exists_isMaxOn
      ⟨(_, _),basisVector_unit ⟨0,hm⟩,basisVector_unit ⟨0,hn⟩⟩ hf.continuousOn
  have hmax : ProductBound X (f (a,b)) :=
    fun x y hx hy => hh (a := (x,y)) ⟨hx,hy⟩
  have he : productSupport X = f (a,b) := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨a,b,ha,hb,rfl⟩,?_⟩
    rintro _ ⟨x,y,hx,hy,rfl⟩
    exact hmax x y hx hy
  rw [he]
  exact ⟨hmax,a,b,ha,hb,rfl⟩

theorem productMoment_bounds (hm : 0 < m) (hn : 0 < n) (A : MomentGrid m n k) :
    (productSupport (gridGram A))^k ≤ (productMoment k (gridMatrix A) : ℝ) ∧
    (productMoment k (gridMatrix A) : ℝ) ≤ momentC m n k * (productSupport (gridGram A))^k := by
  obtain ⟨h,a,b,ha,hb,he⟩ := productSupport_max hm hn (gridGram A)
  exact ⟨by rw [← he]; exact productMoment_lower A a b ha hb, productMoment_upper hm hn A h⟩

end Vienna15
