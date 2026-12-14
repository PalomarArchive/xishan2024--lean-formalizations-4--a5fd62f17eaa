module

public import Vienna15.TensorTraceSeparation
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section

noncomputable section
open Matrix Equiv
open scoped Classical
namespace Vienna15

variable {I α : Type} [Fintype I] [DecidableEq I] [Fintype α] [DecidableEq α] {d k : ℕ}

omit [DecidableEq I] in
theorem sorted_content (hi : Fintype.card I = k) (f : Fin d ≃ α) (v : I → α) :
    ∃ (μ : Shape d k) (g : Fin d ≃ α), ∀ i, content v (g i) = (μ.val i).val := by
  let c : Fin d → ℕᵒᵈ := fun i => OrderDual.toDual (content v (f i))
  let g := (Tuple.sort c).trans f
  have ha : Antitone (content v ∘ g) := Tuple.monotone_sort c
  have hle (a : α) : content v a < k+1 :=
    Nat.lt_succ_of_le ((Fintype.card_subtype_le _).trans_eq hi)
  let r : Fin d → Fin (k+1) := fun i => ⟨content v (g i),hle _⟩
  have hs : ∑ i, (r i).val = k := by
    have he := Fintype.card_congr (Equiv.sigmaFiberEquiv v)
    rw [Fintype.card_sigma] at he
    exact (Equiv.sum_comp g (content v)).trans (he.trans hi)
  exact ⟨⟨r,fun _ _ h => ha h,hs⟩,g,fun _ => rfl⟩

def shapeSample (hi : Fintype.card I = k) (f : Fin d ≃ α) (μ : Shape d k) : I → α :=
  μ.rowWord f ∘ (Fintype.card_eq.mp (hi.trans μ.card_box.symm)).some

omit [Fintype α] [DecidableEq I] in
theorem content_sample (hi : Fintype.card I = k) (f : Fin d ≃ α) (μ : Shape d k) (i : Fin d) :
    content (shapeSample hi f μ) (f i) = (μ.val i).val := by
  let e : I ≃ μ.Box := (Fintype.card_eq.mp (hi.trans μ.card_box.symm)).some
  rw [← Shape.content_rowWord (μ := μ) f]
  exact Fintype.card_congr (e.subtypeEquiv fun _ => Iff.rfl)

omit [DecidableEq I] in
theorem sample_orbit (hi : Fintype.card I = k) (f : Fin d ≃ α) (v : I → α) :
    ∃ (μ : Shape d k) (σ : Perm α) (π : Perm I), v = σ ∘ shapeSample hi f μ ∘ π := by
  obtain ⟨μ,g,hg⟩ := sorted_content hi f v
  have he : content v = content (shapeSample hi g μ) := by
    funext a
    obtain ⟨i,rfl⟩ := g.surjective a
    rw [hg,content_sample]
  obtain ⟨π,hπ⟩ := permute_of_same_content _ _ he
  refine ⟨μ,f.symm.trans g,π,?_⟩
  rw [hπ]
  funext i
  simp [shapeSample,Shape.rowWord]

omit [DecidableEq α] in
theorem Shape.central_relabel (μ : Shape d k) (σ : Perm α) (v : I → α) :
    μ.central I α (σ ∘ v) (σ ∘ v) = μ.central I α v v := by
  simp only [central,Matrix.smul_apply,classSum_entry]
  apply congrArg (((μ.hooks : ℂ)^2)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro e _
  exact congrArg Int.cast (μ.youngEntry_injective σ σ.injective (v ∘ e) (v ∘ e))

def centralCombination (I α : Type) [Fintype I] [DecidableEq I] [Fintype α] (d k : ℕ) :
    (Shape d k → ℂ) →ₗ[ℂ] Matrix (I → α) (I → α) ℂ where
  toFun a := ∑ μ, a μ • μ.central I α
  map_add' a b := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' z a := by simp [Finset.smul_sum,smul_smul]

omit [DecidableEq α] in
theorem centralCombination_apply (a : Shape d k → ℂ) :
    centralCombination I α d k a = ∑ μ, a μ • μ.central I α := rfl

omit [DecidableEq α] in
theorem centralCombination_slots (a : Shape d k → ℂ) (π : Perm I) :
    placePermutation α π * centralCombination I α d k a =
      centralCombination I α d k a * placePermutation α π := by
  simp only [centralCombination_apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,Shape.central_slots]

omit [DecidableEq α] in
theorem centralCombination_word (a : Shape d k → ℂ) (A : Matrix α α ℂ) :
    centralCombination I α d k a * wordOperator I A =
      wordOperator I A * centralCombination I α d k a := by
  simp only [centralCombination_apply,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,
    Matrix.smul_mul,Shape.central_word]

omit [DecidableEq α] in
theorem centralCombination_mul (a : Shape d k → ℂ) (μ : Shape d k) :
    centralCombination I α d k a * μ.central I α = a μ • μ.central I α := by
  rw [centralCombination_apply,Matrix.sum_mul,Finset.sum_eq_single μ]
  · rw [Matrix.smul_mul,Shape.central_product,ite_eq_left rfl]
  · exact fun ν _ h => by rw [Matrix.smul_mul,Shape.central_product,ite_eq_right h,smul_zero]
  · simp

theorem centralCombination_const (hi : Fintype.card I = k) (f : Fin d ≃ α)
    (a : Shape d k → ℂ) (z : ℂ)
    (h : ∀ μ : Shape d k, centralCombination I α d k a
      (shapeSample hi f μ) (shapeSample hi f μ) = z) :
    centralCombination I α d k a = z • 1 := by
  let M := centralCombination I α d k a
  have hd (v : I → α) : M v v = z := by
    obtain ⟨μ,σ,π,rfl⟩ := sample_orbit hi f v
    have hs (u : I → α) : M (σ ∘ u) (σ ∘ u) = M u u := by
      simp only [M,centralCombination_apply,Matrix.sum_apply,Matrix.smul_apply,Shape.central_relabel]
    rw [hs,matrix_invariant_of_place M π (centralCombination_slots a π)]
    exact h μ
  apply sub_eq_zero.mp
  apply central_diagonal_separates
  · intro π
    rw [Matrix.mul_sub,Matrix.sub_mul,centralCombination_slots,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  · intro A
    rw [Matrix.sub_mul,Matrix.mul_sub,centralCombination_word,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,Matrix.one_mul]
  · intro v
    change (M - z • (1 : Matrix (I → α) (I → α) ℂ)) v v = 0
    simp [hd]

/-- Diagonal sampling at one representative of each weight orbit gives a
square linear map. Orthogonality makes it injective, hence surjective. -/
theorem central_resolution (hi : Fintype.card I = k) (ha : Fintype.card α = d) :
    (∑ μ : Shape d k, μ.central I α) = 1 := by
  let f := (Fintype.equivFinOfCardEq ha).symm
  let v := shapeSample hi f
  let L : (Shape d k → ℂ) →ₗ[ℂ] (Shape d k → ℂ) :=
    { toFun := fun a μ => centralCombination I α d k a (v μ) (v μ)
      map_add' := fun a b => by funext μ;simp
      map_smul' := fun z a => by funext μ;simp }
  have hinj : Function.Injective L := by
    intro a b he
    have hz : centralCombination I α d k (a - b) = 0 := by
      rw [centralCombination_const hi f _ 0,zero_smul]
      intro μ
      rw [map_sub,Matrix.sub_apply,sub_eq_zero]
      exact congrFun he μ
    funext μ
    have h := centralCombination_mul (I := I) (α := α) (a - b) μ
    rw [hz,Matrix.zero_mul,eq_comm,smul_eq_zero] at h
    exact sub_eq_zero.mp (h.resolve_right (μ.central_ne hi ha))
  obtain ⟨a,ha'⟩ := LinearMap.surjective_of_injective hinj (fun _ => (1 : ℂ))
  have he : centralCombination I α d k a = 1 := by
    rw [centralCombination_const hi f _ 1 (fun μ => congrFun ha' μ),one_smul]
  have h1 (μ : Shape d k) : a μ • μ.central I α = μ.central I α := by
    rw [← centralCombination_mul,he, Matrix.one_mul]
  rw [centralCombination_apply] at he
  simpa only [h1] using he

/-- Trace power decomposition with the hook-length dimensions. -/
theorem trace_power_young (k : ℕ) (ha : Fintype.card α = d) (A : Matrix α α ℂ) :
    A.trace ^ k = ∑ μ : Shape d k, (μ.hookDimension : ℂ) * μ.youngTrace A := by
  let T := wordOperator (Fin k) A
  calc
    _ = T.trace := by simp [T,wordOperator_trace]
    _ = ((∑ μ : Shape d k, μ.central (Fin k) α) * T).trace := by
      rw [central_resolution (Fintype.card_fin k) ha,Matrix.one_mul]
    _ = _ := by
      rw [Matrix.sum_mul,Matrix.trace_sum]
      exact Finset.sum_congr rfl fun μ _ => μ.central_trace (Fintype.card_fin k) A

end Vienna15
