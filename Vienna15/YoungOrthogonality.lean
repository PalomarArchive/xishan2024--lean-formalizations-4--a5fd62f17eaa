module

public import Vienna15.ColumnRanks

@[expose] public section

noncomputable section
open Matrix Equiv
open scoped Classical
namespace Vienna15.Shape

variable {d k : ℕ} (μ : Shape d k) {I α : Type} [Fintype I] [DecidableEq I] [Fintype α]

theorem classSum_product (ν : Shape d k) (t : ℂ)
    (ht : μ.youngMatrix α * ν.classSum μ.Box α = t • μ.youngMatrix α) :
    μ.classSum I α * ν.classSum I α = t • μ.classSum I α := by
  rw [show μ.classSum I α = ∑ e : μ.Box ≃ I, slots α e * μ.youngMatrix α * slots α e.symm from rfl,
    Matrix.sum_mul,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_assoc,ν.classSum_slots,← Matrix.mul_assoc,Matrix.mul_assoc _ (μ.youngMatrix α),
      ht,Matrix.mul_smul,Matrix.smul_mul]

theorem classSum_square (I α : Type) [Fintype I] [DecidableEq I] [Fintype α] :
    μ.classSum I α * μ.classSum I α = (μ.hooks : ℂ)^2 • μ.classSum I α :=
  μ.classSum_product μ _ (μ.young_classSum α)

theorem classSum_orthogonal (ν : Shape d k) (hne : μ ≠ ν) :
    μ.classSum I α * ν.classSum I α = 0 := by
  rcases le_total μ.rowTotal ν.rowTotal with h|h
  · rw [μ.classSum_product ν 0 (by rw [μ.young_classSum_zero ν h hne,zero_smul]),zero_smul]
  · rw [μ.classSum_commute ν,ν.classSum_product μ 0
      (by rw [ν.young_classSum_zero μ h hne.symm,zero_smul]),zero_smul]

theorem classSum_ne [DecidableEq α] (hi : Fintype.card I = k) (ha : Fintype.card α = d) :
    μ.classSum I α ≠ 0 := by
  intro hz
  let e : μ.Box ≃ I := (Fintype.card_eq.mp (μ.card_box.trans hi.symm)).some
  have h := μ.classSum_slots (α := α) e
  rw [hz,Matrix.zero_mul] at h
  have he := congrArg (slots α e.symm * ·) h
  rw [← Matrix.mul_assoc,show slots α e.symm * slots α e = 1 from slots_cancel e.symm,
    Matrix.one_mul,Matrix.mul_zero] at he
  have hh := μ.young_classSum α
  rw [he,Matrix.mul_zero,eq_comm,smul_eq_zero] at hh
  have hy := hh.resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.mpr μ.hooks_pos.ne'))
  let f := (Fintype.equivFinOfCardEq ha).symm
  let v := μ.rowWord f
  have hn : μ.youngMatrix α v v ≠ 0 := by
    have h' := μ.youngEntry_row f f.injective
    change μ.youngEntry v v = _ at h'
    change (μ.youngEntry v v : ℂ) ≠ 0
    rw [h',Int.cast_natCast]
    exact Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  exact hn (by rw [hy];rfl)

/-- The central idempotent indexed by the partition. -/
def central (I α : Type) [Fintype I] [DecidableEq I] [Fintype α] :=
  ((μ.hooks : ℂ)^2)⁻¹ • μ.classSum I α

theorem central_ne [DecidableEq α] (hi : Fintype.card I = k) (ha : Fintype.card α = d) :
    μ.central I α ≠ 0 :=
  smul_ne_zero (inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr μ.hooks_pos.ne')))
    (μ.classSum_ne hi ha)

theorem central_product (ν : Shape d k) :
    μ.central I α * ν.central I α = if μ = ν then μ.central I α else 0 := by
  by_cases h : μ = ν
  · subst ν
    rw [ite_eq_left rfl,central,Matrix.smul_mul,Matrix.mul_smul,μ.classSum_square]
    rw [inv_smul_smul₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr μ.hooks_pos.ne'))]
  rw [ite_eq_right h,central,central,Matrix.smul_mul,Matrix.mul_smul,μ.classSum_orthogonal ν h,
    smul_zero,smul_zero]

theorem central_slots (π : Perm I) :
    placePermutation α π * μ.central I α = μ.central I α * placePermutation α π := by
  rw [← slots_place,central,Matrix.mul_smul,Matrix.smul_mul,μ.classSum_slots]

theorem central_word (A : Matrix α α ℂ) :
    μ.central I α * wordOperator I A = wordOperator I A * μ.central I α := by
  rw [central,Matrix.smul_mul,Matrix.mul_smul,μ.classSum_word]

theorem central_trace [DecidableEq α] (hi : Fintype.card I = k) (A : Matrix α α ℂ) :
    (μ.central I α * wordOperator I A).trace = (μ.hookDimension : ℂ) * μ.youngTrace A := by
  rw [central,Matrix.smul_mul,trace_smul,smul_eq_mul,μ.classSum_trace hi,
    μ.youngTrace_normalized, hookDimension,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast]
  simp only [div_eq_mul_inv,sq]
  ring

end Vienna15.Shape
