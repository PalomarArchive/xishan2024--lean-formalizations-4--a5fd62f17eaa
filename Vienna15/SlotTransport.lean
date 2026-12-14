module

public import Vienna15.YoungHook

@[expose] public section

noncomputable section
open Matrix Equiv
open scoped Classical
namespace Vienna15

variable {I J K α β : Type}
  [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K]
  [Fintype α] [Fintype β]

def slots (α : Type) (e : J ≃ I) : Matrix (I → α) (J → α) ℂ :=
  Matrix.of fun v w => if w = v ∘ e then 1 else 0

omit [Fintype I] [DecidableEq I] in
theorem slots_left {L : Type} (e : J ≃ I) (M : Matrix (J → α) L ℂ) (v : I → α) (w : L) :
    (slots α e * M) v w = M (v ∘ e) w := by
  simp [slots,mul_apply]

omit [DecidableEq J] in
theorem slots_right {L : Type} (e : J ≃ I) (M : Matrix L (I → α) ℂ) (v : L) (w : J → α) :
    (M * slots α e) v w = M v (w ∘ e.symm) := by
  have he (u : I → α) : w = u ∘ e ↔ u = w ∘ e.symm := by
    constructor
    · rintro rfl;funext i;simp
    · rintro rfl;funext i;simp
  simp only [slots,mul_apply,of_apply,he,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]

omit [Fintype I] [DecidableEq I] [DecidableEq K] in
theorem slots_mul (e : J ≃ I) (f : K ≃ J) :
    slots α e * slots α f = slots α (f.trans e) := by
  ext v w
  rw [slots_left]
  rfl

omit [DecidableEq I] in
theorem slots_cancel [DecidableEq α] (e : J ≃ I) :
    slots α e * slots α e.symm = 1 := by
  rw [slots_mul,Equiv.symm_trans_self]
  ext v w
  simp [slots,one_apply,eq_comm]

theorem slots_word (e : J ≃ I) (A : Matrix α β ℂ) :
    slots α e * wordOperator J A = wordOperator I A * slots β e := by
  ext v w
  rw [slots_left,slots_right]
  simpa [wordOperator] using Equiv.prod_comp e (fun i => A (v i) (w (e.symm i)))

omit [DecidableEq I] in
theorem slots_place (α : Type) (π : Perm I) : slots α π = placePermutation α π := rfl

namespace Shape
variable {d k : ℕ} (μ : Shape d k)

def classSum (I α : Type) [Fintype I] [DecidableEq I] [Fintype α] :
    Matrix (I → α) (I → α) ℂ :=
  ∑ e : μ.Box ≃ I, slots α e * μ.youngMatrix α * slots α e.symm

theorem classSum_entry (v w : I → α) :
    μ.classSum I α v w = ∑ e : μ.Box ≃ I, μ.youngMatrix α (v ∘ e) (w ∘ e) := by
  simp only [classSum,Matrix.sum_apply,slots_right,slots_left,Equiv.symm_symm]

theorem classSum_slots (e : J ≃ I) :
    slots α e * μ.classSum J α = μ.classSum I α * slots α e := by
  rw [classSum,classSum,Matrix.mul_sum,Matrix.sum_mul]
  apply Fintype.sum_equiv (Equiv.equivCongr (Equiv.refl μ.Box) e)
  intro f
  change _ = slots α (f.trans e) * μ.youngMatrix α * slots α (f.trans e).symm * slots α e
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,slots_mul,Matrix.mul_assoc _ (slots α (f.trans e).symm),
    slots_mul]
  have he : e.trans (f.trans e).symm = f.symm := by apply Equiv.ext;intro x;simp
  rw [he]

theorem classSum_word (A : Matrix α β ℂ) :
    μ.classSum I α * wordOperator I A = wordOperator I A * μ.classSum I β := by
  rw [classSum,classSum,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [Matrix.mul_assoc,slots_word,← Matrix.mul_assoc,Matrix.mul_assoc _ (μ.youngMatrix α),
    μ.youngMatrix_word,← Matrix.mul_assoc,slots_word]
  simp only [Matrix.mul_assoc]

theorem classSum_content [DecidableEq α] (v w : I → α) (h : content v ≠ content w) :
    μ.classSum I α v w = 0 := by
  obtain ⟨x,_,hd⟩ := phase_separates_content h
  have he := μ.classSum_word (I := I) (diagonal x)
  rw [wordOperator_diagonal] at he
  have hm := congrArg (fun T => T v w) he
  simp only [diagonal_mul,mul_diagonal] at hm
  by_contra hn
  exact hd (mul_left_cancel₀ hn (hm.trans (mul_comm _ _)).symm)

theorem classSum_young (ν : Shape d k) :
    μ.classSum ν.Box α * ν.youngMatrix α = ν.youngMatrix α * μ.classSum ν.Box α := by
  rw [ν.youngMatrix_sum]
  simp only [Matrix.mul_sum,Matrix.sum_mul, Matrix.smul_mul,Matrix.mul_smul,← slots_place,
    μ.classSum_slots]

theorem classSum_commute (ν : Shape d k) :
    μ.classSum I α * ν.classSum I α = ν.classSum I α * μ.classSum I α := by
  rw [show ν.classSum I α = ∑ e : ν.Box ≃ I, slots α e * ν.youngMatrix α * slots α e.symm from rfl,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro e _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,← μ.classSum_slots,Matrix.mul_assoc _ (μ.classSum ν.Box α),
    μ.classSum_young, ← Matrix.mul_assoc, Matrix.mul_assoc, ← μ.classSum_slots,Matrix.mul_assoc]

  simp only [Matrix.mul_assoc]

theorem classSum_trace [DecidableEq α] (hi : Fintype.card I = k) (A : Matrix α α ℂ) :
    (μ.classSum I α * wordOperator I A).trace =
      (k.factorial : ℂ) * (μ.youngMatrix α * wordOperator μ.Box A).trace := by
  have h (e : μ.Box ≃ I) : (slots α e * μ.youngMatrix α * slots α e.symm *
      wordOperator I A).trace = (μ.youngMatrix α * wordOperator μ.Box A).trace := by
    rw [Matrix.mul_assoc,slots_word,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,
      show slots α e.symm * slots α e = 1 from slots_cancel e.symm, Matrix.one_mul]
  have he : Fintype.card (μ.Box ≃ I) = k.factorial := by
    obtain ⟨e⟩ := Fintype.card_eq.mp (μ.card_box.trans hi.symm)
    rw [Fintype.card_equiv e,μ.card_box]
  rw [classSum, Matrix.sum_mul,Matrix.trace_sum]
  simp only [h, Finset.sum_const,Finset.card_univ,he,nsmul_eq_mul]

end Shape
end Vienna15
