module

public import Vienna15.OuterCount
public import Vienna15.BlockSignature

@[expose] public section

noncomputable section
open Matrix Filter
open scoped Classical Topology
namespace Vienna15

abbrev OuterIndex (m n : ℕ) := OuterBlockIndex m n × GIndex m n

variable {m n : ℕ} (s : LocalPair m n → ℝ)

def outerMatrix (ε η : ℝ) : Matrix (OuterIndex m n) (OuterIndex m n) ℝ :=
  blockDiagonal fun g => outerBlock s g ε η

theorem outerMatrix_symm (ε η : ℝ) : (outerMatrix s ε η).IsSymm :=
  symm_blockDiagonal _ fun g => outerBlock_symm s g ε η

def totalOuterCount (η : ℝ) := ∑ g : GIndex m n, outerCount s g η

theorem totalOuterCount_pos (η : ℝ) :
    0 < totalOuterCount s η ↔ ∃ g : GIndex m n, ∃ x : OuterRoot s g η, x.val ∈ omegaSet s := by
  simp only [totalOuterCount, Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),
    Finset.mem_univ, true_and, outerCount_pos_iff]

theorem outerMatrix_exact_count_of_nonneg (hs : ∀ i, 0 ≤ s i) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (outerMatrix s ε η) =
      totalOuterCount s η * (2 * ((innerT m n).factorial : ℤ)) := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ g : GIndex m n,
      matrixSignature (outerBlock s g ε η) =
        outerCount s g η * (2 * ((innerT m n).factorial : ℤ)) :=
    eventually_all.mpr fun g => outerBlock_exact_count_of_nonneg s hs g η hη
  filter_upwards [h] with ε hε
  rw [outerMatrix, matrixSignature_blockDiagonal _ (fun g => outerBlock_symm s g ε η),
    totalOuterCount, Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun g _ => hε g

theorem outerMatrix_exact_count (hs : ProbabilitySpectrum s) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, matrixSignature (outerMatrix s ε η) =
      totalOuterCount s η * (2 * ((innerT m n).factorial : ℤ)) :=
  outerMatrix_exact_count_of_nonneg s hs.1 η hη

theorem outerMatrix_sign_variations (hs : ProbabilitySpectrum s) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let l := polynomialSignedEntries (outerMatrix s ε η).charpoly
      (variations l : ℤ) - variations (l.map parityFlip) =
        totalOuterCount s η * (2 * ((innerT m n).factorial : ℤ)) := by
  filter_upwards [outerMatrix_exact_count s hs η hη] with ε hε
  exact (matrixSignature_eq_charpoly_variations _ (outerMatrix_symm s ε η)).symm.trans hε

theorem totalOuterCount_zero_of_ase (hs : ProbabilitySpectrum s)
    (h : AbsolutelySeparable s) (η : ℝ) : totalOuterCount s η = 0 := by
  by_contra! hpos
  obtain ⟨g,x,hx⟩ := (totalOuterCount_pos s η).mp (Nat.pos_of_ne_zero hpos)
  exact (not_absolutelySeparable_iff_omega s hs).mpr ⟨x.val,hx⟩ h

end Vienna15
