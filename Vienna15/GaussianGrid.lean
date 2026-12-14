module

public import Vienna15.SchurPolynomial
public import Mathlib.Data.Int.Interval

@[expose] public section

noncomputable section
open scoped Classical
namespace Vienna15

def gridRadius (d k : ℕ) := 4 * d^2 * k
def gridSize (d k : ℕ) := (8 * d^2 * k + 1) ^ (2*d*(d+1)) - 1

abbrev GridAxis (d k : ℕ) :=
  ↥(Finset.Icc (-(gridRadius d k : ℤ)) (gridRadius d k : ℤ))

abbrev GridEntry (d k : ℕ) := GridAxis d k × GridAxis d k

def gridZero (d k : ℕ) : GridEntry d k :=
  let a : GridAxis d k := ⟨0,Finset.mem_Icc.mpr
    ⟨neg_nonpos.mpr (Int.natCast_nonneg _),Int.natCast_nonneg _⟩⟩
  (a,a)

abbrev GridArray (α : Type) [Fintype α] (k : ℕ) :=
  α → Option α → GridEntry (Fintype.card α) k

abbrev GaussianGrid (α : Type) [Fintype α] (k : ℕ) :=
  {Z : GridArray α k // Z ≠ fun _ _ => gridZero (Fintype.card α) k}

variable {α : Type} [Fintype α] {k : ℕ}

def gridMatrix (Z : GaussianGrid α k) (i : α) (j : Option α) : GaussianInt :=
  ⟨(Z.val i j).1.val,(Z.val i j).2.val⟩

theorem gridAxis_card (d k : ℕ) : Fintype.card (GridAxis d k) = 8 * d^2 * k + 1 := by
  rw [Fintype.card_coe, Int.card_Icc, gridRadius]
  rw [show 8*d^2*k = 2 * (4*d^2*k) from by ring]
  omega

theorem gaussianGrid_card (α : Type) [Fintype α] (k : ℕ) :
    Fintype.card (GaussianGrid α k) = gridSize (Fintype.card α) k := by
  unfold GaussianGrid
  rw [Fintype.card_subtype_compl (fun Z : GridArray α k =>
    Z = fun _ _ => gridZero (Fintype.card α) k), Fintype.card_subtype_eq]
  unfold GridArray GridEntry gridSize
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
    gridAxis_card, ← sq, ← pow_mul, ← pow_mul,
    mul_comm (Fintype.card α + 1) (Fintype.card α), ← mul_assoc 2 (Fintype.card α)]

theorem gridMatrix_ne_zero (Z : GaussianGrid α k) :
    ∃ i j, gridMatrix Z i j ≠ 0 := by
  by_contra! h
  apply Z.property
  funext i j
  exact Prod.ext (Subtype.ext (congrArg Zsqrtd.re (h i j)))
    (Subtype.ext (congrArg Zsqrtd.im (h i j)))

theorem gridMatrix_bounds (Z : GaussianGrid α k) (i : α) (j : Option α) :
    let R := (gridRadius (Fintype.card α) k : ℤ)
    (gridMatrix Z i j).re ∈ Set.Icc (-R) R ∧ (gridMatrix Z i j).im ∈ Set.Icc (-R) R :=
  ⟨Finset.mem_Icc.mp (Z.val i j).1.property, Finset.mem_Icc.mp (Z.val i j).2.property⟩

theorem grid_contains_identity (α : Type) [Fintype α] [Nonempty α] (hk : 1 ≤ k) :
    ∃ Z : GaussianGrid α k, (∀ i j, gridMatrix Z i (some j) = if i = j then 1 else 0) ∧
      ∀ i, gridMatrix Z i none = 0 := by
  let d := Fintype.card α
  have hd : 0 < d := Fintype.card_pos
  have hR : 0 < gridRadius d k := by unfold gridRadius; positivity
  let one : GridEntry d k :=
    (⟨1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩⟩,(gridZero d k).2)
  let A : GridArray α k := fun i j => if some i = j then one else gridZero d k
  have hne : A ≠ fun _ _ => gridZero d k := by
    intro h
    obtain ⟨i⟩ := ‹Nonempty α›
    have hh := congrArg (fun Z : GridArray α k => (Z i (some i)).1.val) h
    simp [A,one,gridZero] at hh
  refine ⟨⟨A,hne⟩,?_,?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      simp only [gridMatrix,A,ite_true]
      rfl
    · simp only [gridMatrix,A,Option.some.injEq,h,ite_false]
      rfl
  · intro i
    simp only [gridMatrix,A,reduceCtorEq,ite_false]
    rfl

end Vienna15
