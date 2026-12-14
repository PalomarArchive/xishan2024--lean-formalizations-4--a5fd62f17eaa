module

public import Vienna15.EvaluationKernel
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
open Matrix MeasureTheory
open scoped Classical
namespace Vienna15

scoped instance unitaryCompactSpace (m n : ℕ) : CompactSpace (GlobalUnitary m n) :=
  isCompact_iff_compactSpace.mp (compact_globalUnitary m n)

scoped instance unitaryMeasurableSpace (m n : ℕ) : MeasurableSpace (GlobalUnitary m n) :=
  borel _

scoped instance unitaryBorelSpace (m n : ℕ) : BorelSpace (GlobalUnitary m n) := ⟨rfl⟩

def fullUnitaryGroup (m n : ℕ) : TopologicalSpace.PositiveCompacts (GlobalUnitary m n) :=
  ⟨⟨Set.univ,isCompact_univ⟩,by change (interior (Set.univ : Set (GlobalUnitary m n))).Nonempty
                                rw [interior_univ]; exact Set.univ_nonempty⟩

abbrev unitaryHaar (m n : ℕ) : Measure (GlobalUnitary m n) :=
  Measure.haarMeasure (fullUnitaryGroup m n)

scoped instance unitaryHaar_probability (m n : ℕ) : IsProbabilityMeasure (unitaryHaar m n) :=
  ⟨Measure.haarMeasure_self (K₀ := fullUnitaryGroup m n)⟩

variable {m n : ℕ}

abbrev MatrixPosition (m n : ℕ) := LocalPair m n × LocalPair m n

def unitaryEntry (p : MatrixPosition m n) : C(GlobalUnitary m n, ℂ) :=
  ⟨fun U => U.val p.1 p.2, continuous_subtype_val.matrix_elem p.1 p.2⟩

theorem integral_unitary_translate (f : GlobalUnitary m n → ℝ) (V : GlobalUnitary m n) :
    (∫ U, f (V * U) ∂unitaryHaar m n) = ∫ U, f U ∂unitaryHaar m n :=
  integral_mul_left_eq_self f V

theorem unitary_evaluation_bound (k : ℕ) :
    ∃ U : GlobalUnitary m n, ∀ f ∈ Submodule.span ℂ
      (Set.range (monomialFamily (unitaryEntry (m := m) (n := n)) k)),
      Complex.normSq (f U) ≤ momentB m n k *
        (∫ V, Complex.normSq (f V) ∂unitaryHaar m n) := by
  have h := exists_evaluation_bound (unitaryHaar m n)
    (monomialFamily (unitaryEntry (m := m) (n := n)) k)
  unfold momentB symmetricDimension
  rwa [Sym.card_sym_eq_choose, show Fintype.card (MatrixPosition m n) = (m*n)^2 by
    simp [MatrixPosition, LocalPair, sq]] at h

end Vienna15
