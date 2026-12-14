module

public import Vienna15.StrictWitnessEquivalence

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Elementwise
open Matrix Set

namespace Vienna15

/-- A strict comparison against every point of a compact parameter set is open. -/
theorem strict_compact_profile_open {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsCompact K) (f : X × Y → ℝ) (hf : Continuous f)
    (g : X → ℝ) (hg : Continuous g) :
    IsOpen {x : X | ∀ y ∈ K, f (x, y) < g x} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfc : Continuous (fun z : X × K => f (z.1, (z.2 : Y))) :=
    hf.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hbad : IsClosed ((Prod.fst : X × K → X) ''
      {z : X × K | g z.1 ≤ f (z.1, (z.2 : Y))}) :=
    isClosedMap_fst_of_compactSpace _ (isClosed_le (hg.comp continuous_fst) hfc)
  convert hbad.isOpen_compl using 1
  ext x
  constructor
  · intro hx h
    obtain ⟨⟨u,y⟩, hle, rfl⟩ := h
    exact (not_le_of_gt (hx y y.property)) hle
  · intro hx y hy
    exact lt_of_not_ge (fun hle => hx ⟨(x, ⟨y, hy⟩), hle, rfl⟩)

private theorem continuous_matrixMass (m n : ℕ) :
    Continuous (matrixMass : PairOperator m n → ℝ) := by
  unfold matrixMass
  exact continuous_finsetSum _ (fun i _ =>
    continuous_finsetSum _ (fun j _ =>
      Complex.continuous_normSq.comp (continuous_id.matrix_elem i j)))

private theorem continuous_spectralWitnessValue {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) :
    Continuous (spectralWitnessValue spectrum : PairOperator m n → ℝ) := by
  let d : PairOperator m n := diagonal (fun i => (spectrum i : ℂ))
  have hZ : Continuous (id : PairOperator m n → PairOperator m n) := continuous_id
  have hG : Continuous (fun Z : PairOperator m n => Zᴴ * Z) :=
    hZ.matrix_conjTranspose.matrix_mul hZ
  have hD : Continuous (fun _ : PairOperator m n => d) := continuous_const
  exact Complex.continuous_re.comp (hD.matrix_mul hG).matrix_trace

private abbrev LocalVectors (m n : ℕ) := (Fin m → ℂ) × (Fin n → ℂ)

private def witnessProfile {m n : ℕ} (p : PairOperator m n × LocalVectors m n) : ℝ :=
  traceFunctional (p.1 * p.1ᴴ) (pureProductProjector p.2.1 p.2.2)

private theorem continuous_witnessProfile (m n : ℕ) :
    Continuous (@witnessProfile m n) := by
  let P := PairOperator m n × LocalVectors m n
  have hZ : Continuous (Prod.fst : P → PairOperator m n) := continuous_fst
  have hG : Continuous (fun p : P => p.1 * p.1ᴴ) :=
    hZ.matrix_mul hZ.matrix_conjTranspose
  have hP₀ : Continuous (fun p : LocalVectors m n => pureProductProjector p.1 p.2) := by
    unfold pureProductProjector
    fun_prop
  have hP : Continuous (fun p : P => pureProductProjector p.2.1 p.2.2) :=
    hP₀.comp continuous_snd
  change Continuous (fun p : P => (Matrix.trace ((p.1 * p.1ᴴ) *
      pureProductProjector p.2.1 p.2.2)).re)
  exact Complex.continuous_re.comp (hG.matrix_mul hP).matrix_trace

/-- The exact set of open-unit-ball strict witnesses is open in matrix coordinates. -/
theorem isOpen_strict_unit_ball_witnesses {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) :
    IsOpen {Z : PairOperator m n | matrixMass Z < 1 ∧
      ∃ c : ℝ, (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
        traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧
      c < spectralWitnessValue spectrum Z} := by
  let K : Set (LocalVectors m n) := {a | IsUnitVector a} ×ˢ {b | IsUnitVector b}
  have hK : IsCompact K := (compact_local_unit_vectors m).prod (compact_local_unit_vectors n)
  let M := PairOperator m n
  let S (c : ℝ) : Set M :=
    {Z : M | ∀ p ∈ K, witnessProfile (Z,p) < c} ∩
      {Z : M | c < spectralWitnessValue spectrum Z}
  have hS (c : ℝ) : IsOpen (S c) :=
    (strict_compact_profile_open hK witnessProfile (continuous_witnessProfile m n)
      (fun _ : M => c) continuous_const).inter
      (isOpen_lt continuous_const (continuous_spectralWitnessValue spectrum))
  have h : IsOpen ({Z : M | matrixMass Z < 1} ∩ ⋃ c : ℝ, S c) :=
    (isOpen_lt (continuous_matrixMass m n) continuous_const).inter (isOpen_iUnion hS)
  convert h using 1
  ext Z
  constructor
  · rintro ⟨hZ,c,ha,hc⟩
    exact ⟨hZ, Set.mem_iUnion.mpr ⟨c,fun p hp => ha p.1 p.2 hp.1 hp.2,hc⟩⟩
  · rintro ⟨hZ,hm⟩
    obtain ⟨c,ha,hc⟩ := Set.mem_iUnion.mp hm
    exact ⟨hZ,c,fun a b ha₀ hb₀ => ha (a,b) ⟨ha₀,hb₀⟩,hc⟩


/-- Absolute separability fails exactly when the set of open-unit-ball
strict witnesses is nonempty. -/
theorem not_absolutelySeparable_iff_nonempty_open_witnesses {m n : ℕ}
    (spectrum : LocalPair m n → ℝ) (hs : ProbabilitySpectrum spectrum) :
    (¬ AbsolutelySeparable spectrum) ↔
      {Z : PairOperator m n | matrixMass Z < 1 ∧
        ∃ c : ℝ, (∀ (a : Fin m → ℂ) (b : Fin n → ℂ), IsUnitVector a → IsUnitVector b →
          traceFunctional (Z * Zᴴ) (pureProductProjector a b) < c) ∧
        c < spectralWitnessValue spectrum Z}.Nonempty := by
  rw [not_absolutelySeparable_iff_strict_unit_ball_witness spectrum hs]
  constructor
  · rintro ⟨Z,c,hZ,hp,hc⟩
    exact ⟨Z,hZ,c,hp,hc⟩
  · rintro ⟨Z,hZ,c,hp,hc⟩
    exact ⟨Z,c,hZ,hp,hc⟩

end Vienna15
