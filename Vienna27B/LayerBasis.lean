module

public import Vienna27B.RigidLayers

@[expose] public section

noncomputable section

open Matrix Finset
open scoped Matrix BigOperators ComplexOrder

namespace Vienna27B

variable {n d h : ℕ}

/-- An orthonormal basis of the range of a self-adjoint projection. -/
theorem projection_basis (T : Op n) (hs : Tᴴ = T) (hp : T * T = T) :
    ∃ h : ℕ, ∃ C : Matrix (Fin n) (Fin h) ℂ, Cᴴ * C = 1 ∧ C * Cᴴ = T := by
  classical
  have hh : T.IsHermitian := hs
  let v : Fin n → ℂ := RCLike.ofReal ∘ hh.eigenvalues
  let U : Op n := hh.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self hh.eigenvectorUnitary
  have ht : T = U * diagonal v * Uᴴ := hh.spectral_theorem
  have he : diagonal v * diagonal v = diagonal v := by
    let E := Unitary.conjStarAlgAut ℂ (Op n) (star hh.eigenvectorUnitary)
    have hE : E T = diagonal v := hh.conjStarAlgAut_star_eigenvectorUnitary
    rw [← hE, ← map_mul, hp]
  rw [diagonal_mul_diagonal] at he
  have hev (k : Fin n) : v k = 0 ∨ v k = 1 := by
    have h : v k * v k = v k := congrFun (diagonal_injective he) k
    exact (mul_eq_zero.mp (show v k * (v k - 1) = 0 by rw [mul_sub, h, mul_one, sub_self])).imp
      id sub_eq_zero.mp
  let J := {k : Fin n // v k = 1}
  let e := (Fintype.equivFin J).symm
  let C : Matrix (Fin n) (Fin (Fintype.card J)) ℂ := fun a i => U a (e i).val
  refine ⟨Fintype.card J, C, ?_, ?_⟩
  · ext i j : 1
    change (Uᴴ * U) (e i).val (e j).val = _
    rw [hu, one_apply, one_apply]
    simp only [Subtype.val_inj, e.injective.eq_iff]
  · rw [ht]
    ext i j : 1
    let f (k : Fin n) := U i k * star (U j k)
    calc
      _ = ∑ k : J, f k.val := Equiv.sum_comp e (fun k : J => f k.val)
      _ = ∑ k ∈ univ.filter (fun k => v k = 1), f k :=
        (sum_subtype _ (by simp) f).symm
      _ = _ := by
        rw [sum_filter, Matrix.mul_apply]
        apply sum_congr rfl
        intro k _
        rw [mul_diagonal, conjTranspose_apply]
        rcases hev k with h|h <;> simp [h, f]

def layer (P : Strategy n d) (C : Matrix (Fin n) (Fin h) ℂ) (k : ℕ) :=
  twistedMode P 0 k * C

/-- The range of T₁ is the last layer in the Fourier coordinates. -/
def layerBasis (P : Strategy n d) (C : Matrix (Fin n) (Fin h) ℂ) :
    Matrix (Fin n) (Fin d × Fin h) ℂ :=
  fun x y => layer P C y.1.rev.val x y.2

theorem layer_isometry {P : Strategy n d} (hp : IsProjective P)
    {C : Matrix (Fin n) (Fin h) ℂ} (hc : Cᴴ * C = 1) (k : ℕ) :
    (layer P C k)ᴴ * layer P C k = 1 := by
  rw [layer, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (twistedMode P 0 k)ᴴ,
    (hp.twisted_unitary 0 k).2, Matrix.one_mul, hc]

theorem layerBasis_mul (P : Strategy n d) (C : Matrix (Fin n) (Fin h) ℂ) :
    layerBasis P C * (layerBasis P C)ᴴ =
      ∑ k ∈ range d, layer P C k * (layer P C k)ᴴ := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => layer P C k * (layer P C k)ᴴ),
    ← Equiv.sum_comp Fin.revPerm (fun k : Fin d => layer P C k.val * (layer P C k.val)ᴴ)]
  ext i j : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  rfl

variable [NeZero d] {P : Strategy n d} {C : Matrix (Fin n) (Fin h) ℂ}

theorem ZeroCost.partial_sum (hp : ZeroCost P) (hn : 0 < n) (hc : C * Cᴴ = layerProjection P 1)
    (j : ℕ) (hj : j ≤ d) :
    ∑ k ∈ range j, layer P C k * (layer P C k)ᴴ = layerProjection P j := by
  rw [← hp.layer_sum hn j hj]
  apply sum_congr rfl
  intro k _
  rw [layer, conjTranspose_mul, ← hc]
  simp only [Matrix.mul_assoc]

theorem ZeroCost.layerBasis_unitary (hp : ZeroCost P) (hn : 0 < n)
    (hi : Cᴴ * C = 1) (hc : C * Cᴴ = layerProjection P 1) :
    n = d * h ∧ (layerBasis P C)ᴴ * layerBasis P C = 1 ∧
      layerBasis P C * (layerBasis P C)ᴴ = 1 := by
  let W := layerBasis P C
  have hw : W * Wᴴ = 1 := by
    rw [show W = layerBasis P C from rfl, layerBasis_mul, hp.partial_sum hn hc d le_rfl,
      layerProjection_end P (NeZero.pos d)]
  have he : (n : ℂ) = d * (h : ℂ) := by
    have ht := congrArg Matrix.trace hw.symm
    change (1 : Op n).trace = (layerBasis P C * (layerBasis P C)ᴴ).trace at ht
    rw [trace_one, Fintype.card_fin, layerBasis_mul, trace_sum] at ht
    have hb (k : ℕ) : (layer P C k * (layer P C k)ᴴ).trace = (h : ℂ) := by
      rw [trace_mul_comm, layer_isometry hp.projective hi, trace_one, Fintype.card_fin]
    simpa only [hb, sum_const, card_range, nsmul_eq_mul] using ht
  refine ⟨by exact_mod_cast he, ?_, hw⟩
  let B := 1 - Wᴴ * W
  have hs : Bᴴ = B := by
    simp only [B, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one]
  have hb : B * B = B := by
    have hx : Wᴴ * W * (Wᴴ * W) = Wᴴ * W := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ W, hw, Matrix.one_mul]
    unfold B
    rw [sub_mul, one_mul, mul_sub, mul_one, hx, sub_self, sub_zero]
  have h0 : B.trace = 0 := by
    rw [show B = 1 - Wᴴ * W from rfl, trace_sub, trace_mul_comm, hw, trace_one, trace_one,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul, he, sub_self]
  have hz : B = 0 := trace_mul_conjTranspose_self_eq_zero_iff.mp (by rw [hs, hb, h0])
  exact (sub_eq_zero.mp hz).symm

theorem ZeroCost.exists_layerBasis (hp : ZeroCost P) (hn : 0 < n) :
    ∃ h : ℕ, ∃ C : Matrix (Fin n) (Fin h) ℂ, C * Cᴴ = layerProjection P 1 ∧
      n = d*h ∧ (layerBasis P C)ᴴ * layerBasis P C = 1 ∧
      layerBasis P C * (layerBasis P C)ᴴ = 1 := by
  obtain ⟨hs,ht⟩ := hp.layer_projection hn (NeZero.pos d)
  obtain ⟨h,C,hi,hc⟩ := projection_basis _ hs ht
  exact ⟨h,C,hc,hp.layerBasis_unitary hn hi hc⟩

omit [NeZero d] in
theorem layer_orthogonal (hw : (layerBasis P C)ᴴ * layerBasis P C = 1)
    (i k : ℕ) (hi : i < d) (hk : k < d) :
    (layer P C i)ᴴ * layer P C k = if i = k then 1 else 0 := by
  ext a b : 1
  let u : Fin d := ⟨i,hi⟩
  let v : Fin d := ⟨k,hk⟩
  have h := congrArg (fun M => M (u.rev,a) (v.rev,b)) hw
  have hu : u.rev = v.rev ↔ i = k := by
    change Fin.revPerm u = Fin.revPerm v ↔ i = k
    rw [Fin.revPerm.injective.eq_iff, Fin.ext_iff]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, layerBasis, Fin.rev_rev, one_apply,
    Prod.mk.injEq, hu] at h
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  by_cases hik : i = k
  · rw [ite_eq_left hik, one_apply]
    simpa only [hik, u, v, true_and] using h
  · rw [ite_eq_right hik, Matrix.zero_apply]
    simpa only [hik, u, v, false_and, ite_false] using h

theorem ZeroCost.layer_action (hp : ZeroCost P) (hn : 0 < n)
    (hc : C * Cᴴ = layerProjection P 1) (hw : (layerBasis P C)ᴴ * layerBasis P C = 1)
    (j k : ℕ) (hj : j ≤ d) (hk : k < d) :
    layerProjection P j * layer P C k = if k < j then layer P C k else 0 := by
  rw [← hp.partial_sum hn hc j hj, Matrix.sum_mul]
  calc
    _ = ∑ i ∈ range j, if i = k then layer P C k else 0 := by
      apply sum_congr rfl
      intro i hi
      rw [Matrix.mul_assoc, layer_orthogonal hw _ _ ((mem_range.mp hi).trans_le hj) hk]
      split
      next h => rw [h, Matrix.mul_one]
      next => rw [Matrix.mul_zero]
    _ = _ := by simp

end Vienna27B
