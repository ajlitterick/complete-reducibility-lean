import ReductiveReps.SmallDimension.Natural

/-! # Weights of the natural representation

The diagonal weights are distinct basis vectors in the character lattice.
In particular the difference of any two distinct weights is primitive. -/

open CategoryTheory AlgebraicGeometry WithConv
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
local notation "A" => GLHopf k (Fin n)
local notation "T" => glTorusIdeal k n
local notation "X" => CharLattice k T
local notation "V" => Fin n → k
local notation "σ" => natural k n
noncomputable def coord (k : Type u) [Field k] [IsAlgClosed k] {n : ℕ} (i : Fin n) : CharLattice k (glTorusIdeal k n) :=
  (wtCharEquiv k (isLinearSplit_gl k n).closure_eq).symm (wtVec (glWeights n) i)

theorem natural_entry {μ : X} {v : V} (hv : v ∈ wt T σ μ) {i : Fin n} (hi : v i ≠ 0) :
    μ = coord k i := by
  apply torusVal_injective (isMaxTorusIdeal_glTorus k n).isTorus
  ext t
  have h := congrFun (hv t.val (kills_torusPts t)) i
  have ht : ∀ j ≠ i, t.val.ofConv (glX k (Fin n) i j) = 0 := fun j hj =>
    kills_torusPts t _ (Ideal.Quotient.eq_zero_iff_mem.mp (mk_glX_eq_zero i j (Ne.symm hj) (glWeights n)))
  rw [natural,stdRep_apply,Finset.sum_eq_single i] at h
  · apply mul_right_cancel₀ hi
    rw [torusVal_apply,torusVal_apply,torusPtChar_ofAdd _ _ _ (coord k i),coord,wtGroupLike_val]
    exact h.symm
  · intro j _ hj
    change t.val.ofConv (glX k (Fin n) i j) * v j = 0
    rw [ht j hj,zero_mul]
  · simp

theorem natural_weight {μ : X} (hμ : wt T σ μ ≠ ⊥) : ∃ i, μ = coord k i := by
  obtain ⟨v,hv,hv0⟩ := (wt T σ μ).ne_bot_iff.mp hμ
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv0
  exact ⟨i,natural_entry hv hi⟩

theorem natural_difference {μ ν α : X} (hμ : wt T σ μ ≠ ⊥) (hν : wt T σ ν ≠ ⊥)
    (h : μ ≠ ν) {m : ℤ} (hm : μ - ν = m • α) : m ∣ 1 := by
  obtain ⟨i,rfl⟩ := natural_weight hμ
  obtain ⟨j,rfl⟩ := natural_weight hν
  have hij : i ≠ j := fun e => h (e ▸ rfl)
  let e := wtCharEquiv k (isLinearSplit_gl k n).closure_eq
  have he := congrArg e hm
  unfold e coord at he
  rw [map_sub,map_zsmul,AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply] at he
  refine ⟨(e α).down i, ?_⟩
  simpa [e,wtVec,glWeights,ClassicalRoots.eps,Pi.single_apply,hij,hij.symm,
    zsmul_eq_mul] using congrFun (congrArg ULift.down he) i

end AlgebraicGeometry.GroupScheme.BHMR
