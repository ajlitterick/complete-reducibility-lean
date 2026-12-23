/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootDatum.SimplyConnected
import AlgGroups.RootData.G2Roots
import AlgGroups.RootData.ExceptionalCartanData
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-!
# `G₂` root data of groups

If a connected reductive group `G` with maximal torus `T` is of Dynkin type `G₂`
(`IsOfDynkinType`), its root datum has a base with support `{α, β}`, `α` short and `β` long, with
`⟨β, α^∨⟩ = -3`, `⟨α, β^∨⟩ = -1` (`RootPairing.G2.IsG2Base`), so all of the root-datum facts in
`AlgGroups.RootData.G2Roots` (the six positive roots, the pairings, the `A₂` subsystem
`{β, 3α + β, 3α + 2β}`, the action of `s_α`) apply to `reductiveRootDatum`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- A group of type `G₂` has a base `B` of its root datum with support `{α, β}` (`α` short, `β`
long) such that `⟨β, α^∨⟩ = -3` and `⟨α, β^∨⟩ = -1`. -/
theorem IsOfDynkinType.exists_isG2Base (hG : IsOfDynkinType I hred hT SimpleDynkinType.G2) :
    ∃ (B : (reductiveRootDatum I hred hT).Base) (i j : rootSet I hT.isTorus),
      RootPairing.G2.IsG2Base B i j := by
  let := isReduced_reductiveRootDatum I hred hT
  let := finite_rootSet_subtype I hT
  obtain ⟨b, e, hK⟩ := hG
  let a0 : Fin SimpleDynkinType.G2.rank := ⟨0, by decide⟩
  let a1 : Fin SimpleDynkinType.G2.rank := ⟨1, by decide⟩
  have h10 := congrFun (congrFun hK a1) a0
  have h01 := congrFun (congrFun hK a0) a1
  simp only [Matrix.submatrix_apply] at h10 h01
  rw [show SimpleDynkinType.G2.cartanMatrix = SimpleDynkinType.cartanMatrixG2 from rfl,
    SimpleDynkinType.cartanMatrixG2_eq] at h10 h01
  have hp10 : (reductiveRootDatum I hred hT).pairing (e a1 : rootSet I hT.isTorus)
      (e a0 : rootSet I hT.isTorus) = -1 := by
    have := b.algebraMap_cartanMatrixIn_apply (S := ℤ) (e a1) (e a0)
    simp only [eq_intCast, Int.cast_id] at this
    rw [← this]; exact h10.trans (by rfl)
  have hp01 : (reductiveRootDatum I hred hT).pairing (e a0 : rootSet I hT.isTorus)
      (e a1 : rootSet I hT.isTorus) = -3 := by
    have := b.algebraMap_cartanMatrixIn_apply (S := ℤ) (e a0) (e a1)
    simp only [eq_intCast, Int.cast_id] at this
    rw [← this]; exact h01.trans (by rfl)
  refine ⟨b, (e a1 : rootSet I hT.isTorus), (e a0 : rootSet I hT.isTorus), ⟨?_, ?_, hp01, hp10⟩⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := e.surjective ⟨x, hx⟩
      have hy' : x = (e y : rootSet I hT.isTorus) := congrArg Subtype.val hy.symm
      fin_cases y
      · right; exact hy'
      · left; exact hy'
    · rintro (rfl | rfl)
      · exact (e a1).2
      · exact (e a0).2
  · intro h
    have := e.injective (Subtype.ext h)
    exact absurd this (by simp [a0, a1, Fin.ext_iff])

end GroupScheme
end AlgebraicGeometry
