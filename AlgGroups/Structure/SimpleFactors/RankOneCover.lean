/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.SL2Diff
import AlgGroups.Structure.Subgroups.SubgroupRankBound

/-!
# Groups of rank one are images of `SL₂`

Let `G` be a connected reductive group with a maximal torus `T` of dimension at most one, such that `G(k)` is perfect and nontrivial. Then the
homomorphism `SL₂ → G` for a root of `G` is surjective on `k`-points.
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- If `T` has dimension at most one, there are at most two roots `±α`. -/
theorem eq_or_eq_neg_of_finrank_charLattice_le_one (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
    (h1 : Module.finrank ℤ (CharLattice k I) ≤ 1) {α β : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (hβ : β ∈ rootSet I hT.isTorus) : β = α ∨ β = -α := by
  have := moduleFinite_charLattice I hT.isTorus
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have hli : ¬ LinearIndependent ℤ ![α, β] := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
    omega
  rw [LinearIndependent.pair_iff] at hli
  push Not at hli
  obtain ⟨s, t, hst, hne⟩ := hli
  have ht : t ≠ 0 := by
    rintro rfl
    rw [zero_smul, add_zero] at hst
    rcases smul_eq_zero.1 hst with h | h
    · exact hne h rfl
    · exact hα.1 h
  exact eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα hβ ht (n := -s)
    (by rw [neg_smul, eq_neg_iff_add_eq_zero, add_comm]; exact hst)

/-- **A perfect connected reductive group of rank at most one is an image of `SL₂`.** -/
theorem exists_sl2_surjective_of_finrank_charLattice_le_one (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) (h1 : Module.finrank ℤ (CharLattice k I) ≤ 1) (hD : derivedPoints k A = ⊤)
    [Nontrivial (WithConv (A →ₐ[k] k))] :
    ∃ φ : A →ₐc[k] SLHopf k (Fin 2), Function.Surjective (kPointsPullHom φ) := by
  rw [derivedPoints_eq_rootElements I hred hT] at hD
  obtain ⟨α, hα⟩ : ∃ α, α ∈ rootSet I hT.isTorus := by
    by_contra h
    push Not at h
    have h0 : rootPtSet I hred hT = ∅ := by
      ext g
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨α, hα, -⟩
      exact h α hα
    rw [rootElements, h0, Subgroup.closure_empty] at hD
    exact bot_ne_top hD
  obtain ⟨c, hc0, -, -, hsl⟩ := exists_sl2Hom I hred hT hα
  obtain ⟨γ, hγ, hγα⟩ := exists_cocharLatticeOf_eq I hT.isTorus
    ((weylRootDatum I hred hT).coroot α)
  obtain ⟨φ, hx, hy, -⟩ := hsl γ hγ hγα
  refine ⟨φ, ?_⟩
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← hD, rootElements, Subgroup.closure_le]
  rintro _ ⟨β, hβ, a, rfl⟩
  rcases eq_or_eq_neg_of_finrank_charLattice_le_one I hred hT h1 hα hβ with rfl | rfl
  · exact ⟨SL2.xPt a, hx a⟩
  · refine ⟨SL2.yPt (c⁻¹ * a), (hy _).trans ?_⟩
    rw [mul_inv_cancel_left₀ hc0]

end GroupScheme
end AlgebraicGeometry
