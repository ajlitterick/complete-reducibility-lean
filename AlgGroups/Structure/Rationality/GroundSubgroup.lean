/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.ScalarQuotient
import AlgGroups.Structure.Dynamic.DefinedOver
import AlgGroups.Structure.Dynamic.CommutingCocharacters

/-! # Hopf ideals over the ground field

The Hopf ideal property descends along a field extension. The proof
uses points over arbitrary test algebras and injectivity of the right
inclusion into their scalar extension.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section General

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]

/-- A scheme-theoretic intersection of closed subgroups is closed. -/
theorem isHopfIdeal_sup_of_commRing (I J : Ideal A) [I.IsHopfIdeal R] [J.IsHopfIdeal R] :
    (I ⊔ J).IsHopfIdeal R := by
  apply isHopfIdeal_of_forall_subgroup
  intro T _ _
  let H (L : Ideal A) [L.IsHopfIdeal R] :=
    ((ClosedSubgroupScheme.ofHopfIdeal R A L).pointsSubgroup (Spec[R] T)).comap
      (Spec.mapMulEquiv (R := R) (S := A) (T := T)).toMonoidHom
  refine ⟨H I ⊓ H J, fun g => ?_⟩
  rw [Subgroup.mem_inf, CommutingCocharacters.killsIdeal_sup_iff]
  exact and_congr (mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff R A I T g)
    (mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff R A J T g)

end General

theorem isHopfIdeal_extendIdeal_iff (F k : Type u) [Field F] [Field k] [Algebra F k]
    {A : Type u} [CommRing A] [HopfAlgebra F A] (I : Ideal A) :
    (extendIdeal F k I).IsHopfIdeal k ↔ I.IsHopfIdeal F := by
  refine ⟨fun h => ?_, fun h => isHopfIdeal_extendIdeal F k I⟩
  apply isHopfIdeal_of_forall_subgroup
  intro T _ _
  let j : T →ₐ[F] k ⊗[F] T := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F k).injective
  let f := (extPts F k A (k ⊗[F] T)).symm.toMonoidHom.comp (convPost F A j)
  let g := (Spec.mapMulEquiv (R := k) (S := k ⊗[F] A) (T := k ⊗[F] T)).toMonoidHom.comp f
  let K := ClosedSubgroupScheme.ofHopfIdeal k (k ⊗[F] A) (extendIdeal F k I)
  refine ⟨(K.pointsSubgroup (Spec[k] (k ⊗[F] T))).comap g, fun x => ?_⟩
  change Spec.mapMulEquiv ((extPts F k A (k ⊗[F] T)).symm (convPost F A j x)) ∈
    (ClosedSubgroupScheme.ofHopfIdeal k _ (extendIdeal F k I)).pointsSubgroup _ ↔ _
  rw [mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff, extendIdeal,
    killsIdeal_map_includeRight_iff, MulEquiv.apply_symm_apply]
  constructor
  · intro hx a ha
    exact hj ((convPost_ofConv_apply F j x a).symm.trans ((hx a ha).trans (map_zero j).symm))
  · intro hx a ha
    rw [convPost_ofConv_apply, hx a ha, map_zero]

/-- An F-defined geometric point subgroup has a Hopf ideal over F
whose scalar extension is its vanishing ideal. -/
theorem IsDefinedOver.exists_hopfIdeal {H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (h : IsDefinedOver F H) :
    ∃ I : Ideal A₀, I.IsHopfIdeal F ∧
      vanishingIdeal k (k ⊗[F] A₀) (algPoints (A := (k ⊗[F] A₀)) H) = extendIdeal F k I := by
  obtain ⟨-, I, he⟩ := h
  refine ⟨I, (isHopfIdeal_extendIdeal_iff F k I).mp ?_, he⟩
  rw [extendIdeal, ← he]
  exact isHopfIdeal_vanishingIdeal _ _ _

end AlgebraicGeometry.GroupScheme
