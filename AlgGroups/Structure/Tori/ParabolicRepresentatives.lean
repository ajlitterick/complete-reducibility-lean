/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.CocharImage

/-! # Representing a parabolic in a specified maximal torus -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
  {P : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Conjugate into a specified maximal torus in the parabolic, using
a point of the same parabolic. -/
theorem exists_cocharConj_of_maxTorus_le [IsDomain A] (c : Cocharacter k (Spec[k] A))
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g →
      Spec.mapMulEquiv g ∈ dynamicParabolic k A c) :
    ∃ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ dynamicParabolic k A c ∧
      CocharFactorsThrough I (cocharConj g c) := by
  let J := dynamicParabolicIdeal k A c
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := isDomain_dynamicParabolic (k := k) (A := A) c
  have hle : J ≤ I := le_of_forall_killsIdeal (k := k) _ _ fun g hg =>
    (killsIdeal_parabolic_iff_mem c g).mpr (h g hg)
  obtain ⟨g, hg⟩ := exists_cocharFactorsThrough_cocharConj_of_le J c
    (cocharFactorsThrough_dynamicParabolicIdeal c) (hT.map_mk J hle)
  rw [Ideal.comap_map_mk hle] at hg
  exact ⟨_, (killsIdeal_parabolic_iff_mem c _).mp (killsIdeal_kPointsPullHom_mk J g), hg⟩

/-- In a connected affine algebraic group, a parabolic containing a
maximal torus can be represented by a cocharacter of that torus. -/
theorem IsRParabolic.exists_cocharacter_of_maxTorus_le [IsDomain A] (hP : IsRParabolic k A P)
    {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (h : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A I g → Spec.mapMulEquiv g ∈ P) :
    ∃ c : Cocharacter k (Spec[k] A), CocharFactorsThrough I c ∧ P = dynamicParabolic k A c := by
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨g, hg, hc⟩ := exists_cocharConj_of_maxTorus_le c hT h
  exact ⟨_, hc, (dynamicParabolic_conj_of_mem k A c hg).symm⟩

end AlgebraicGeometry.GroupScheme
