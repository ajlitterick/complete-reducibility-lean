/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Factors
import ReductiveReps.ReductiveModule
import ReductiveReps.CommutingOperators

/-!
# Semisimplicity is detected by the simple factors

* `Comodule.isSemisimpleRepresentation_of_simpleFactors`: a module for a connected reductive group which is semisimple for each simple
  factor is semisimple (Bate, Martin and Röhrle, *Complete reducibility and commuting subgroups*, 2008, Lemma 4.5, for `GL(V)`).
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
  {V : Type*} [AddCommGroup V] [Module k V]

/-- **A module which is semisimple for each simple factor is semisimple.** -/
theorem Comodule.isSemisimpleRepresentation_of_simpleFactors (hred : IsReductive k (Spec[k] A))
    (hT : IsMaxTorusIdeal k A I) [FiniteDimensional k V] (ρ : Comodule k A V)
    (h : ∀ C, (ρ.rep.restrict (simpleFactorPoints I hred hT C)).IsSemisimpleRepresentation) : ρ.rep.IsSemisimpleRepresentation := by
  refine ρ.isSemisimpleRepresentation_of_derivedPoints hred ?_
  let S : GroupRootComponent I hred hT → Set (Module.End k V) := fun C => ρ.rep '' simpleFactorPoints I hred hT C
  have hS : ReductiveReps.IsSemisimpleFor (⋃ C, S C) := by
    refine ReductiveReps.IsSemisimpleFor.iUnion S (fun C N hN => ?_) ?_
    · obtain ⟨N', hN'⟩ := (h C).exists_isCompl ⟨N, fun g v hv => hN _ ⟨g, g.2, rfl⟩ v hv⟩
      refine ⟨N'.toSubmodule, ?_, ?_⟩
      · rintro _ ⟨g, hg, rfl⟩ v hv
        exact N'.apply_mem_toSubmodule ⟨g, hg⟩ hv
      · rw [isCompl_iff, disjoint_iff, codisjoint_iff] at hN' ⊢
        exact ⟨congrArg Subrepresentation.toSubmodule hN'.1, congrArg Subrepresentation.toSubmodule hN'.2⟩
    · rintro C D hCD _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ v
      change (ρ.rep x * ρ.rep y) v = (ρ.rep y * ρ.rep x) v
      rw [← map_mul, ← map_mul, (commute_of_mem_simpleFactorPoints I hred hT hCD hx hy).eq]
  refine ⟨fun U => ?_⟩
  have hle : ∀ C, simpleFactorPoints I hred hT C ≤ derivedPoints k A := fun C => by
    rw [derivedPoints_eq_iSup_simpleFactorPoints I hred hT]; exact le_iSup _ C
  obtain ⟨N', h1, h2⟩ := hS U.toSubmodule (by
    intro f hf v hv
    obtain ⟨C, g, hg, rfl⟩ := Set.mem_iUnion.1 hf
    exact U.apply_mem_toSubmodule ⟨g, hle C hg⟩ hv)
  have h3 : ∀ g ∈ derivedPoints k A, ∀ v ∈ N', ρ.rep g v ∈ N' := by
    intro g hg
    rw [derivedPoints_eq_iSup_simpleFactorPoints I hred hT] at hg
    induction hg using Subgroup.iSup_induction' with
    | hp C x hx => exact h1 _ (Set.mem_iUnion.2 ⟨C, x, hx, rfl⟩)
    | h1 => intro v hv; rwa [map_one]
    | hmul x y _ _ hx hy =>
      intro v hv
      rw [map_mul]; exact hx _ (hy v hv)
  refine ⟨⟨N', fun g v hv => h3 g g.2 v hv⟩, ?_⟩
  rw [isCompl_iff, disjoint_iff, codisjoint_iff] at h2 ⊢
  exact ⟨Subrepresentation.toSubmodule_injective h2.1, Subrepresentation.toSubmodule_injective h2.2⟩

end GroupScheme
end AlgebraicGeometry
