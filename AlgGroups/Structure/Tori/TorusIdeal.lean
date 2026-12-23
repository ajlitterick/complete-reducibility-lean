/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Tori.SolvableMaximalTori

/-!
# Torus ideals and maximal torus ideals

A closed torus of an affine group scheme `G = Spec A` is given by its Hopf ideal. `IsTorusIdeal` is the condition on the ideal, and `IsMaxTorusIdeal` says that the
torus is maximal, so that the ideal is minimal among torus ideals.

* `isMaxTorusIdeal_iff`: the definition with the Hopf ideal and domain conditions as instances.
* `IsMaxTorusIdeal.forall_eq`: maximality in the same form.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]

variable (k A) in
/-- `I` is a Hopf ideal of `A` with `A ⧸ I` a domain and `Spec (A ⧸ I)` a torus. -/
structure IsTorusIdeal (I : Ideal A) : Prop where
  isHopfIdeal : I.IsHopfIdeal k
  isDomain : IsDomain (A ⧸ I)
  isTorus : IsTorus k (Spec[k] (A ⧸ I))

variable (k A) in
/-- `Spec (A ⧸ I)` is a maximal torus of `Spec A`: `I` is a torus ideal, and it is minimal among
torus ideals. -/
structure IsMaxTorusIdeal (I : Ideal A) : Prop extends IsTorusIdeal k A I where
  eq_of_le : ∀ J : Ideal A, IsTorusIdeal k A J → J ≤ I → J = I

/-- `IsMaxTorusIdeal` in terms of the unbundled hypotheses used elsewhere in the library. -/
lemma isMaxTorusIdeal_iff (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)] :
    IsMaxTorusIdeal k A I ↔
      IsTorus k (Spec[k] (A ⧸ I)) ∧
      ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
        IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I → J = I :=
  ⟨fun h => ⟨h.isTorus, fun J _ _ hJ hle => h.eq_of_le J ⟨inferInstance, inferInstance, hJ⟩ hle⟩,
    fun ⟨hT, hmax⟩ => ⟨⟨inferInstance, inferInstance, hT⟩, fun J hJ hle => by
      obtain ⟨_, _, hJT⟩ := hJ
      exact hmax J hJT hle⟩⟩

/-- The maximality clause of `IsMaxTorusIdeal`, in unbundled form. -/
lemma IsMaxTorusIdeal.forall_eq {I : Ideal A} (h : IsMaxTorusIdeal k A I) :
    ∀ (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)],
      IsTorus k (Spec[k] (A ⧸ J)) → J ≤ I → J = I :=
  fun J _ _ hJ hle => h.eq_of_le J ⟨inferInstance, inferInstance, hJ⟩ hle

end GroupScheme
end AlgebraicGeometry
