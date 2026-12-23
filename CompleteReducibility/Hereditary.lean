/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.NormalSubgroupCR

/-!
# `G`-hereditary subgroups

Following Litterick–Stewart–Thomas, Definition 2.47: a reductive
subgroup `K` of `G` is *`G`-ascending hereditary* if every connected `K`-cr subgroup of `K` is
`G`-cr, *`G`-descending hereditary* if every connected `G`-cr subgroup of `K` is `K`-cr, and
*`G`-hereditary* if both hold. Only connected (closed) subgroups of `K` are considered; `K` itself
may be disconnected.

* `IsGHereditaryHom f`: for a surjective bialgebra map `f : A → C` (so `K = Spec C` is a closed
  subgroup of `G = Spec A`, embedded on `k`-points by `kPointsPullHom f`), `K` is reductive and
  a closed connected `X ≤ K(k)` is `K`-cr iff it is `G`-cr. This form is used for subgroups given
  by a chain of quotients, such as `[H, H] = Spec ((A ⧸ I_H) ⧸ D)`.
* `IsGHereditary I`: the same for `K = Spec (A ⧸ I)`, `I` a Hopf ideal.
* `derivedOfQuotientHom`: the derived subgroup of `H = Spec (A ⧸ I_H)` as a closed subgroup of `G`.

Examples are in `CompleteReducibility.HereditaryExamples`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

omit [IsAlgClosed k] in
/-- Pulling back `k`-points along a composite of bialgebra maps. -/
lemma kPointsPullHom_comp {A C D : Type u} [CommRing A] [HopfAlgebra k A] [CommRing C]
    [HopfAlgebra k C] [CommRing D] [HopfAlgebra k D] (f : A →ₐc[k] C) (g : C →ₐc[k] D) :
    kPointsPullHom (k := k) (g.comp f) = (kPointsPullHom f).comp (kPointsPullHom g) := rfl

section Def

variable (k) {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **`G`-hereditary closed subgroups**. Let `f : A → C` be a surjective bialgebra map,
so that `K = Spec C` is a closed subgroup of `G = Spec A` with `k`-points embedded by
`kPointsPullHom f`. Then `K` is `G`-hereditary if `K` is reductive and every closed connected
subgroup `X ≤ K(k)` is `K`-completely reducible iff it is `G`-completely reducible (that is, `K` is
both `G`-ascending and `G`-descending hereditary). -/
def IsGHereditaryHom {C : Type u} [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] C) : Prop :=
  Function.Surjective f ∧ IsReductive k (Spec[k] C) ∧
    ∀ X : Subgroup (WithConv (C →ₐ[k] k)), IsConnectedClosedPoints X →
      (IsGCompletelyReducible k C (X.map (Spec.mapMulEquiv (R := k) (S := C) (T := k)).toMonoidHom) ↔
        IsGCompletelyReducible k A
          ((X.map (kPointsPullHom f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))

/-- **`G`-ascending hereditary** closed subgroups: `K = Spec C`
is a reductive closed subgroup of `G = Spec A` (via a surjective bialgebra map `f : A → C`) such
that every closed connected `K`-completely reducible subgroup of `K` is `G`-completely reducible. -/
def IsGAscendingHereditaryHom {C : Type u} [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] C) : Prop :=
  Function.Surjective f ∧ IsReductive k (Spec[k] C) ∧
    ∀ X : Subgroup (WithConv (C →ₐ[k] k)), IsConnectedClosedPoints X →
      IsGCompletelyReducible k C (X.map (Spec.mapMulEquiv (R := k) (S := C) (T := k)).toMonoidHom) →
        IsGCompletelyReducible k A
          ((X.map (kPointsPullHom f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)

/-- **`G`-descending hereditary** closed subgroups: `K = Spec C`
is a reductive closed subgroup of `G = Spec A` such that every closed connected `G`-completely
reducible subgroup of `K` is `K`-completely reducible. -/
def IsGDescendingHereditaryHom {C : Type u} [CommRing C] [HopfAlgebra k C] (f : A →ₐc[k] C) : Prop :=
  Function.Surjective f ∧ IsReductive k (Spec[k] C) ∧
    ∀ X : Subgroup (WithConv (C →ₐ[k] k)), IsConnectedClosedPoints X →
      IsGCompletelyReducible k A
          ((X.map (kPointsPullHom f)).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) →
        IsGCompletelyReducible k C (X.map (Spec.mapMulEquiv (R := k) (S := C) (T := k)).toMonoidHom)

omit [IsAlgClosed k] in
/-- `G`-hereditary is the conjunction of `G`-ascending and `G`-descending hereditary. -/
lemma isGHereditaryHom_iff_ascending_and_descending {C : Type u} [CommRing C] [HopfAlgebra k C]
    (f : A →ₐc[k] C) :
    IsGHereditaryHom k f ↔ IsGAscendingHereditaryHom k f ∧ IsGDescendingHereditaryHom k f :=
  ⟨fun ⟨hs, hr, h⟩ => ⟨⟨hs, hr, fun X hX => (h X hX).1⟩, ⟨hs, hr, fun X hX => (h X hX).2⟩⟩,
    fun ⟨⟨hs, hr, ha⟩, ⟨_, _, hd⟩⟩ => ⟨hs, hr, fun X hX => ⟨ha X hX, hd X hX⟩⟩⟩

/-- Ideal form of `IsGAscendingHereditaryHom`, for `K = Spec (A ⧸ I)`. -/
def IsGAscendingHereditary (I : Ideal A) [I.IsHopfIdeal k] : Prop :=
  IsGAscendingHereditaryHom k (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- Ideal form of `IsGDescendingHereditaryHom`, for `K = Spec (A ⧸ I)`. -/
def IsGDescendingHereditary (I : Ideal A) [I.IsHopfIdeal k] : Prop :=
  IsGDescendingHereditaryHom k (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- **`G`-hereditary closed subgroups**: the closed subgroup `K = Spec (A ⧸ I)` of
`G = Spec A` is reductive and a closed connected subgroup of `K` is `K`-completely reducible iff
it is `G`-completely reducible. -/
def IsGHereditary (I : Ideal A) [I.IsHopfIdeal k] : Prop :=
  IsGHereditaryHom k (Bialgebra.Quotient.mkBialgHom (R := k) I)

omit [IsAlgClosed k] in
lemma isGHereditary_iff (I : Ideal A) [I.IsHopfIdeal k] :
    IsGHereditary k I ↔ IsReductive k (Spec[k] (A ⧸ I)) ∧
      ∀ X : Subgroup (WithConv ((A ⧸ I) →ₐ[k] k)), IsConnectedClosedPoints X →
        (IsGCompletelyReducible k (A ⧸ I)
            (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A
            ((X.map (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I))).map
              (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :=
  ⟨fun h => h.2, fun h => ⟨Ideal.Quotient.mk_surjective, h⟩⟩

omit [IsAlgClosed k] in
lemma isGHereditary_iff_ascending_and_descending (I : Ideal A) [I.IsHopfIdeal k] :
    IsGHereditary k I ↔ IsGAscendingHereditary k I ∧ IsGDescendingHereditary k I :=
  isGHereditaryHom_iff_ascending_and_descending k _

end Def

section Derived

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (I_H : Ideal A) [I_H.IsHopfIdeal k]

/-- The derived subgroup `[H, H] = Spec ((A ⧸ I_H) ⧸ derivedIdeal)` of `H = Spec (A ⧸ I_H)`, as a
closed subgroup of `G = Spec A`: the composite of the two quotient maps. -/
noncomputable abbrev derivedOfQuotientHom :
    A →ₐc[k] (A ⧸ I_H) ⧸ derivedIdeal k (A ⧸ I_H) :=
  (Bialgebra.Quotient.mkBialgHom (R := k) (derivedIdeal k (A ⧸ I_H))).comp
    (Bialgebra.Quotient.mkBialgHom (R := k) I_H)

end Derived

end GroupScheme
end AlgebraicGeometry
