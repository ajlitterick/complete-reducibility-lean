/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedResults

/-!
# `G`-complete reducibility and irreducibility in `C_G(S)`

* `IrreducibleInCentraliserOfMaxTorus k A`: for a closed subgroup `J` of a connected reductive group
  `G` and a maximal torus `S` of `C_G(J)°`, `J` is `G`-completely reducible if and only if `J` is
  `C_G(S)`-irreducible (Bate–Martin–Röhrle 2005, Corollary 3.5, (ii) ⇔ (iii)).

Stated as a named proposition. It is proved, as `irreducibleInCentraliserOfMaxTorus`, in `CompleteReducibility.IrreducibleCentraliser`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

/-- **`G`-cr subgroups are irreducible in the centraliser of a maximal torus of their centraliser
.** Let `G = Spec A` be a connected reductive group over `k = k̄` and let
`J = killSubgroup K` be a closed subgroup of `G`. Let `S = Spec (A ⧸ I_S)` be a maximal torus of
`C_G(J)°` (given by a maximal torus ideal `I` of
`A ⧸ centraliserIdentityIdeal J` with `I_S = I.comap mk`), and let
`C_G(S) = Spec (A ⧸ centraliserIdeal I_S)`. Then `J` is `G`-completely reducible if and only if
`J` (which lies in `C_G(S)(k)`, as `S` centralises `J`; it is regarded as a subgroup of
`C_G(S)(k)` by pulling back along the inclusion) is `C_G(S)`-irreducible. No restriction on the
characteristic.

Source: M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*,
Invent. Math. 161 (2005), no. 1, 177–218, Corollary 3.5, (ii) ⇔ (iii), p. 189 (statement on
pp. 189–190; `G` connected reductive, `k` algebraically closed, `H` a closed subgroup of `G`;
(iii) reads "`H` is `C_G(S)`-irreducible, where `S` is a maximal torus of `C_G(H)`"). The maximal
tori of `C_G(H)` are those of `C_G(H)°`, so taking `S` maximal in `C_G(J)°` is the same condition.
Both directions are stated, as in the source. A central torus `Z°` of `G` causes no trouble:
`Z° ≤ S`, and a cocharacter of `Z°` gives the improper R-parabolic `C_G(S)`, so it never witnesses
reducibility.

Proved: `irreducibleInCentraliserOfMaxTorus` in `CompleteReducibility.IrreducibleCentraliser`. -/
def IrreducibleInCentraliserOfMaxTorus [IsDomain A] : Prop :=
  IsReductive k (Spec[k] A) →
    ∀ (K : Ideal A) [K.IsHopfIdeal k]
      (I : Ideal (A ⧸ centraliserIdentityIdeal k A
        (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))),
      IsMaxTorusIdeal k (A ⧸ centraliserIdentityIdeal k A
        (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k)))) I →
      ∀ (I_S : Ideal A) [I_S.IsHopfIdeal k], I.comap (Ideal.Quotient.mk _) = I_S →
        (IsGCompletelyReducible k A
            ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
          IsGIrreducible k (A ⧸ centraliserIdeal k A I_S)
            (((killSubgroup (k := k) K).comap
              (kPointsPullHom (k := k)
                (Bialgebra.Quotient.mkBialgHom (R := k) (centraliserIdeal k A I_S)))).map
              (Spec.mapMulEquiv (R := k) (S := A ⧸ centraliserIdeal k A I_S) (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
