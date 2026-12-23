/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedResults
import AlgGroups.Structure.SimpleFactors.Projection

/-!
# Complete reducibility and the simple factors (cited)

`ProductCRViaIsogeny k A`: the second assertion of Bate–Martin–Röhrle 2008, Lemma 4.2, stated as a proposition about a fixed connected reductive group `G = Spec A`
over `k = k̄`. It is not proved in this library; theorems that use it take it as a hypothesis.

Notation (`AlgGroups.Structure.SimpleFactors`). Fix a maximal torus `T = Spec (A ⧸ I)`. The simple
factors of `G` are the closed subgroups `H_C = Spec (A ⧸ simpleFactorIdeal I hred hT C)` generated
by the root subgroups `U_α` with `α` in a component `C` of `Φ(G, T)`; they are exactly the minimal
nontrivial connected closed normal subgroups of `[G, G]` (`isSimpleFactor_iff`) and do not depend
on `T` (`exists_simpleFactorIdeal_eq_of_isMaxTorusIdeal`). `φ : G~ = Z(G)° × ∏_C H_C → G` is the
multiplication isogeny (`centralProductMul`), and `p_C : G~ → H_C` the projection. For a subgroup
`X ≤ G(k)`, `connectedProjection I hred hT C X` is the identity component of the Zariski closure
of `p_C(φ⁻¹(X)(k))`; for closed `X` the image is already closed
(`isZariskiClosedPoints_projectionImage`), so this is BMR's `X_i°` (the identity component of
`X_i = π_i(φ⁻¹(X))`). Equivalently `π_C(X) = (H_C ∩ X M_C)°` with `M_C` the product of `Z(G)°` and
the other factors (`connectedProjection_eq`). `connectedProjectionInFactor` is the same group as a
subgroup of `H_C(k)`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable (k : Type u) [Field k] [IsAlgClosed k] (A : Type u) [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- **Complete reducibility via the simple factors (cited).** Let `G = Spec A` be a connected
reductive group over `k = k̄`, with maximal torus `T = Spec (A ⧸ I)`, simple factors
`H_C = Spec (A ⧸ simpleFactorIdeal I hred hT C)` (`C` running over the components of the root
system `Φ(G, T)`), and let `X = Spec (A ⧸ K)` be a connected (`A ⧸ K` a domain) reductive closed
subgroup of `G`. Then `X` is `G`-completely reducible if and only if, for every `C`, the connected
projection `π_C(X)` (`connectedProjectionInFactor`) is `H_C`-completely reducible.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Definition 4.1 and Lemma 4.2 (second assertion), p. 224: "Suppose
`G` is connected. Write `G = G_1 ⋯ G_r Z`, where the subgroups `G_i` are the simple factors of `G`,
and `Z` is a central torus. Let `G~ = G_1 × ⋯ × G_r × Z`, let `φ` be the isogeny from `G~` onto `G`
induced by multiplication, and let `π_i` denote the projection of `G~` onto `G_i` for each `i`. If
`X` is a connected reductive subgroup of `G`, we call the subgroup `π_i(φ⁻¹(X))` of `G_i` the
projection of `X` to the simple factor `G_i`, and we denote it by `X_i`." "If `X` is connected, then
`X` is `G`-completely reducible if and only if `X_i°` is `G_i`-completely reducible for every `i`."
No restriction on the characteristic; `k` algebraically closed; subgroups closed.

Encoding: BMR's `Z` is `Z(G)°` (the radical, `radicalPoints`), its `G_i` are our `H_C`, its `φ` is
`centralProductMul` and its `π_i` is `centralProductProjFactor`. BMR's `X_i°` is
`connectedProjection I hred hT C (killSubgroup K)`: the identity component of the (closed,
`isZariskiClosedPoints_projectionImage`) image `p_C(φ⁻¹(X))` of the reduced preimage; the bridge
`connectedProjection_eq` identifies it with `(H_C ∩ X M_C)°`. The statement quantifies over the
maximal torus `T`, on which the family of simple factors does not depend
(`exists_simpleFactorIdeal_eq_of_isMaxTorusIdeal`). -/
def ProductCRViaIsogeny : Prop :=
  ∀ (hred : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (hT : IsMaxTorusIdeal k A I) (K : Ideal A) [K.IsHopfIdeal k]
    [IsDomain (A ⧸ K)], IsReductive k (Spec[k] (A ⧸ K)) →
      (IsGCompletelyReducible k A
          ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
        ∀ C : GroupRootComponent I hred hT,
          IsGCompletelyReducible k (A ⧸ simpleFactorIdeal I hred hT C)
            ((connectedProjectionInFactor I hred hT C (killSubgroup (k := k) K)).map
              (Spec.mapMulEquiv (R := k) (S := A ⧸ simpleFactorIdeal I hred hT C)
                (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
