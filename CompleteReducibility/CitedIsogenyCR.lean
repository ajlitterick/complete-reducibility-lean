/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.GCR
import AlgGroups.Structure.Cited.CitedIsogeny

/-!
# `G`-complete reducibility under a central isogeny

* `GCRUnderCentralIsogeny k`: for a central isogeny `π : G̃ → G` (`IsCentralIsogenyData`), a closed
  subgroup `X̃ ≤ G̃` is `G̃`-completely reducible iff `π(X̃)` is `G`-completely reducible, and a closed
  subgroup `X ≤ G` is `G`-completely reducible iff `π⁻¹(X)` is `G̃`-completely reducible
  (Bate–Martin–Röhrle 2008, Lemma 2.7(ii)(b), for the special case of an isogeny).

Stated as a named proposition. It is proved, as `gcrUnderCentralIsogeny`, in `CompleteReducibility.EpimorphismCR`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable (k : Type u) [Field k] [IsAlgClosed k]

/-- **Complete reducibility under a central isogeny.** Let `π : G̃ = Spec A' → G = Spec A`
be a central isogeny of connected reductive groups over `k = k̄` from a simply connected group, with
comorphism `f : A →ₐc[k] A'` (the data `IsCentralIsogenyData f I I' hred hred' hT hT' hle`). Write
`π = kPointsPullHom f : G̃(k) → G(k)` on `k`-points. Then
1. for a closed subgroup `X̃ = killSubgroup K'` of `G̃`, `X̃` is `G̃`-completely reducible iff
   `π(X̃)` is `G`-completely reducible;
2. for a closed subgroup `X = killSubgroup K` of `G`, `X` is `G`-completely reducible iff
   `π⁻¹(X)` is `G̃`-completely reducible.
No restriction on the characteristic.

Subgroups are taken on `k`-points: `π(X̃)` is the image of `X̃(k)` (the `k`-points of the closed
subgroup `π(X̃)`, as `k = k̄`), and `π⁻¹(X)` is the preimage of `X(k)`, i.e. the `k`-points of the
reduced preimage `(π⁻¹X)_red`; this matches the source, where subgroups are closed subgroups of
varieties (no non-reduced subgroup schemes occur).

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Lemma 2.7(ii)(b), pp. 217–218: "Let `G₁` and `G₂` be reductive
groups. (ii) Let `f : G₁ → G₂` be an epimorphism. Let `H₁` (resp. `H₂`) be a subgroup of `G₁`
(resp. `G₂`). (b) If `f` is non-degenerate, then `H₁` is `G₁`-completely reducible if and only if
`f(H₁)` is `G₂`-completely reducible, and `H₂` is `G₂`-completely reducible if and only if
`f⁻¹(H₂)` is `G₁`-completely reducible." There (§2.1, p. 214) "subgroup" means closed subgroup,
`k` is algebraically closed, and `f` is non-degenerate if `(ker f)°` is a torus; "in particular, an
isogeny (an epimorphism with finite kernel) is non-degenerate". The source also refers to
BMR 2005 (Invent. Math. 161), Lemma 2.12 and §6.2.

This is the special case `G₁ = G̃`, `G₂ = G`, `f = π`: the data `IsCentralIsogenyData` make `π`
dominant (`f` injective), hence surjective (the image of a homomorphism is closed), and an isogeny
(`G̃` is semisimple and `π(T̃) = T` with the roots matched bijectively, so
`dim G̃ = dim G`), hence non-degenerate. Centrality is not needed by the source.

Proved: `gcrUnderCentralIsogeny` in `CompleteReducibility.EpimorphismCR`. -/
def GCRUnderCentralIsogeny : Prop :=
  ∀ (A : Type u) [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
    (A' : Type u) [CommRing A'] [HopfAlgebra k A'] [Algebra.FiniteType k A'] [IsDomain A']
    (hred : IsReductive k (Spec[k] A))
    (hred' : IsReductive k (Spec[k] A'))
    (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
    (I' : Ideal A') [I'.IsHopfIdeal k] [IsDomain (A' ⧸ I')]
    (hT : IsMaxTorusIdeal k A I) (hT' : IsMaxTorusIdeal k A' I')
    (f : A →ₐc[k] A') (hle : I ≤ I'.comap f),
    IsCentralIsogenyData f I I' hred hred' hT hT' hle →
      (∀ (K' : Ideal A') [K'.IsHopfIdeal k],
        IsGCompletelyReducible k A'
            ((killSubgroup (k := k) K').map
              (Spec.mapMulEquiv (R := k) (S := A') (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A
            (((killSubgroup (k := k) K').map (kPointsPullHom (k := k) f)).map
              (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) ∧
      (∀ (K : Ideal A) [K.IsHopfIdeal k],
        IsGCompletelyReducible k A
            ((killSubgroup (k := k) K).map
              (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A'
            (((killSubgroup (k := k) K).comap (kPointsPullHom (k := k) f)).map
              (Spec.mapMulEquiv (R := k) (S := A') (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
