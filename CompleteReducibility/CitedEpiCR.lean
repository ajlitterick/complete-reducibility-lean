/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.GCR
import AlgGroups.Structure.FixedPoints.CentraliserE

/-!
# `G`-complete reducibility under an isogeny

* `GCRUnderNonDegenerateEpi k`: for an isogeny `π : G₁ → G₂` of connected reductive groups (a
  surjective homomorphism with finite kernel), a closed subgroup `H₁ ≤ G₁` is `G₁`-completely
  reducible iff `π(H₁)` is `G₂`-completely reducible, and a closed subgroup `H₂ ≤ G₂` is
  `G₂`-completely reducible iff `π⁻¹(H₂)` is `G₁`-completely reducible (Bate–Martin–Röhrle 2008,
  Lemma 2.7(ii)(b), which is stated for all non-degenerate epimorphisms).

Unlike `GCRUnderCentralIsogeny` (`CompleteReducibility.CitedIsogenyCR`), the source is not assumed
simply connected, so that the statement also applies to the restriction of a covering map
`G̃ → G` to a connected reductive subgroup of `G̃`.

Stated as a named proposition. It is proved, as `gcrUnderNonDegenerateEpi`, in `CompleteReducibility.EpimorphismCR`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

/-- **Complete reducibility under a non-degenerate epimorphism, isogeny case.** Let
`π : G₁ = Spec A₁ → G₂ = Spec A₂` be a homomorphism of connected reductive groups over `k = k̄` with
comorphism `f : A₂ →ₐc[k] A₁` injective (`π` is dominant, hence surjective) and with finitely many
`k`-points in its kernel. Write `π = kPointsPullHom f : G₁(k) → G₂(k)` on `k`-points. Then
1. a closed subgroup `H₁ = killSubgroup J₁` of `G₁` is `G₁`-completely reducible iff `π(H₁)` is
   `G₂`-completely reducible;
2. a closed subgroup `H₂ = killSubgroup J₂` of `G₂` is `G₂`-completely reducible iff `π⁻¹(H₂)` is
   `G₁`-completely reducible.
No restriction on the characteristic; `π` may be inseparable.

Source: M. Bate, B. Martin, G. Röhrle, *Complete reducibility and commuting subgroups*, J. reine
angew. Math. 621 (2008), 213–235, Lemma 2.7(ii)(b), pp. 217–218: "Let `G₁` and `G₂` be reductive
groups. (ii) Let `f : G₁ → G₂` be an epimorphism. Let `H₁` (resp. `H₂`) be a subgroup of `G₁`
(resp. `G₂`). (b) If `f` is non-degenerate, then `H₁` is `G₁`-completely reducible if and only if
`f(H₁)` is `G₂`-completely reducible, and `H₂` is `G₂`-completely reducible if and only if
`f⁻¹(H₂)` is `G₁`-completely reducible." There (§2.1, pp. 214–215) "subgroup" means closed
subgroup, `k` is algebraically closed, and `f` is non-degenerate if `(ker f)°` is a torus; "in
particular, an isogeny (an epimorphism with finite kernel) is non-degenerate".

Only the case of a finite kernel (and connected `G₁`, `G₂`) is encoded. The kernel is that of the
map on `k`-points, as the source works with varieties. The kernel hypothesis cannot be dropped: for
the projection `SL₂ × SL₂ → SL₂` and a non-completely reducible subgroup `H₁` of the kernel, `π(H₁)`
is trivial, hence completely reducible.

Proved: `gcrUnderNonDegenerateEpi` in `CompleteReducibility.EpimorphismCR`. -/
def GCRUnderNonDegenerateEpi (k : Type u) [Field k] [IsAlgClosed k] : Prop :=
  ∀ (A₂ : Type u) [CommRing A₂] [HopfAlgebra k A₂] [Algebra.FiniteType k A₂] [IsDomain A₂]
    (A₁ : Type u) [CommRing A₁] [HopfAlgebra k A₁] [Algebra.FiniteType k A₁] [IsDomain A₁],
    IsReductive k (Spec[k] A₂) →
    IsReductive k (Spec[k] A₁) →
    ∀ f : A₂ →ₐc[k] A₁, Function.Injective f →
    ((kPointsPullHom (k := k) f).ker : Set (WithConv (A₁ →ₐ[k] k))).Finite →
      (∀ (J₁ : Ideal A₁) [J₁.IsHopfIdeal k],
        IsGCompletelyReducible k A₁
            ((killSubgroup (k := k) J₁).map
              (Spec.mapMulEquiv (R := k) (S := A₁) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A₂
            (((killSubgroup (k := k) J₁).map (kPointsPullHom (k := k) f)).map
              (Spec.mapMulEquiv (R := k) (S := A₂) (T := k)).toMonoidHom)) ∧
      (∀ (J₂ : Ideal A₂) [J₂.IsHopfIdeal k],
        IsGCompletelyReducible k A₂
            ((killSubgroup (k := k) J₂).map
              (Spec.mapMulEquiv (R := k) (S := A₂) (T := k)).toMonoidHom) ↔
          IsGCompletelyReducible k A₁
            (((killSubgroup (k := k) J₂).comap (kPointsPullHom (k := k) f)).map
              (Spec.mapMulEquiv (R := k) (S := A₁) (T := k)).toMonoidHom))

end GroupScheme
end AlgebraicGeometry
