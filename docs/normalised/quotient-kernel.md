# The quotient used in §6

In Gruchot, Litterick and Röhrle, [*Relative complete reducibility and
normalized subgroups*](https://doi.org/10.1017/fms.2020.25), the map
π from N to N/C is used both on points and on Lie algebras. For the
differential, it matters that the scheme kernel is the reduced C.
Equality of the kernels on geometric points alone would not establish
that claim in positive characteristic.

## Lean entry points

The three quotient constructions are in `AlgGroups`, under
`AlgebraicGeometry.GroupScheme`. The numbered applications use
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups`.

* [SmoothQuotient.exists_quotient](../../AlgGroups/Structure/Morphisms/Quotient/Existence.lean#L18) constructs a
  surjection on geometric points of reduced affine groups of finite type
  over an algebraically closed field for any closed normal subgroup H.
  Its point kernel is H and its kernel ideal is the vanishing ideal of H.
* [smooth_normaliser_quotient](../../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean#L20) takes H to be
  the centraliser of a connected closed subgroup, inside its reduced
  normaliser.
* [exists_lie_quotient](../../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean#L50) applies this to K°.
  It gives exactly the three inputs used in [Theorem 6.2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/NormaliserQuotient.lean),
  [Theorem 6.5 and Corollary 6.6](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/ClosedOrbits.lean) and
  [the descended Lie action](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieActionQuotient.lean). The common
  application has the following form. Here `Nₐ` is the coordinate ring of the reduced
  normaliser. The comparison works for all `Z` with the same quotient.

```lean
import AlgGroups.Structure.Morphisms.Quotient.NormaliserQuotient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.LieAlgebras.NormaliserQuotient

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

universe u
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] (K : Ideal A) [K.IsHopfIdeal k]

local notation "I₀" =>
  Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ

example (hG : IsReductive k (Spec[k] A)) (hK : IsReductive k (Spec[k] (A ⧸ K))) :
    ∃ (B : Type u) (_ : CommRing B) (_ : HopfAlgebra k B) (_ : Algebra.FiniteType k B)
      (_ : _root_.IsReduced B) (π : B →ₐc[k] Nₐ), ∀ Z : LieSubalgebra k (PointDerivation k Nₐ),
      LieCR (killSubgroup (k := k) K)
        (Z.map (PointDerivation.mapLieHom (Bialgebra.Quotient.mkBialgHom (R := k) Rₙ)) :
          Set (PointDerivation k A)) ↔
        LieCR ⊤ (Z.map (PointDerivation.mapLieHom π) : Set (PointDerivation k B)) := by
  obtain ⟨B, _, _, _, _, π, hs, hk, hr⟩ := exists_lie_quotient K hK
  exact ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, π,
    NormalisedSubgroups.theorem_6_2 hG K hK π hs hk hr⟩
```

## Scheme kernel calculation

Apply `chevalley_semi_invariant` to the vanishing ideal J of H. It gives
a vector v whose line stabiliser is cut out by J on points over every
commutative k-algebra. In the [span W of the translates of v](../../AlgGroups/Structure/Morphisms/Quotient/CyclicModule.lean)
all those translates are simultaneous eigenvectors for H, by normality.
Choose a basis of translates containing v and take the [coordinate
projection e onto kv](../../AlgGroups/Structure/Morphisms/Quotient/EquivariantProjection.lean). This projection
commutes with H. Its translates under conjugation span a rational module
on which H acts trivially.

Take the [reduced closed image](../../AlgGroups/Structure/Morphisms/Quotient/RepresentationImage.lean) of this last
representation, with quotient map π. In a basis, each matrix entry
comes from a coordinate function on the image. Expanding an arbitrary
vector and its translates in that basis gives the same conclusion for
all matrix coefficients. For every linear functional ℓ on
W vanishing on v, the identity (g·e)(g·v) = g·v gives

$$
ℓ(g·v) = \sum_j b_j^*(g·v)\,ℓ((g·e)b_j)
$$

in any basis b with dual basis b*. The second factors come from the
image and vanish at its identity. Hence the [entire coefficient](../../AlgGroups/Structure/Morphisms/Quotient/SchemeKernel.lean)
belongs to the ideal of the scheme kernel. The calculation on geometric
points proves equality of functions because the source is reduced.

[Restrict to W](../../AlgGroups/Structure/Morphisms/Quotient/LineStabiliser.lean) and apply this calculation to each
off-line coordinate in Chevalley’s representation. Evaluating at the
quotient map from A to A / kerIdeal π proves J ≤ kerIdeal π without
assuming this quotient ring reduced. The reverse inclusion follows from
triviality of the action of H and the definition of J. This supplies
the reduced kernel required by the differential arguments.
