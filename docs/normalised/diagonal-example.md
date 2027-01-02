# Example 3.10 of Relative complete reducibility and normalized subgroups

Gruchot, Litterick and Röhrle, [*Forum of Mathematics, Sigma* **8** (2020), e30](https://doi.org/10.1017/fms.2020.25), pp. 11–12.

The example's statements live in
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal`.
The reusable linear algebra and representation theory live in
`AlgebraicGeometry.GroupScheme.ClassicalGroups`. The example opens this
namespace for forms, invariant subspaces, coordinates, opposite pairs
and block embeddings.

The field is algebraically closed. The characteristic cases use `(2 : k) = 0`
and `(2 : k) ≠ 0`. The declarations below use the paper's reduced
algebraic subgroups on geometric points.

## Classical groups and the embeddings

[`ClassicalGroups.orthSum`](../../AlgGroups/LinearAlgebra/Classical/OrthogonalSum.lean#L55) builds the ambient form. The
[invariant-subspace test](../../AlgGroups/LinearAlgebra/Classical/LinearActions.lean) is independent of the
chosen coordinates by [`nullTest_transport`](../../AlgGroups/LinearAlgebra/Classical/Transport.lean#L108).
For a sum of two simple representations,
[`ClassicalGroups.vertical_or_graph`](../../ReductiveReps/InvariantGraphs.lean#L35)
identifies each proper nonzero invariant subspace with the second
summand or the graph of an intertwining map.
The [linear coordinate model](../../AlgGroups/Structure/MatrixGroup/LinearPoints.lean) describes the
identity component of the closure of a linear subgroup.
[`rational_le_component`](../../ReductiveReps/Weights/LinearCoordinates.lean#L76) places a rational
image of a connected group in that component.

For a classical form D and coordinates b, [`ClassicalGroups.classical D b`](../../AlgGroups/Structure/Classical/Isometries.lean)
is the identity component of the isometry group. It is computed from the
vanishing ideal in GL and the identity component of that closed subgroup.
[`classicalRing`, `inside` and `natural`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Absolute.lean) give the
coordinate ring, the passage to intrinsic points and the natural representation.
`ClassicalCR` and [`Relative`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Relative.lean#L44) use the absolute and
relative group predicates of the library in this ambient group.

[`SimpleAction`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean#L34) records the simple, nontrivial
rational action on a nondegenerate classical space. It is proved for the
natural representation by [`symplectic_action`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Sp.lean#L85) and
[`orthogonal_action`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/SO.lean#L110). Take W nonzero in the symplectic
case and of dimension at least three in the orthogonal case, always with
nondegenerate bilinear form. In the orthogonal case the bilinear form is the
polar form of the quadratic form. For a second summand we use compatible
forms, both alternating or both quadratic. The simplicity requirement on
the second summand is explained below.

[`blocks_le`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Embeddings.lean#L60) embeds the two classical factors
by their action on the orthogonal summands. [`repeatMap`, `repeat_injective`
and `repeat_range`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Factor.lean) implement the diagonal inclusion.
[`repeat_embedding`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/WZero.lean#L29) with
[`ClassicalGroups.BlockEmbedding.closed_embedding`](../../ReductiveReps/Weights/BlockEmbedding.lean#L130) gives the
closed immersion on the corresponding general linear groups.
[`sum_reductive`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reductive.lean#L69) and
[`reductive_natural`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Absolute.lean#L113) supply the reductivity proofs.

## Proof index

| Journal assertion | Lean declarations |
| --- | --- |
| (1) The invariant complementary totally isotropic graphs | [`opposite_slopes`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Cases.lean#L21), [`oddFrame`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Odd.lean#L28), [`OddFrame.action_e`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Odd.lean#L86) |
| (1) Complete reducibility and the Levi | [`SimpleAction.odd_cr`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean#L70), [`SimpleAction.odd_levi`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/LeviCases.lean#L36) |
| (1) Connected centraliser | [`odd_centraliser`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Components.lean#L40), [`torus_embedding`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Parametric.lean#L33), [`OddFrame.torus_left` and `torus_right`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Odd.lean) |
| (2) Unique nonzero invariant null subspace, unique proper parabolic, no proper Levi and failure of complete reducibility | [`SimpleAction.even_unique`, `even_parabolic`, `even_levi`, `even_not_cr`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean) |
| (2) Centraliser and its action in the splitting by W₀ and W₁ | [`even_centraliser`, `even_identity`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Components.lean), [`shear_embedding`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Parametric.lean#L62), [`shear_split`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Shear.lean#L35) |
| (2) Projection onto the Levi and complete reducibility of the image | [`exists_frame`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Frame.lean#L79), [`SimpleAction.even_projection`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/LeviCases.lean#L55), [`Frame.diagonal_blocks`, `projected_action`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Projection.lean), [`SimpleAction.projected_cr`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean#L109) |
| (2) Centraliser of the image and the tensor product action | [`projected_centraliser`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Components.lean#L76), [`Frame.sl_embedding`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/SLImage.lean#L63), [`Frame.tensor_action`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/SL.lean#L92) |
| (3) Nonisomorphic simple summands | [`SimpleAction.distinct`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean#L58), [`distinct_centraliser`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Components.lean#L83) |
| The nontrivial unipotent subgroup is relatively completely reducible | [`SimpleAction.unipotent_relative`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/WZero.lean#L57) |
| The normaliser in (2), its failure of complete reducibility and preservation of W₀ | [`SimpleAction.product`, `normaliser_not_cr`, `normaliser_parabolic`, `restriction_kernel`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Normaliser.lean), [`SimpleAction.full_normaliser`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Full.lean#L82) |
| Quotient test and its natural-module description | [`Actor.comparison`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Quotient.lean#L73), [`Actor.image_actor`, `inner_comparison`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Inner.lean), [`Summand.relative_iff_onBlock`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Axes.lean#L115), [`relative_iff_diagonal`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/WZero.lean#L87) |

The type labels in the example are realised by the actual classical
groups. [`ClassicalGroups.SplitPair`](../../AlgGroups/LinearAlgebra/Classical/OppositeScaling.lean#L37) records complementary
totally isotropic summands. The [perfect pairing](../../AlgGroups/LinearAlgebra/Classical/OppositePairing.lean)
between them identifies the second summand with the dual of the first.
The Levi acts as GL(W) on one null summand and contragrediently on
the other, by [`ClassicalGroups.SplitPair.generalLinear`](../../AlgGroups/LinearAlgebra/Classical/OppositeActions.lean#L43).
The paper's [`Diagonal.SplitPair.embedding`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Levi.lean#L55) and
[`Diagonal.SplitPair.generalLinear_levi`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Levi.lean#L96)
identify its image as a closed copy of GL(W), of type Aₙ₋₁ with n = dim W.
In characteristic two, W₁ is a useful module complement to W₀ for
describing the shear. The null complement used for projection is chosen
separately. [`SimpleAction.projection_image`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/ProjectionImage.lean#L94)
computes the group image under the library's cocharacter limit map.
In (1) the identity component of the centraliser is a copy of Gₘ.
In (2) the full centraliser is a copy of Gₐ before projection and a
copy of SL₂ afterwards. All three parametrisations induce surjections
on coordinate rings. The group of type A₁ acts on the two-dimensional
tensor factor.

Theorem 1 applies to the three actors using
[`SimpleAction.diagonal_actor`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Instance.lean#L70),
[`paired_actor`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Instance.lean#L62) and
[`Summand.actor`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Instance.lean#L84). For (3) use the
source K with its natural first module and the given second representation.
[`SimpleAction.natural_simple`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Instance.lean#L44) passes simplicity on the second summand to
its full connected classical group. [`Summand.left` and `right`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Axes.lean)
choose either summand. [`Actor.matrix_range`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/ActorPoints.lean#L85)
identifies the normaliser on the given space.
[`Actor.exists_projection`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Quotient.lean#L55) supplies the quotient
map with the prescribed centraliser kernel. The module tests apply to every
normalising H. For each stable totally isotropic subspace U they require
a stable totally isotropic Z complementary to U⊥ such that U is complementary
to Z⊥. This uses the quadratic form as well as its polar form in characteristic
two. The tests apply to the action on Wᵢ for i = 1 or 2 and on W₀ in case (2).

## Discrepancies and interpretations

The Lean statements above include the indicated hypotheses on the forms
and summands. The [counterexamples and boundary cases](diagonal-boundary.md)
explain items 1, 2 and 5. The Dickson invariant and the odd-characteristic
reflection argument in items 6 and 7 are mathematical notes.

1. **Small orthogonal dimensions.** SO₂ is a torus on a hyperbolic
   plane with two invariant isotropic lines. Its double in SO₄ stabilises
   [two distinct null planes](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Hyperbolic.lean) in
   characteristic two and is
   [completely reducible](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Orthogonal.lean). Both
   conclusions contradict (2). In every characteristic
   [independent scalings of the two planes](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/BlockTori.lean)
   lie in the connected centraliser. This rules out a one-dimensional
   torus in (1) and a unipotent centraliser in (2). SO₁ has
   [trivial action](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Odd.lean).
2. **Odd orthogonal dimension in characteristic two.** Even when the
   quadratic form on W is regular, an odd-dimensional W has a nonzero
   polar radical vector r. The vector (r,r) is in the polar radical of
   the doubled form and is singular.
   [`Boundary.odd_double_singular`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Odd.lean#L44) rules out
   a regular even-dimensional orthogonal space with this doubled form.
3. **Scalar torus in (1).** A scalar on either nonzero nondegenerate
   summand preserves the form only when its square is one. The two
   weights t and t⁻¹ refer to the totally isotropic graphs of slopes i
   and −i for i² = −1. The original W₁ and W₂ are the orthogonal summands.
4. **Levis in (2).** The exclusion concerns *proper* Levis. The trivial
   cocharacter always has Levi G.
5. **Second module in (3).** Being nontrivial and nonisomorphic to W₁
   alone does not suffice. For example W₂ = W₁ ⊥ W₁ meets those two
   conditions. [`Boundary.repeated_second`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Repeated.lean#L83)
   takes the natural Sp₂-module as W₁ in characteristic different from
   two. A [centralising torus](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Torus.lean) on W₂ gives
   a proper parabolic in Sp₆ containing K₀ and a nontrivial connected
   centraliser. We use simple, nonisomorphic summands with nondegenerate
   forms as above.
6. **Normaliser in (2).** For Sp the printed product K₀U₁ holds. For
   SO in characteristic two, the correct full product uses the diagonal
   O(W) and the same U₁. [`Symmetry.doubled_symmetry`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Symmetry.lean#L66)
   proves that the printed product misses an element for SO₄ diagonally
   embedded in SO₈. The split four-space has nondegenerate polar form
   and simple natural module. The symmetry exchanges the basis vectors
   of one hyperbolic pair. Its Dickson invariant is one. The
   [Lean proof](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/SymmetryPlane.lean) detects the component
   directly using two minors of a null plane. Their product vanishes
   on O₄, so the minor nonzero at the symmetry vanishes on the identity
   component because the other is one at the identity. The double lies
   in the connected ambient group by [`repeat_mem`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Full.lean#L51).
   Restriction to W₀ detects the missing coset since U₁ fixes W₀ pointwise.
7. **Quotient in the closing paragraph.** The full target is N/C.
   Its identity component is the image of Kᵢ. Intersecting the
   centraliser kernel of the quotient map with Kᵢ gives Z(Kᵢ).
   A normaliser acting by inner automorphisms therefore permits the
   printed test in Kᵢ/Z(Kᵢ). For i = 0 the last assertion of
   [`Symmetry.doubled_symmetry`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Symmetry.lean#L66) places the
   doubled symmetry outside K₀C, where C is the whole centraliser in
   SO₈. Thus its class in N/C lies outside the image of K₀ and it
   induces an outer automorphism. In odd characteristic an orthogonal
   reflection on each of the two even-dimensional summands gives the
   analogous example, since both scalar isometries have determinant
   one. The natural-module tests retain this outer action.
