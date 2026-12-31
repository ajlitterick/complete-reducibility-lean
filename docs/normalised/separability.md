# Relative complete reducibility and normalized subgroups, separability

Gruchot, Litterick and Röhrle, [*Forum of Mathematics, Sigma* **8** (2020), e30](https://doi.org/10.1017/fms.2020.25), pp. 3–4, 14–15 and 19–22.
The paper statements use `AlgebraicGeometry.GroupScheme.NormalisedSubgroups`.
Shared results, including Lemma 5.6, use `AlgebraicGeometry.GroupScheme`.

## Statements

| Journal | Lean declaration | Content |
| --- | --- | --- |
| Definition 2, Definition 3 | [IsSeparableFor, IsReductivePairFor](../../AlgGroups/Structure/Lie/Separability/Basic.lean) | Lie algebra of the reduced relative centraliser and a stable complement to Lie K inside Lie G. |
| Theorem 5.1 | [theorem_5_1](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/RelativeCriterion.lean#L92) | Separability and semisimplicity on Lie K imply relative complete reducibility. |
| Remarks 5.2, 5.3 | [remark_5_2, remark_5_3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Examples/Statements.lean), [exists_remarks_5_2_5_3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Examples/Existence.lean#L12) | Both counterexamples exist over every algebraically closed field of characteristic two. |
| Theorem 5.4 | [theorem_5_4, theorem_5_4_component, theorem_5_4_normaliser](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Main.lean) | Each of the three image-index hypotheses gives separability. |
| Corollary 5.5, Theorem 4 | [corollary_5_5, theorem_4](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Consequences.lean) | Apply Theorem 5.1 using the index for H or the index for N. |
| Lemma 5.6 | [isSeparableFor_of_reductivePair](../../AlgGroups/Structure/Lie/Separability/ReductivePair.lean#L150) | Separability in G implies separability for K under the reductive pair hypothesis. |
| Theorem 5 | [theorem_5](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/GeneralLinear.lean#L16) | The general linear case, including [separability of arbitrary subgroups of GL](../../AlgGroups/Structure/Lie/Separability/GeneralLinear.lean). |
| Corollaries 5.7, 5.8, Theorem 6 | [corollary_5_7, corollary_5_8, theorem_6](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Consequences.lean) | The reductive pair criteria, including the connected case. |
| Remark 5.9 | [remark_5_9 and variants](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/OrdinaryIndices.lean), [remark_5_9_product](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/CommutingComplement.lean#L55) | All five index variants and the product example. |
| Corollary 4.6 | [corollary_4_6](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/TensorCriterion.lean#L27) | A nondegenerate quotient module whose tensor product with its dual is semisimple on the image of H. |

## Conventions

The field is algebraically closed and G and K are reductive, possibly
disconnected. A Hopf ideal in the coordinate ring of G presents K. H is
a subgroup of geometric points. Lie K is the subspace of point derivations
killing the Hopf ideal. The normaliser hypothesis ensures that Lie K is
stable under H. The predicate `IsSemisimpleAd` asks for a stable complement
inside Lie K to each stable subspace. The radical in `IsSeparableFor`
gives the reduced centraliser on the left of Definition 2.
[`Separability.IdentityComponent`](../../AlgGroups/Structure/Lie/Separability/IdentityComponent.lean) proves invariance under passage
from K to its identity component.

In [`Separability.ImageIndices`](../../AlgGroups/Structure/Lie/Separability/ImageIndices.lean), `imageIndex H U C` computes the index
in H of (H ∩ U)(H ∩ C) for the normal subgroups used here. The theorem
`imageIndex_eq` identifies it with the index of π(H ∩ U) in π(H) for any
map defined on H with kernel H ∩ C. This avoids extending π to all of G.
The same construction applies to ψ in Corollaries 5.7 and 5.8 with C
the centraliser of G°. [`separable_of_component`](../../AlgGroups/Structure/Lie/Separability/AmbientComponents.lean#L22)
uses this index to pass from separability in G° to separability in G.
The index before applying π is `U.relIndex H`.

For Corollary 4.6, the quotient is presented by a surjection on geometric
points with the stated kernel and connected target. H in Lean is a subgroup
of the normaliser viewed in its own coordinate ring. The conclusion maps
it into G. The torus condition concerns the identity component of the kernel
of the rational representation. The proof [identifies the tensor product
with the adjoint representation of GL](../../ReductiveReps/Weights/EndomorphismAction.lean), passes to the
[connected reductive image](../../AlgGroups/Structure/Radical/ConnectedImage.lean) and invokes Theorem 5
using a stable complement to the Lie algebra of the image.
[The intrinsic criterion](../../CompleteReducibility/Relative/IntrinsicCriterion.lean) then gives complete
reducibility in the image. The [reflection step](../../CompleteReducibility/ToralKernelCR.lean) uses
the fact that [the kernel meets every contracting subgroup
trivially](../../AlgGroups/Structure/Subgroups/ToralKernel.lean).

## Proofs

For Theorem 5.1, the [orbit argument](../../CompleteReducibility/Separability/StabiliserDimension.lean) makes the stabiliser
dimension strictly larger on the boundary. The [weight argument](../../AlgGroups/Structure/Lie/Separability/FixedDimensions.lean)
uses the semisimple module to compare the fixed dimensions before and after
taking the limit. Separability gives the contradiction. The proof of
Lemma 5.6 uses lifting across a square-zero ideal and the projection from
the reductive pair.

[`Separability.ConnectedCriterion`](../../CompleteReducibility/Separability/ConnectedCriterion.lean) proves the connected result cited as
[6, Theorem 1.2] in the journal. In positive characteristic, a nondegenerate
trace form gives a projection to the Lie algebra. One first constructs
the trace modules for simply connected simple groups, then passes through
the isogeny and combines the simple factors and the central torus.
The characteristic-zero proof uses convolution powers of point derivations.
[VeryGoodCharacteristic](../../AlgGroups/Structure/Lie/Separability/VeryGoodCriterion.lean#L18) tests the root datum of
the identity component.

## Discrepancies

### Introduction, comparison of Theorem 4 and Corollary 5.5

The sentence after Theorem 4 on p. 3 describes the hypothesis of
Corollary 5.5 as weaker. The example below has image index one for N
and two for H in characteristic two, which is very good for SL₃.
It meets the characteristic hypothesis of Theorem 4 and fails that
of Corollary 5.5. Both results hold, but this comparison of their
hypotheses fails.

### Proof of Theorem 5.4

The passage from the index of π(N°) in π(N)
to that of π(H ∩ N°) in π(H) can fail. For example, take K = SL₃ and
G = K × C₂ in characteristic two, with C₂ a constant group. Let H be
generated by a transvection paired with the nonidentity element of C₂.
Then N = G, the first index is one and the second is two. The later
replacement of H by HC ∩ M on p. 21 can also change π(H ∩ N°).
Taking M = K in this example changes that subgroup from the trivial
group to the group generated by the image of the transvection. The three
conclusions of Theorem 5.4 still follow. Put J = K° C, the subgroup
acting on K° by inner automorphisms. The index of H ∩ J in H divides
each of the three indices in the theorem. For H ∩ J, separability follows
from the connected result. One then takes fixed points under the finite
quotient H/(H ∩ J), whose order is invertible in the field.

### Remark 5.9

In the product example, the paper prints |S| > 0. The ordinary
quotient is isomorphic to S, so divisibility by p requires S to be a
nontrivial finite p-group. The image index is always one. The arithmetic
conclusion in [remark_5_9_product_dvd](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/CommutingComplement.lean#L68) has the
explicit nontriviality hypothesis. The formalisation
uses the internal product with K = G° and a commuting complement S.

## Small-dimensional restriction in Corollary 4.5

[`Semisimplicity.SmallDimension`](../../CompleteReducibility/Semisimplicity/SmallDimension.lean) proves the reduction of
[Bate–Herpel–Martin–Röhrle, Theorem 1.3](https://arxiv.org/pdf/1011.2012)
to [the forward implication of Serre's low-height theorem](../../CompleteReducibility/Semisimplicity/SerreForward.lean)
for connected reductive groups. The conclusion is the small-dimension
input of [`Semisimplicity.SmallDimension`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/SmallDimension.lean).

For simple modules one passes to a simply connected cover of the derived
subgroup. For a restricted highest weight, the simple-root strings give
the height bound in [`SmallDimension.RestrictedHeight`](../../ReductiveReps/SmallDimension/RestrictedHeight.lean).
The Steinberg decomposition reduces the general case to twisted factors.
The [tensor step](../../CompleteReducibility/Semisimplicity/Tensor.lean) uses the inclusion
V ⊗ W → Λ²(V ⊕ W). When both dimensions m and n exceed one and mn ≤ p,
one has 2(m + n − 2) ≤ mn < p, since p is prime. This permits Serre's
theorem for the exterior square of the natural module for GL(V ⊕ W).
The remaining line factors act by scalars. Finally, Jantzen's theorem
supplies a direct sum decomposition into simple modules for the ambient
group.

## Operator algebras in the converse of Serre's theorem

For a nondegenerate rational representation of a connected reductive group,
[IsRational.operatorSubgroup_le_parSubgroup](../../CompleteReducibility/Semisimplicity/OperatorParabolic.lean#L62)
proves that each parabolic containing Y also contains the elements acting,
in both directions, through the operator algebra of Y. This implies
`IsRational.cr_of_operatorSubgroup`. The entries of the conjugated operators
depend linearly on the operators, so their polynomial extensions pass to the
operator algebra. The [matrix criterion](../../AlgGroups/Structure/Dynamic/MatrixEntries.lean) uses
the extension of the inverse to recover a point over the polynomial ring.
To [reflect parabolic membership](../../AlgGroups/Structure/Tori/ParabolicReflection.lean) from the
image in GL, one first reflects Levi membership. Commutators with a
cocharacter give a connected family through the identity in the kernel,
so they belong to its central torus. The remaining unipotent factor lifts.
