# Accuracy checks for §§4 and 6

The [checks of Remarks 2.2 and 2.3](preliminaries.md) address the domain of the quotient map and the change of ambient group.

These checks concern the published [Theorems 4.3 and 4.8, Corollary 4.4 and Lemma 6.1, pp. 13–16 and 22–23](https://doi.org/10.1017/fms.2020.25). They work over any algebraically closed field of the indicated characteristic. The declarations are in `AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy`.

## Theorem 4.3(1)

[theorem_4_3_1_counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Component.lean#L37) takes G = SL₂ in characteristic two, K the diagonal maximal torus and H = N = N_G(K). It proves relative complete reducibility and exhibits a finite-dimensional rational π(N)-module with n(V) = 0 whose restriction to π(H) fails to be semisimple. Thus the printed forward implication fails even when p > n(V).

* [`Accuracy.SL`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/SL.lean) and [`Accuracy.Monomial`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Monomial.lean) describe the points of SL₂ and its torus. Conjugating a diagonal element with distinct eigenvalues shows that elements of N are monomial. The identity and the coordinate swap represent the two cosets modulo the torus.
* [`Accuracy.Quotient`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Quotient.lean) identifies the centraliser with the torus and proves that the quotient has precisely two geometric points. The final theorem uses [exists_lie_quotient](../../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean#L50) to supply the quotient, including the scheme-kernel equality. Since π(H) is the entire quotient, the comparison theorem gives relative complete reducibility.
* [`Accuracy.Regular`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Regular.lean) constructs the regular action on functions. Interpolation at the two points proves rationality. If a projection onto constants were equivariant, it would take the same value on the two point masses. Their sum is the constant function 1, so in characteristic two the projection would send 1 to zero.
* [`Accuracy.Zero`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Zero.lean) proves that the connected component is trivial on points and that its root set is empty. The constant functions witness weight zero. The maximum of the Serre heights of the occurring weights is exactly zero, and the module satisfies `BelowSerreBound` at 2.

The computed index [π(H) : π(H) ∩ π(N)°] is 2. The component hypothesis in the corrected [theorem_4_3_1](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/Action.lean#L51) excludes this example. A [separate accuracy check](nondegenerate-counterexample.md) treats the converse in characteristic three.

## Theorem 4.3(2)

[theorem_4_3_2_counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Adjoint.lean#L34) takes G = GL₆ in characteristic three, K the Levi subgroup with three diagonal blocks of size two and H = N_G(K). This example has a nonempty root system. The normaliser satisfies relative complete reducibility by Corollary 4.1, and 3 > 2h_K − 2 = 2. Nevertheless the H-module Lie K fails to be semisimple. This verifies the need to qualify the printed forward implication even with the strict bound.

* [`Accuracy.Blocks`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Blocks.lean) uses the cocharacter with weights (0,0,1,1,2,2). It computes the three-block condition both on points and on the Lie algebra of its Levi.
* [`Accuracy.BlockRoots`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/BlockRoots.lean) exhibits a root and proves that summing the first, third and fifth entries of each root gives ±1. Hence no difference of roots is a root. [`Accuracy.BlockHeight`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/BlockHeight.lean) transports this fact to K°. Every positive root is then simple. The maximum pairing with the sum of positive coroots is two, and the proof gives the exact `AboveTwiceCoxeter` hypothesis of [theorem_4_3_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LiePositive.lean#L43).
* [`Accuracy.Rotation`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Rotation.lean) constructs a normalising point s rotating the three pairs. In [`Accuracy.BlockLie`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/BlockLie.lean), the projector X onto the first block satisfies X + Ad(s)X + Ad(s)²X = I. The scalar line is fixed pointwise. In characteristic three the displayed sum lies in any invariant complement of that line, which is impossible.

## Corollary 4.4

[corollary_4_4_endpoint](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Endpoint.lean#L38) takes G = K = H = SL₂ in characteristic two. The group is connected and reductive, the component order is one, and the unipotent radical is trivial. The whole group is relatively completely reducible. Nevertheless its Lie algebra fails to be semisimple under the adjoint action, so conditions (1) and (3) hold while (2) fails at the printed endpoint.

[`Accuracy.Height`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Height.lean) computes the maximum pairing of a root with the sum of the positive coroots. The two roots are opposites, and the maximum is exactly 2 for either choice of positive system. This verifies p = 2h_K − 2 in the root formulation.

[`Accuracy.Tangent`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Tangent.lean) works in the Lie algebra of the actual SL₂ coordinate ring. Take X mapping to the matrix unit E₂₁ and u(t) = I + tE₁₂. The tangent matrix of Ad(u(t))X − X is tI + t²E₁₂. Subtracting t² times the difference at 1 gives (t − t²)I, nonzero for t outside {0,1}. In [`Accuracy.Scalar`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Scalar.lean), injectivity of the tangent map makes its span a pointwise fixed line. Every invariant complement would contain all these adjoint differences and hence a nonzero element of the fixed line. This is the obstruction at equality in the bound.

## The proof of Theorem 4.8(2)

The proof on p. 16 uses the inclusion
\[
  \pi^{-1}\!\left(C_{\pi(N)}(\pi(H))^\circ\right)
  \leq N_N(HC)^\circ.
\]
[theorem_4_8_2_proof_counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Clifford.lean#L87) proves the strict reverse inclusion in one case. Take G = K = H to be the reduced two-point quotient constructed for the check of Theorem 4.3(1) in characteristic two. The group is reductive and H is relatively completely reducible. Since K° = 1, both N and C equal G. The new quotient π from G to G/C has trivial target and the prescribed scheme kernel. The left-hand side is all of G, whereas the right-hand side is G° = 1.

The assertion of [Theorem 4.8(2)](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Clifford.lean) still holds. Its Lean proof lifts each required point in the connected component of the image normaliser to **some** point in the connected component of the source normaliser. Other lifts may lie outside that component.

There is a second issue in the upper bound on p. 16. The hypothesis
places H′C in the normaliser of HC. The displayed inclusion for the
normaliser of H therefore does not suffice. Taking the full preimage
HC of π(H) gives π(N_N(HC)) = N_Q(π(H)), the equality used in Lean.

## Lemma 6.1(1) and (2)

[lemma_6_1_1_2_counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Preimage.lean#L28) reuses the SL₂ normaliser quotient of Theorem 4.3(1) and takes the trivial cocharacter. The ambient parabolic and Levi both equal G, which is connected. Thus both printed sources Pλ° ∩ N and Lλ° ∩ N equal N. The quotient Q has two points and Q° is trivial. Both printed targets equal Q°.

The four strict inequalities in Lean certify that both images are larger than asserted in (1) and both inverse images are smaller than asserted in (2). The disconnected ambient group discussed in the [Lie algebra guide](lie-algebras.md) illustrates how the opposite inclusion can also fail in (2). Restricting the quotient map to N° as in [lemma_6_1_1_2_corrected](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/IdentityComponents.lean#L135) resolves the discrepancy.
