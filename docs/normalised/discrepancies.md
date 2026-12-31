# Statement and proof checks

The numbering refers to [the journal article](https://doi.org/10.1017/fms.2020.25).
The [theorem index](../relative-complete-reducibility-and-normalised-subgroups.md) identifies the corresponding Lean files.
The linked notes give the precise hypotheses and distinguish formal
counterexamples from explanatory arguments.

## Introduction and preliminaries

| Passage | Issue and treatment |
| --- | --- |
| Introduction after Theorem 4 | The image index in 5.5 need not give a weaker condition. [The two indices](separability.md) can be 1 and 2 in characteristic two. Both results stand. |
| Introduction, cross-reference on p. 3 | [Corollary 5.7](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Consequences.lean) gives separability. Corollary 5.8 adds the semisimplicity hypothesis and concludes relative complete reducibility. |
| Remark 2.2 | A generic tuple for H may have entries outside N. The [extension result](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Preliminaries/GenericTuples.lean) starts with entries in H, so their images lie in π(H). A [counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Generic.lean) rules out repairing an arbitrary tuple just by appending entries. |
| Remark 2.3, ambient groups | Restricting the equal-parabolic test to a nonreductive ambient subgroup can change the answer. Use the [reductive comparison](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Preliminaries/Ambient.lean). The [upper triangular subgroup of SL₂](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Ambient.lean) witnesses the difference. |
| Remark 2.3, orbit assertion | The [closed-orbit result](../../AlgGroups/Structure/GIT/UnipotentComponents.lean) applies to affine varieties when the identity component is unipotent. Translation on the projective line has a nonclosed orbit, as explained in the [preliminary checks](preliminaries.md). |

## Supplements and examples

The [supplement guide](supplement.md) treats separately the ambient
reductivity, full centraliser, connected quotient, two intersections and
nonsplitting in Remark 3.2. In the [guide to Example 3.10](diagonal-example.md)
the seven entries address the following distinct points.

| Passage | Treatment |
| --- | --- |
| Remark 3.2, ambient group | [The specified semidirect product](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Radical.lean) has nontrivial connected unipotent radical. It lies outside the reductive ambient hypothesis. |
| Remark 3.2, centraliser | The connected unipotent group U is C°. The [full centraliser](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Perfect.lean) also contains the centre of SL₃. |
| Remark 3.2, quotient | The identity components of [N/U and N/C](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Models.lean) are respectively K and K/Z(K). The image of x complements each identity component. |
| Remark 3.2, intersections | [M ∩ U has order two and M ∩ C has order six](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Main.lean). Both restricted extensions are [nonsplit](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Quotient.lean#L92). |
| Remark 3.2, “smallest” | Use minimality by inclusion and the minimum finite index over K. [Another four-component supplement](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Supplement.lean) omits the chosen lift. |
| Theorem 3.5, proof on p. 9 | The subgroup M Z(K°)° contains K°. Its image need not contain all of f(K) when K is disconnected. Passing to f(K°) = f(K)° preserves the cocharacter test. [Theorem 3.5](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Images.lean) retains the full f(K) in its statement. |
| After Proposition 3.8, p. 11 | The phrase “H is a subgroup of G” requires H ≤ N for π(H) to be defined. [Corollary 3.9](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Irreducibility.lean) already assumes this. |
| 3.10, small orthogonal dimensions | Impose the nontrivial simple natural-module hypotheses. The [line and plane cases](diagonal-boundary.md) show the failures in small dimension. |
| 3.10, odd orthogonal dimension in characteristic two | Require a nondegenerate polar form for the doubled construction. See [the singular doubled form](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Odd.lean). |
| 3.10(1) | The scalar torus acts diagonally in the two isotropic graphs. |
| 3.10(2), Levi subgroups | Exclude proper Levis. The trivial cocharacter gives the whole group. |
| 3.10(3) | Assume a simple nonisomorphic second summand. [The repeated summand in Sp₆](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Repeated.lean) gives a stable isotropic graph and a [nontrivial connected centraliser](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Torus.lean). |
| 3.10(2), normaliser | The full orthogonal normaliser formula in characteristic two uses the repeated full isometry group. The [doubled symmetry in SO₈](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Symmetry.lean) lies outside both smaller products. |
| 3.10, final quotient test | Use the full normaliser quotient and retain any outer action in the module test. |

## Applications and separability

| Passage | Issue and treatment |
| --- | --- |
| Theorem 4.3(1), forward | In positive characteristic require p prime to [π(H) : π(H) ∩ Q°]. See the [characteristic-two counterexample](accuracy.md). |
| Theorem 4.3(1), converse | The same qualification matters even with a nondegenerate representation. See the [characteristic-three counterexample](nondegenerate-counterexample.md). |
| Theorem 4.3(2), forward | Use the same component condition. The [adjoint example](accuracy.md) meets the strict height bound. The [reverse implication](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieConverse.lean) needs no component assumption. |
| Corollary 4.4 | In positive characteristic retain p ∤ [H : H°] and require p > 2h_K − 2. The [endpoint for SL₂](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Endpoint.lean) fails even with H connected. |
| Theorem 4.8(2), lower bound | The [preimage inclusion](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Clifford.lean) can fail for disconnected C. [The proof](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Clifford.lean) lifts the necessary elements through the connected normaliser. The statement stands. |
| Theorem 4.8(2), upper bound | The inclusion on p. 16 involving the normaliser of H does not give the required upper bound. The [quotient argument](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Clifford.lean) uses π(N_N(HC)) = N_Q(π(H)). |
| Example 4.10, dimension | Use n ≥ 3. The [degree-two line stabiliser](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/DegreeTwo.lean) fails the asserted relative complete reducibility. |
| Example 4.10, diagonal matrices | Use [a suitable witness](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Witness.lean). The [scalar −I](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/DiagonalScalar.lean) rules out the universal reading. |
| Theorem 5.4, proof of the index implication | The index for N does not in general control the displayed image index for H. The [proof](separability.md) passes through the subgroup acting by inner automorphisms. |
| Theorem 5.4, replacement of H | Replacing H by HC ∩ M can change π(H ∩ N°). The [same example](separability.md) explains this second problem. |
| Remark 5.9 | Divisibility of the ordinary product index requires [a nontrivial p-group](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/CommutingComplement.lean). |

## Lie algebras

| Passage | Issue and treatment |
| --- | --- |
| Lemma 6.1(1) | Use the image from N° to Q°. The [SL₂ torus example](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Preimage.lean) detects extra components in G° ∩ N. |
| Lemma 6.1(2) | Take the inverse image in N° under the restricted map. The [connected formulas](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/IdentityComponents.lean) handle both parabolics and Levis. |
| Theorem 6.2, proof | An isogeny need only lift a positive multiple of a cocharacter. This suffices for the [Lie comparison](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/NormaliserQuotient.lean). |
| Corollary 6.3, notation | The [Lie algebra guide](lie-algebras.md) distinguishes the Lie algebra of the reduced centraliser from the infinitesimal fixed space. |

## Ground fields

The [rationality guide](rationality.md) treats each issue in detail.

| Passage | Issue and treatment |
| --- | --- |
| Lemma 7.1, quotient | Form the preimage under the quotient by the derived subgroup of K°. A preimage under π contains C. |
| Lemma 7.1, imperfect fields | The reduced supplement need not descend. Use the [scheme form](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Supplement.lean), the [identity component](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/ConnectedSupplement.lean) or the perfect-field version. The [obstruction](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/Counterexample.lean) is explicit. |
| Lemma 7.2, target | Use N/C for the [isogeny](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/CocharacterLift.lean). In general G/C is a different target. |
| Lemma 7.2, trivial cocharacter | The [lifting argument](../../AlgGroups/Structure/Isogeny/RationalLift.lean) does not require a positive-dimensional image torus. |
| Lemma 7.3 | The reduction replacing H by HC can change parabolic containment. [Comparison via C°](../../AlgGroups/Structure/Isogeny/TorusKernel.lean) handles H directly. The specified supplement centralises C on its identity component. |
| Theorem 7.4 | The [proof over arbitrary fields](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean) avoids descent of a reduced supplement. |
| Theorem 7.9, projected orbit | [The fibre argument](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean) compares π(K(F)) with the full Q(F) used in 7.7. |
| Theorem 7.9, quotient domain on p. 31 | Read Nⁿ for N. The [map on tuples](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean) takes values in Qⁿ. |
| Theorem 7.9, translations | A geometric translation need not be defined over F. Apply the comparison pointwise on the fibre. |
