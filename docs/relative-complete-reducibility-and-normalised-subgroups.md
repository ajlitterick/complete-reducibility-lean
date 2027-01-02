# Relative complete reducibility and normalised subgroups

M. Gruchot, A. Litterick and G. Röhrle, [*Relative complete reducibility and normalized subgroups*](https://doi.org/10.1017/fms.2020.25), *Forum of Mathematics, Sigma* **8** (2020), e30. The numbering follows the [journal PDF](https://repository.essex.ac.uk/27382/1/relative_complete_reducibility_and_normalized_subgroups.pdf).

```lean
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups

open AlgebraicGeometry.GroupScheme
open AlgebraicGeometry.GroupScheme.NormalisedSubgroups

#check theorem_1
#check theorem_3
#check theorem_4_12
#check theorem_7_7
```

For a reductive subgroup K of G put N = N_G(K°), C = C_G(K°) and Q = N/C.
The map π has domain N. The main theorem replaces the relative test for a
subgroup H of N by the ordinary complete reducibility test for π(H) in Q.
The tuple version compares the closedness of a K-orbit with that of a Q-orbit.
None of G, K, H or N is required to be connected.

The [library map](normalised/library-map.md) gives the narrower imports for the group
theory, representation theory and complete reducibility criteria used here.
The [declaration index](normalised/declarations.md) links each of the 63 numbered entries
to its Lean definitions, statements and checks.

| To read | Import |
| --- | --- |
| Main theorems and applications | [`Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Results`](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Results.lean) |
| Worked examples | [`Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Examples`](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Examples.lean) |
| Checks on statements, proofs and boundary cases | [`Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Qualifications`](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Qualifications.lean) |

Two checks accompany the worked examples in `Examples`. They concern the
[alternative supplement in Remark 3.2](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Supplement.lean) and the
[degree-two case of Example 4.10](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/DegreeTwo.lean).

The [accuracy notes](normalised/discrepancies.md) distinguish changes to statements from
issues confined to the printed arguments. In particular, the equivalences in
4.3 and 4.4 need qualifications in positive characteristic. The
[exceptional-factor inputs](#exceptional-factor-inputs) below are separate
mathematical dependencies.

## Main results

| Journal | Declaration | Content |
| --- | --- | --- |
| Theorem 1 | [theorem_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Main.lean#L96) | Relative complete reducibility and the normaliser quotient |
| Corollary 2 | [corollary_2](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Reductivity.lean#L118) | Centralisation of K° by the unipotent radical of H, with converse in characteristic zero |
| Theorem 3 | [theorem_3](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Main.lean#L108) | Closed orbits of nonempty tuples in N |
| Theorem 4 | [theorem_4](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Consequences.lean#L38) | Semisimplicity of Lie(K) and the normaliser index |
| Theorem 5 | [theorem_5](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/GeneralLinear.lean#L16) | The relative reductive pair criterion in a general linear group |
| Theorem 6 | [theorem_6](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Separability/Consequences.lean#L78) | The reductive pair criterion in very good characteristic or characteristic zero |

## Preliminaries and the normaliser

The coordinate algebra of G is A. Hopf ideals describe closed subgroups,
and a bialgebra map induces a group homomorphism on points in the opposite
direction. A quotient map supplied with a theorem is arbitrary subject to
the displayed hypotheses. [Existence of the geometric quotient](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Reductivity.lean)
and [existence with the required kernel ideal](../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean)
are proved separately.

| Journal | Lean | Scope |
| --- | --- | --- |
| Definition 1 | [IsRelativelyGCompletelyReducible](../CompleteReducibility/RelativeCR.lean#L87) | Cocharacters of K with equal parabolics in G |
| Theorem 2.1 | [theorem_2_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Preliminaries/GenericTuples.lean#L26) | The generic tuple criterion |
| Remark 2.2 | [remark_2_2_lengthen and remark_2_2](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Preliminaries/GenericTuples.lean) | Extension of a generic tuple with entries in H, [topological generators](../AlgGroups/Structure/GIT/GenericClosure.lean) and [their images](../AlgGroups/Structure/GIT/GeneratedImage.lean) |
| Remark 2.3 | [remark_2_3, remark_2_3_cocharacters and remark_2_3_unipotent](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Preliminaries/Ambient.lean), [affine orbits](../AlgGroups/Structure/GIT/UnipotentComponents.lean) | Reductive ambient groups and the trivial cocharacter case |
| Lemma 3.1 | [lemma_3_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Supplement.lean#L81) | Reductive supplement, isogeny and the two product formulas |
| Remark 3.2 | [remark_3_2_reductive](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/ReductiveFactors.lean#L70), [remark_3_2](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Main.lean#L55), [quotient_models](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/SupplementExample/Models.lean#L53) | Centralising factors and the [nonsplit extension](normalised/supplement.md) |
| Remark 3.3 | [remark_3_3](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/CentralExtension.lean#L21) | Adjoining C in the conjugacy test |
| Remark 3.4 | [remark_3_4](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Converse.lean#L25) | The reverse normalisation assumption |
| Theorem 3.5 | [theorem_3_5](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Images.lean#L122) | The image criterion for ker f ≤ C and H ≤ M ker f, using the full image of K |
| Remark 3.6 | [remark_3_6](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/WeylExample.lean#L36), [remark_3_6_quotient](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/WeylQuotient.lean#L29) | The maximal torus normaliser example and [irreducibility of the normaliser](../CompleteReducibility/IrreducibleTorusNormaliser.lean) |
| Remark 3.7 | [remark_3_7_centralizer and remark_3_7](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Noncentral.lean) | Centralisers and proper Levi subgroups |
| Proposition 3.8 | [proposition_3_8 and proposition_3_8_quotient](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Irreducibility.lean) | Images and inverse images of parabolics and Levis for cocharacters of M |
| Corollary 3.9 | [corollary_3_9](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Irreducibility.lean#L264) | Irreducibility when K° is semisimple |
| Example 3.10 | [Detailed proof index and qualifications](normalised/diagonal-example.md) | The three diagonal constructions, centralisers, normalisers and module tests |

## Applications

| Journal | Lean | Scope |
| --- | --- | --- |
| Corollary 4.1 | [corollary_4_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Reductivity.lean#L71) | The normaliser and the centraliser |
| Theorem 4.2(1) | [theorem_4_2_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Reductivity.lean#L108) | Rᵤ(H) ≤ C in every characteristic |
| Theorem 4.2(2) | [theorem_4_2_2_char_zero](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Reductivity.lean#L113), [theorem_4_2_2_classical and theorem_4_2_2_of_exceptional](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/RankBound.lean) | The converse with the component and rank hypotheses in positive characteristic |
| Theorem 4.3(1) | [theorem_4_3_1_char_zero and theorem_4_3_1](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/Action.lean) | Low height and semisimplicity for a Q-module, with nondegeneracy in the converse. In positive characteristic both directions assume p ∤ [π(H) : π(H) ∩ Q°] |
| Theorem 4.3(2) | [characteristic zero](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieZero.lean), [theorem_4_3_2](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LiePositive.lean#L43), [theorem_4_3_2_reverse](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieConverse.lean#L68) | The adjoint module. Only the forward implication uses the component condition of 4.3(1) |
| Corollary 4.4 | [corollary_4_4_char_zero](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieZero.lean#L47), [corollary_4_4_of_exceptional](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieCorollary.lean#L36) | Three equivalent conditions. In positive characteristic assume p > 2h_K − 2 and p ∤ [H : H°] |
| Corollary 4.5 | [corollary_4_5_char_zero and corollary_4_5](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/SmallDimension.lean) | Semisimplicity on H for connected Q, with dim V ≤ p in positive characteristic |
| Corollary 4.6 | [corollary_4_6](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/TensorCriterion.lean#L27) | The semisimplicity test on V ⊗ V∗ for connected Q and nondegenerate V |
| Remark 4.7 | [remark_4_7_nondegenerate](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/ActorKernel.lean#L52), [remark_4_7](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/RestrictionToActor.lean#L34), [intrinsic criterion](../CompleteReducibility/Relative/IntrinsicCriterion.lean) | Restriction to K preserves nondegeneracy. For connected Q and H ≤ K, the tensor test gives K-complete reducibility |
| Theorem 4.8 | [theorem_4_8](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Clifford.lean#L82) | Normal subgroups, the normaliser interval, the normaliser and the centraliser |
| Remark 4.9 and Example 4.10 | [Matrix examples and degree restrictions](normalised/matrix-examples.md) | Counterexamples without normalisation |
| Corollary 4.11 | [corollary_4_11_char_zero](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Commuting.lean#L64), [corollary_4_11_classical and corollary_4_11_of_exceptional](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Commuting.lean) | Products of commuting connected subgroups for connected Q. In positive characteristic assume p > 3 or p good for K |
| Theorem 4.12 | [theorem_4_12](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/ClosedOrbits/Comparison.lean#L52) | All four closed-orbit conditions, including the full inverse image |
| Remark 4.13 | [remark_4_13](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/ClosedOrbits/DirectComparison.lean#L38) | A direct proof using translation and closedness inside a fibre |
| Corollary 4.14 | [corollary_4_14](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/ClosedOrbits/Stability.lean#L134) | The four stability conditions, with the action kernel accounted for |

### Exceptional-factor inputs

In the following four places the general positive characteristic proof in
this library takes a **theorem as an explicit hypothesis**. It can be
instantiated independently. No extra axiom is declared.

* [Serre's rank theorem, Théorème 4.4](https://www.numdam.org/item/SB_2003-2004__46__195_0.pdf)
  is needed for connected reductive subgroups in exceptional simple factors
  of rank less than p. [ExceptionalRankBound](../CompleteReducibility/SerreRankBound/FactorCriterion.lean#L16) states
  exactly that residual assertion. It enters the converse in Theorem 4.2(2),
  the reverse implication of Theorem 4.3(1) and the radical comparison in
  Corollary 4.4. In the first and third instances the factors are those of
  K°. In the second they are those of Q°. The classical case is discharged
  by [ExceptionalRankBound.of_classical](../CompleteReducibility/SerreRankBound/FactorCriterion.lean#L28).
* For Corollary 4.11 the input is the exceptional simple-factor case of
  [Bate, Martin and Röhrle, Theorem 1.3](https://arxiv.org/abs/math/0609433)
  for the product of commuting connected subgroups. It is the explicit
  hypothesis `hex` on the exceptional factors of K°. The library proves
  [the factor reduction](../CompleteReducibility/CommutingReduction.lean)
  and applies it under the characteristic hypothesis. In
  [characteristic zero](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Commuting.lean), reductivity of the product
  suffices without an exceptional-factor hypothesis.

The [forward](../CompleteReducibility/Semisimplicity/SerreForward.lean) and [reverse](../CompleteReducibility/Semisimplicity/SerreConverse.lean) height
arguments separate the representation theory from the rank input. The
[adjoint converse](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieConverse.lean) instead uses the differential of
the sum of the positive coroots. The [small-dimension theorem](../CompleteReducibility/Semisimplicity/SmallDimension.lean)
used in 4.5 needs no exceptional-factor hypothesis.

## Separability, Lie algebras and ground fields

| Section | Declarations and proofs |
| --- | --- |
| §5, Definitions 2 and 3, Theorem 5.1 through Remark 5.9 | [Separability and relative reductive pairs](normalised/separability.md), including the characteristic-two examples and the index comparisons |
| §6, Lemma 6.1 through Corollary 6.6 | [Lie algebras and adjoint tuples](normalised/lie-algebras.md), with [the quotient construction](normalised/quotient-kernel.md) and the corrected connected-component formulas |
| §7, Definition 4 | [IsRelativelyGCompletelyReducibleOver](../CompleteReducibility/Relative/Rationality/Family.lean#L36) |
| §7, Lemma 7.1 through Theorem 7.9 | [Rationality](normalised/rationality.md), with [ground quotient models](normalised/quotient-over-the-ground-field.md) and [Definitions 5 and 6 for actions on varieties](normalised/cocharacter-closure.md) |

The letter F in §7 of the Lean development denotes the ground field. It
need not be perfect. In particular, [GroundNormaliser.exists_of_defined](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/GroundQuotient.lean#L32)
constructs the quotient data used by Theorems 7.4, 7.7 and 7.9 directly
from the field-of-definition hypotheses. Corollary 7.8 treats arbitrary
subgroups satisfying its own rationality conditions.
