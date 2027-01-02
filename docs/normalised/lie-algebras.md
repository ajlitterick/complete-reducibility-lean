# Relative complete reducibility and normalized subgroups, Lie algebras

Gruchot, Litterick and Röhrle, [*Forum of Mathematics, Sigma* **8** (2020), e30](https://doi.org/10.1017/fms.2020.25), pp. 14–15 and 22–25.
The numbered results below are in
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups`.

## Section 6

| Journal | Lean result | Interpretation |
| --- | --- | --- |
| Lemma 6.1 (1)–(2) | [lemma_6_1_1_2_corrected](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/IdentityComponents.lean#L135) | Image and preimage under the restriction N° → Q°. The component changes are detailed below. |
| Lemma 6.1 (3)–(5) | [lemma_6_1_3_4_5](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/LiePreimages.lean#L50) | Parabolic and Levi Lie algebras under inclusion into G and projection to Q. |
| Theorem 6.2 | [theorem_6_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/NormaliserQuotient.lean#L73) | The images of a Lie subalgebra of Lie(N) in Lie(G) and Lie(Q) satisfy the two equivalent tests. |
| Corollary 6.3 | [corollary_6_3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/PassingToLieAlgebras.lean#L109) | Relative complete reducibility of Lie(N) and Lie(C). |
| Theorem 6.4 | [theorem_6_4](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/PassingToLieAlgebras.lean#L94) | Relative complete reducibility passes from a closed H normalising K° to Lie(H). |
| Theorem 6.5 | [theorem_6_5](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/ClosedOrbits.lean#L66) | Equality of the two closed-orbit criteria for positive finite tuples. |
| Corollary 6.6 | [corollary_6_6](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/ClosedOrbits.lean#L80) | Equivalences between (1) and each of (2), (3), (4), with the entire inverse image embedded in Lie(G)ⁿ. |

## Statements and conventions

The field is algebraically closed. G and K are reductive and may be
disconnected. The Hopf ideal K presents the closed subgroup inside G.
N and C are the **reduced** normaliser and centraliser of K°, matching
the opening notation in Section 6. Thus 𝔫 and 𝔠 in Corollary 6.3 mean
their Lie algebras. This distinction matters for a non-smooth
scheme-theoretic centraliser. In Theorem 6.4 the Hopf ideal H likewise
presents a closed algebraic subgroup.

The quotient map π in the statements using it is a morphism from N
onto a reduced group Q with kernel C on geometric points. For the results
involving dπ, the condition `kerIdeal π = vanishingIdeal k Nₐ (pull π).ker`
also identifies its scheme kernel with the reduced subgroup C. This is
part of specifying the quotient by C in positive characteristic. Surjectivity
and the kernel on geometric points alone would allow composition with
a Frobenius isogeny. [`Lie.QuotientDifferential`](../../AlgGroups/Structure/Lie/QuotientDifferential.lean)
proves surjectivity of dπ from the dimension formula and rank-nullity.
The vanishing ideal of the centraliser in N gives its Lie algebra as the
kernel of dπ. The results are for every such quotient map supplied as
in the paper. [smooth_normaliser_quotient](../../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean#L20)
supplies a quotient with the prescribed reduced scheme kernel.

In Lemma 6.1, a cocharacter of N with values in K° is used. Its pushforward
along the inclusion is the specified cocharacter of G. The condition
on values is equivalent to factorisation through K°. The parabolic and
Levi of N are the intersections of the corresponding subgroups of G
with N. Smoothness of these two subgroups of N follows from the
dynamic-subgroup results for reduced N.

## Discrepancies and corrections

### Lemma 6.1 (1), pp. 22–23

The printed source Pλ° ∩ N can contain points mapping outside Q°. For
example, take G = SL₂, K a maximal torus and λ trivial. Then Pλ° = Lλ° = G
while Q is the Weyl group of order two. The printed images are Q, and
the asserted right-hand sides are trivial. The formal
[counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Preimage.lean) checks both equalities.

The corrected source is Pλ ∩ N° and likewise Lλ ∩ N°. The images are
Pπλ ∩ Q° and Lπλ ∩ Q°. These intersections on the right are the indicated
identity components since Q° is connected reductive.

### Lemma 6.1 (2), p. 23

The printed preimage in N contains all of C, which need not lie in G°.
For G = K × F with K connected reductive, F a nontrivial finite constant
group and λ trivial, Q is connected and the printed preimage is G.
Both printed right-hand sides are G° = K × 1.
The example for (1) also disproves (2), with the opposite strict
inclusion. In that case the preimage of Q° equals K and the printed
right-hand sides equal N.

The corrected preimages use π restricted to N° and give Pλ ∩ N° and
Lλ ∩ N°. This formulation also avoids identifying the identity component
of the Levi of a possibly nonreductive N with its intersection with N°.
The proof reflects Levi membership using finite derived-central
intersection, then lifts the unipotent factor to reflect parabolic
membership. The Lie algebra conclusions (3)–(5) are unchanged.

### Proof of Theorem 6.2, p. 24

The claim of surjectivity on cocharacters is too strong. For G = K = SL₂,
the quotient SL₂ → PGL₂ takes the integral cocharacters of the diagonal
torus to the even multiples of the primitive cocharacter in the image
torus. A lift of that primitive cocharacter would have to lie in the
preimage torus. The proof uses a **positive multiple** of each cocharacter,
which suffices since this leaves the parabolic unchanged. The theorem
itself is unchanged.

## Proof dependencies

* [`Lie.RelativeCriterion`](../../CompleteReducibility/Lie/RelativeCriterion.lean) uses equality of group
  parabolics in the definition of LieCR. It proves the equivalent
  unipotent conjugacy test and its restriction to a closed subgroup.
  [`LieAlgebras.NormaliserQuotient`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/NormaliserQuotient.lean) uses Lemma 3.1 to apply the
  [quotient comparison](../../CompleteReducibility/Lie/QuotientCriterion.lean), which lifts positive
  multiples and unipotent elements. The Lie preimage test
  follows by detecting each nonzero adjoint weight with the differential.
* [`GIT.VectorPolynomials`](../../AlgGroups/Structure/GIT/VectorPolynomials.lean), [`GIT.VectorOrbitBoundary`](../../ReductiveReps/GIT/VectorOrbitBoundary.lean),
  [`GIT.VectorLimits`](../../ReductiveReps/GIT/VectorLimits.lean), [`GIT.VectorOrbitCriterion`](../../ReductiveReps/GIT/VectorOrbitCriterion.lean)
  and [`GIT.FiniteExtension`](../../ReductiveReps/GIT/FiniteExtension.lean) treat rational actions on
  vector spaces. Closedness is tested with the algebra generated by all
  linear forms. Openness of the orbit map, the open cell and
  Hilbert–Mumford give the closed-orbit criterion. The finite-extension
  argument passes between the connected and disconnected actors.
* [`Lie.AdjointTuples`](../../AlgGroups/Structure/Lie/AdjointTuples.lean) and [`Lie.AdjointClosedOrbit`](../../CompleteReducibility/Lie/AdjointClosedOrbit.lean)
  apply this criterion to the diagonal adjoint action. Theorem 6.5 uses
  the comparison for sets of tuple entries. Corollary 6.6 uses
  equivariance, linear sections and the inclusion Q° ≤ π(K).
* [`Kempf.RelativeOptimalParabolic`](../../AlgGroups/Structure/Kempf/RelativeOptimalParabolic.lean) restricts a G-invariant length
  to K°. [`GIT.BasisTupleBoundary`](../../ReductiveReps/GIT/BasisTupleBoundary.lean) and
  [`Lie.BasisDestabilisation`](../../ReductiveReps/Lie/BasisDestabilisation.lean) prove the invariance
  required for optimality on a basis tuple of Lie(H). A destabilising
  parabolic would contain H. A unipotent conjugate of its Levi
  would then contain H and hence its Lie algebra, contradicting
  positive least weight. This implements the direct proof of
  Theorem 6.4 without requiring separability of π restricted to H.

## The adjoint representation in Section 4

| Journal | Lean result | Scope |
| --- | --- | --- |
| Theorem 4.3 (2) | [theorem_4_3_2_char_zero](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieZero.lean#L31) | Characteristic zero, including disconnected G, K and H. |
| Theorem 4.3 (2), converse | [theorem_4_3_2_reverse](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieConverse.lean#L68) | The printed implication in positive characteristic under p > 2h_K − 2, with arbitrary component group. |
| Theorem 4.3 (2), equivalence | [theorem_4_3_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LiePositive.lean#L43) | Positive characteristic under p > 2h_K − 2 and the component condition needed for the forward implication. |
| Corollary 4.4 | [corollary_4_4_char_zero](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieZero.lean#L47) | Both equivalences (1) ↔ (2) and (1) ↔ (3) in characteristic zero. |
| Corollary 4.4 | [corollary_4_4_of_exceptional](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieCorollary.lean#L36) | Positive characteristic with the endpoint correction below. The comparison with the unipotent radical uses the absolute rank criterion on exceptional factors. |

### Theorem 4.3 (2), p. 14

The forward implication fails for arbitrary component groups in positive
characteristic. See the formal counterexample
[theorem_4_3_2_counterexample](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Adjoint.lean#L34) in characteristic
three, with G = GL₆, K the three-block Levi GL₂³ and H its normaliser.
The [statement checks](accuracy.md) give the details.

The component condition in [theorem_4_3_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LiePositive.lean#L43) asks
that p be prime to the order of π(H)/(π(H) ∩ Q°). This permits averaging.
It follows from the component hypothesis of Theorem 4.2 (2) on the
order of π(H)/π(H)°. Theorems 4.3 (2) and 4.4 use no extra condition
in characteristic zero.

For the [converse](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieConverse.lean), suppose Lie(K) is semisimple
as an H-module. For every cocharacter c of K° with H ≤ P(c), we seek
an element of U(c) in K° conjugating H into L(c). This argument requires
neither a quotient map nor a component or exceptional-rank hypothesis.

First, [positiveCorootSum_fixed](../../AlgGroups/Structure/RootDatum/PositiveCorootInvariance.lean#L54) proves that
every automorphism fixing c also fixes the sum d of the coroots paired
positively with c. The proof
[transports the sum through a torus-preserving automorphism](../../AlgGroups/Structure/RootDatum/PositiveCorootTransport.lean).
Conjugation inside the Levi L(c) permits this reduction for an arbitrary
automorphism fixing c. The conjugating element fixes d since roots
vanishing on c vanish on d, giving L(c) ≤ L(d).

The limit of H under c therefore fixes the differential D of d.
Semisimplicity splits the cocharacter filtration.
[`LieCorrection.lift_central_differential`](../../AlgGroups/Structure/Lie/CentralDifferential.lean#L58)
applies the [fixed-vector lifting lemma](../../AlgGroups/Structure/Lie/Separability/FixedDimensions.lean) to give
an H-fixed lift D + E of this weight-zero vector, with E in the sum
of the strictly positive c-weight spaces of Lie(K).
Under the height bound, every root pairing positively with c pairs
with d by a nonzero scalar in the field. [Successive corrections](../../AlgGroups/Structure/Lie/PositiveWeightSteps.lean)
in the root groups show that D + E lies in the
[U(c)-orbit of D](../../ReductiveReps/Lie/PositiveOrbit.lean) inside K°. Its
[stabiliser in U(c)](../../ReductiveReps/Lie/PositiveStabiliser.lean) is trivial.
[`Lie.LeviConjugator`](../../ReductiveReps/Lie/LeviConjugator.lean) then shows that conjugating H back to a
subgroup fixing D places it in L(c).

### Corollary 4.4, p. 14

The printed weak inequality p ≥ 2h_K − 2 includes an invalid endpoint.
Take G = K = H = SL₂ in characteristic 2. Conditions (1) and (3)
hold, and the component group is trivial. In Lie(SL₂) the scalar
matrices form an invariant line. A complement stable under the
diagonal torus must be the sum of the two nonzero weight spaces,
spanned by the matrix units E₁₂ and E₂₁. Conjugation by I + E₁₂
sends E₂₁ to E₂₁ + I + E₁₂, outside that sum. This contradicts
condition (2). The formalisation uses the strict inequality
p > 2h_K − 2 of Theorem 4.3 (2). The counterexample is checked in
[corollary_4_4_endpoint](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Endpoint.lean#L38).

For p > 2h_K − 2 and p prime to the order of H/H°, the first equivalence
follows from Theorem 4.3 (2). The second uses Theorem 4.2 (2) and retains
its explicit [ExceptionalRankBound](../../CompleteReducibility/SerreRankBound/FactorCriterion.lean#L16) hypothesis.
For classical simple factors this hypothesis is discharged by
`ExceptionalRankBound.of_classical`.

### Details of the reduction

[`normaliser_lie_action`](../../ReductiveReps/Lie/NormaliserAction.lean#L83) restricts the adjoint
action of N to Lie(K) and proves that C acts trivially. The
[`semisimpleAd_iff_image`](../../ReductiveReps/Lie/NormaliserAction.lean#L31) lemma identifies the
stable-complement condition in Lie(G) with semisimplicity of the image
action on Lie(K). For a quotient with scheme kernel
C, [lie_quotient_action](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieActionQuotient.lean#L101) proves rationality,
nondegeneracy and the equivalence of the two semisimplicity tests.
[`Morphisms.QuotientFibres`](../../AlgGroups/Structure/Morphisms/QuotientFibres.lean) checks invariance on the fibre product by
translating a pair of points with the same image.
[`Algebra.DescentDenominator`](../../AlgGroups/Foundations/Algebra/DescentDenominator.lean) uses the localisation at
a minimal prime and linear algebra over that field to clear common
denominators. [`Morphisms.MatrixCoefficients`](../../AlgGroups/Structure/Morphisms/MatrixCoefficients.lean) translates the
result around the group. [`Morphisms.QuotientRepresentation`](../../AlgGroups/Structure/Morphisms/QuotientRepresentation.lean) combines
these steps to descend all matrix coefficients.

The forward implication of Theorem 4.3 (2) needs only a quotient on
points. Pullback
along K° → Q° yields the rational action of K° on Lie(K).
[`Subgroups.NondegenerateKernel`](../../AlgGroups/Structure/Subgroups/NondegenerateKernel.lean) detects nondegeneracy
using cocharacters of the kernel. [`LowHeight.AdjointWeights`](../../ReductiveReps/LowHeight/AdjointWeights.lean)
shows that each nonzero weight is a root of K°.
[`Semisimplicity.LieComparison`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/LieComparison.lean) compares complete reducibility
and semisimplicity separately on this cover.
[`RootData.PositiveCorootHeight`](../../AlgGroups/RootData/PositiveCorootHeight.lean) and [`LowHeight.CoxeterRank`](../../ReductiveReps/LowHeight/CoxeterRank.lean)
show that pairing with the sum of positive coroots gives twice the root
height and deduce the rank inequality for every simple factor.
[`Morphisms.ComponentOrderImage`](../../AlgGroups/Structure/Morphisms/ComponentOrderImage.lean) proves the divisibility of component
orders, so Corollary 4.4 requires only the order of H/H°.

## Semisimplicity of a low-height module for the connected ambient group

[`LowHeight.Semisimplicity`](../../ReductiveReps/LowHeight/Semisimplicity.lean) proves `IsRational.semisimple_of_belowSerreBound`
in `AlgebraicGeometry.GroupScheme`. It applies to an arbitrary connected
reductive group over an algebraically closed field of prime characteristic
p. If the Serre height of every weight is less than p, the module is
semisimple for the group itself. This is the connected group input to
the semisimplicity argument in Section 4.

The proof first reduces a nonsplit extension of simple modules to two
distinct linked weights. Both orders of the extension are needed here.
[`LowHeight.LinkageCriterion`](../../ReductiveReps/LowHeight/LinkageCriterion.lean) treats this using duality and
the opposition involution. [`LowHeight.Pullback`](../../ReductiveReps/LowHeight/Pullback.lean),
[`LowHeight.FactorCover`](../../ReductiveReps/LowHeight/FactorCover.lean) and [`LowHeight.SimpleReduction`](../../ReductiveReps/LowHeight/SimpleReduction.lean)
allow reduction to simply connected groups of simple type. Under a root
isomorphism onto a subsystem, the height of a dominant translate can only
decrease, since it is the sum of all the positive coroot pairings.

[`LowHeight.TypeA`](../../ReductiveReps/LowHeight/TypeA.lean), [`LowHeight.RankTwo`](../../ReductiveReps/LowHeight/RankTwo.lean)
and [`LowHeight.TypeBCD`](../../ReductiveReps/LowHeight/TypeBCD.lean) bound the height directly from
the linkage inequalities. In types E and F the proof instead translates
by the highest weight ω of a small module. Write the current linked pair
as μ + jω and ν. The coefficient d of a distinguished simple root in
ν − (μ + jω) decreases at each translation. Two quantities stay below p,
the height of μ plus that of the difference and the number 8(d + j).
The latter bound rules out a simultaneous shift of both weights by ω.
Together the bounds also prevent a translation identifying two distinct
weights, via the Casimir divisibility in
[`LowHeight.TranslationCollision`](../../ReductiveReps/LowHeight/TranslationCollision.lean). When d vanishes, the proof
restricts to a proper Levi and invokes induction on the number of roots.
The numerical estimates needed for this argument are kernel-checked
on the Weyl orbits and zero in [`LowHeight.TypeEF`](../../ReductiveReps/LowHeight/TypeEF.lean).

## Rank comparison and Remark 4.7

[`LowHeight.NondegenerateRank`](../../ReductiveReps/LowHeight/NondegenerateRank.lean) proves
`LowHeight.rank_bound_of_belowSerreBound`. For each coroot, some
weight has nonzero pairing with it. Otherwise the corresponding
cocharacter would act trivially. Commuting its image with the associated
root subgroup then gives a nonidentity element in the intersection of
the kernel with a contracting subgroup, contradicting
[nondegeneracy](../../AlgGroups/Structure/Subgroups/ToralKernel.lean).
[`Subgroups.CorootSpan`](../../AlgGroups/Structure/Subgroups/CorootSpan.lean) shows that the coroots with
positive pairing span nonzero multiples of all the simple coroots in
the corresponding component. Thus the rank is bounded by the sum
of the positive pairings, which equals the Serre height of the dominant
translate of the weight. This supplies the rank input for the reverse
implication in Serre's criterion.

For journal Remark 4.7, [`Semisimplicity.ActorKernel`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/ActorKernel.lean)
constructs the inclusion K → N and proves nondegeneracy of the pullback
of any nondegenerate rational N/C-module in
`remark_4_7_nondegenerate`. The proof applies to disconnected groups.
[`Relative.IntrinsicCriterion`](../../CompleteReducibility/Relative/IntrinsicCriterion.lean) proves the relative and absolute
complete reducibility tests agree on subgroups of K in
`isRelativelyGCompletelyReducible_iff_of_subgroup`. Then [remark_4_7](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/RestrictionToActor.lean#L34) applies Corollary 4.6 with N/C
connected. The semisimplicity hypothesis uses V ⊗ V* with its action
restricted directly to H ≤ K.
