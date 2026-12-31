# Relative complete reducibility and normalized subgroups, rationality

Gruchot, Litterick and Röhrle, [*Forum of Mathematics, Sigma* **8** (2020), e30](https://doi.org/10.1017/fms.2020.25), pp. 26–31. Numbered declarations are in
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups`.

## Statements

| Journal | Lean declaration | Content |
| --- | --- | --- |
| Lemma 7.1, perfect F | [lemma_7_1](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Supplement.lean#L95) | An F-defined reductive supplement and F-defined isogeny. |
| Lemma 7.1, arbitrary F | [lemma_7_1_scheme](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Supplement.lean#L83) | An F-subgroup scheme whose geometric reduction is a reductive supplement. The restricted quotient is defined over F and has finite scheme kernel. |
| Lemma 7.1, identity component | [lemma_7_1_identity](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/ConnectedSupplement.lean#L52) | The reduced geometric supplement may be chosen with F-defined identity component over an arbitrary field. |
| Lemma 7.1, obstruction | [lemma_7_1_obstruction and lemma_7_1_parameter](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/Counterexample.lean) | The entire reduced supplement need not descend. |
| Lemma 7.2 | [lemma_7_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/CocharacterLift.lean#L43) | Positive multiples lift rationally for the quotient N/C, preserving the parabolic and Levi. |
| Lemma 7.3 | [lemma_7_3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/TorusKernel.lean#L67) | Rational complete reducibility across the quotient with C° a torus, using the stated supplement. |
| Theorem 7.4, Remark 7.5 | [theorem_7_4](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean#L134) | Rational relative complete reducibility for subgroups of N, with no field of definition imposed on H. |
| Theorem 7.6 | [theorem_7_6](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean#L29) | Rational orbit test for a generic tuple. |
| Theorem 7.7 | [theorem_7_7](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean#L143) | Rational orbit comparison for every nonempty finite tuple in N. |
| Corollary 7.8 (1) | [corollary_7_8_1](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/BaseChange.lean#L28) | Base change along separable algebraic extensions, for general H with H and C_K(H) defined over F. |
| Corollary 7.8 (2) | [corollary_7_8_2](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/BaseChange.lean#L73) | Change of actor to C_K(S) for an F-defined torus S in C_K(H). |
| Theorem 7.9 | [theorem_7_9](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean#L86) | Equivalences between (1) and each of (2), (3), (4). |

## Conventions

F is the paper's ground field. The letter k in Lean denotes an algebraic
closure. G, K and the other reductive groups may be disconnected.
The coordinate algebra of G is A over F and k ⊗ A over k. For a
subgroup of geometric points, `IsDefinedOver` means that it is closed
and its full vanishing ideal comes from F. This convention uses reduced
algebraic groups.

In [GroundNormaliser](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Normaliser.lean#L70), K is a closed subgroup
of G and the ground coordinate rings of N and Q = N/C are D and B.
The variable j is the comorphism of the inclusion N → G and π is the
comorphism of the given quotient N → Q. Their ranges and kernels on
geometric points identify N and C with the normaliser and centraliser
of K°. The geometric coordinate rings of N and Q are reduced. In the
cocharacter lifting and orbit arguments the scheme kernel of π is
also geometrically reduced. This condition specifies the quotient by
the reduced centraliser. Surjectivity and the right kernel on geometric
points alone would allow composition with Frobenius. The field of
definition of these morphisms is expressed on ground coordinates.
The group H in Theorem 7.4 is given in N and mapped into G and Q.

[GroundNormaliser.exists_of_defined](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/GroundQuotient.lean#L32)
constructs these models and proves the reducedness assertions from
the paper's hypotheses that K, N and C are defined over F. The
[ground quotient guide](quotient-over-the-ground-field.md) describes the construction
over arbitrary fields.

For Lemmas 7.2 and 7.3 we make explicit the property of the indicated
supplement that C centralises M°. In the setting of Lemma 7.1 this
follows from M° = [K°,K°], as proved in
[GroundSupplement.central](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Supplement.lean#L51).
As in the journal, an isogeny is surjective
with finite kernel and has reductive source and target. The condition
on the kernel of π concerns the original quotient, so the restriction
π_M can still have infinitesimal kernel.

## Discrepancies and proof changes

### Lemma 7.1, the two quotients on p. 27

The preimage in the construction of M is taken under
N → N/[K°,K°]. The final preimage in the printed proof instead uses
π and N/C. A preimage under π of a subgroup contains all of C, so it
cannot have finite intersection with C when C has positive dimension.

### Lemma 7.1, reducedness over imperfect fields

[Brion, Theorem 1.1 and Remark 3.3](https://arxiv.org/pdf/1503.06564#page=8)
give finite subgroup schemes and explain the smoothness issue. Passing
to the geometric reduction can lose the ground field of definition.

[`Supplement.Group`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/Group.lean) constructs a Hopf
algebra of a group G with two copies of the two-dimensional split torus
as charts. Take F = 𝔽₂(t), a = t, and K = G° = 𝔾ₘ². A representative r
of the other component acts by inversion on the first factor and
trivially on the second, with r² = (1,a). Thus N = G and C = K.
[`Supplement.Component`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/Component.lean) identifies
these subgroups and [`Supplement.Reductive`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/Reductive.lean)
proves reductivity.

A supplement meeting C in a finite group would itself be finite.
For q² = a the square of (x,y)r is (1,(qy)²). For every point of the
second chart in a fixed finite subgroup there is a common odd exponent
n with (qy)ⁿ = 1. Multiplying qⁿyⁿ − 1 by the indicator of that chart
gives an equation on the entire subgroup. Since qⁿ lies outside F,
an F-linear functional killing 1 and nonzero at qⁿ extracts an equation
forcing the second chart to be empty. This is
[finite_defined_le](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Supplement/FiniteSubgroups.lean#L63). The contradiction
uses the vanishing ideal of a reduced F-defined subgroup.

For the rational comparison results, it is sufficient that [K°,K°]
be Galois stable. [`Rationality.IdentityComponent`](../../AlgGroups/Structure/Rationality/IdentityComponent.lean)
and [`Rationality.DerivedSubgroup`](../../AlgGroups/Structure/Rationality/DerivedSubgroup.lean) additionally establish its
field of definition by descending the component and parametrising
words of arbitrary length in commutators.

### Lemma 7.1, construction over the ground field

[brion_stable](../../CompleteReducibility/Relative/Semisimplification/FiniteSupplement.lean#L44) gives a finite Galois-stable
subgroup meeting every geometric component of N. The proof passes
to the perfect closure. Over finite fields the Galois orbits of
finitely many representatives generate a finite subgroup. Over
infinite perfect fields [`Semisimplification.StableRepresentatives`](../../CompleteReducibility/Relative/Semisimplification/StableRepresentatives.lean)
uses a faithful representation and rational semisimplification. The
representation with reductive image has unipotent kernel. A stable
maximal torus in the identity component of the image reduces the
problem there to a finite extension of a torus. A norm argument with
Galois translates of coset representatives supplies the abelian step
in [`FiniteAction.Abelian`](../../AlgGroups/Structure/Disconnected/FiniteAction/Abelian.lean). The same step,
iterated along the centre, treats the nilpotent kernel.

For the stable maximal torus, let R be the connected reductive matrix
group in question. Work in the space of matrices X for which
gXg⁻¹ − X belongs to Lie(R) for every g in R. This space supplies
regular directions even when a root is divisible by the characteristic
in the character lattice. [`RegularMatrix.Direction`](../../AlgGroups/Structure/Tori/RegularMatrix/Direction.lean)
constructs one such direction by applying a function on characters
to the matrix entries of a torus. The function changes by a fixed
nonzero scalar under translation by each root. Curves in the family
of conjugates of torus-fixed matrices give every tangent direction.
[`RegularMatrix.RegularPoint`](../../AlgGroups/Structure/Tori/RegularMatrix/RegularPoint.lean) finds a rational
member with stabiliser containing a maximal torus at finite index.
[`RegularMatrix.StableTorus`](../../AlgGroups/Structure/Tori/RegularMatrix/StableTorus.lean) proves Galois
stability of that torus.

[`Rationality.StableSupplement`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/StableSupplement.lean) combines
the finite subgroup with [K°,K°]. The ideal J in
[GroundSupplement](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Supplement.lean#L29) presents the resulting
reduced geometric subgroup of G. The ground ideal L presents a
subgroup scheme of N with this same geometric point set. Over a
perfect field one descends the full vanishing ideal and obtains a
reductive group. In general
[`Rationality.FrobeniusDescent`](../../AlgGroups/Structure/Rationality/FrobeniusDescent.lean) descends the ideal
generated by sufficiently high Frobenius powers of the equations
inside N. The subgroup scheme can be non-smooth.
[`Rationality.SchemeKernel`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/SchemeKernel.lean) proves
finite-dimensionality of the geometric coordinate algebra of its
kernel under π. The word “isogeny” in the paper requires a reductive
source, so the scheme statement alone does not imply the printed
claim.

### Lemma 7.2, target on p. 27

The isogeny used in the proof has target N/C. The printed G/C can be
strictly larger, even when C is normal in G. Over an algebraically
closed field of characteristic zero, take G = SL₂ × SL₂ and diagonal
K = SL₂. Here C is the product of the centres, N = KC and G/C is
PGL₂ × PGL₂. A cocharacter nontrivial on just the first factor gives
a proper parabolic there and the full group on the second factor.
No cocharacter of diagonal π(M) gives this pair. The formalisation
uses N/C throughout, which agrees with the application when G = N.

### Lemma 7.2, lift in the proof on p. 27

The argument identifying the tori as one-dimensional excludes the
trivial cocharacter. [`Isogeny.RationalLift`](../../AlgGroups/Structure/Isogeny/RationalLift.lean) handles
all cocharacters uniformly. First lift a positive multiple geometrically.
Galois stability of the connected component identifies the conjugate
lifts. The two pullbacks to the tensor square commute by centralisation
of the scheme kernel. The coefficient argument in
[`Isogeny.CommutingDescent`](../../AlgGroups/Structure/Isogeny/CommutingDescent.lean) deals with purely inseparable
descent.

### Lemma 7.3, reduction to H inside M on p. 27

For a cocharacter of G, containment of H in its parabolic does not in
general imply containment of HC. For instance take G = C equal to a
one-dimensional torus extended by an involution acting by inversion,
H trivial and a nonzero torus cocharacter. Its parabolic omits the
involution. The same issue arises for the Levi. The proof in
[`Isogeny.TorusKernel`](../../AlgGroups/Structure/Isogeny/TorusKernel.lean) compares the cocharacter
with a lift from M through a difference in C°. The normal torus C°
centralises G°. This gives the required unipotent conjugacy test for H
itself.

### Theorem 7.4, dependence on Lemma 7.1 on p. 28

[`Morphisms.RationalComparison`](../../CompleteReducibility/Relative/Morphisms/RationalComparison.lean) and
[`Rationality.Normaliser`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Normaliser.lean) only require the
geometric supplement of Lemma 3.1 with Galois-stable identity
component. This avoids any assumption that a reduced F-defined
supplement exists. Theorems 7.4 and 7.7 retain their statements over
arbitrary fields.

### Theorem 7.9, projected orbit on p. 30

Theorem 7.7 uses the full group Q(F), while (2) uses π(K(F)).
The groups can differ. [`Rationality.OrbitFibre`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean) proves
the extra comparison by testing a rational semisimplification and
lifting specialisations of the projected orbit. The latter argument
also proves the inverse-image assertion directly.

### Theorem 7.9, domain of the quotient on p. 31

The first line of the proof on this page refers to subsets of N.
For a tuple of length n the quotient map is πⁿ from Nⁿ to Qⁿ.
[The fibre proof](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean) uses this map coordinate by coordinate.

### Theorem 7.9, fibre translations on p. 31

Translation by a geometric point of C need not be an F-variety
automorphism. The proof of (4) applies Theorem 7.7 at each point of
the fibre, using equality of the corresponding full Q(F)-orbits.

## Corollary 7.8

H need not normalise K°. For separable ascent the proof follows the
strategy of [Bate, Herpel, Martin and Röhrle, Theorem 5.7](https://arxiv.org/pdf/1411.7849#page=15).
A generic tuple is used to find an obstruction to relative complete
reducibility. The descent and ascent arguments use the F-defined
centraliser C_K(H) and an optimal parabolic invariant under Galois.
The argument in [`Descent.InvariantParabolic`](../../CompleteReducibility/Relative/Descent/InvariantParabolic.lean) uses
the geometry of the connected actor and the lattice calculation in
[`Kempf.GaloisOptimum`](../../AlgGroups/Structure/Kempf/GaloisOptimum.lean). A common
algebraic closure of F and the separable algebraic extension E is used,
with the change of coordinates made explicit.

For (2), a cocharacter defining the torus centraliser descends to the
separable closure. The centralisers that occur in the change of actor
are defined over F by [`Rationality.TorusCentraliser`](../../AlgGroups/Structure/Rationality/TorusCentraliser.lean).
The split case over the separable closure and both applications of
(1) then give the assertion over F.
