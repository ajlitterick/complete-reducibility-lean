# Matrix counterexamples in §4

Gruchot, Litterick and Röhrle, [*Relative complete reducibility and normalized subgroups*](https://doi.org/10.1017/fms.2020.25), p. 16.
All fields below are algebraically closed. The numbered results live in
`AdjointExample` and `MatrixExample` under
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups`. The reusable
parameter and image constructions live in
`AlgebraicGeometry.GroupScheme.MatrixGroups`.

| Journal | Lean declaration |
| --- | --- |
| Remark 4.9 | [AdjointExample.remark_4_9](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/Remark.lean#L28) |
| Example 4.10 in even degree | [MatrixExample.example_4_10_even](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Example.lean#L35) |
| Example 4.10 in odd degree | [MatrixExample.example_4_10_odd](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Example.lean#L50) |
| Degree-two check | [MatrixExample.example_4_10_degree_two](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/DegreeTwo.lean#L23) |
| Diagonal scalar check | [MatrixExample.example_4_10_scalar](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/DiagonalScalar.lean#L24) |

Both examples use
[`isRelativelyGIrreducible_of_weight_test`](../../CompleteReducibility/Relative/DiagonalWeights.lean#L23)
in `AlgebraicGeometry.GroupScheme`. Having chosen a diagonal maximal
torus of the actor, one tests its cocharacters against all conjugates
of H by elements of the actor.

## Remark 4.9

The proof uses [Bate, Martin, Röhrle and Tange, Example 5.7](https://arxiv.org/pdf/0905.0065#page=21),
cited as [7] in the journal. BMRT’s H is the actor and BMRT’s K is the
subgroup being tested. In the notation of GLR take the following subgroups
of G = GL₆ in characteristic two.

* K consists of the matrices diag(t,A,t⁻¹,B), with A and B in SL₂.
* H consists of diag(Ad(C),Ad(D)) with C and D in SL₂.
* The normal subgroup of H is the first factor, obtained by setting D = 1.

In coordinates x,y,z for the trace-zero matrix with rows (x,y) and (z,x),
the adjoint action of the matrix with rows (a,b) and (c,d) has rows
(1,ac,bd), (0,a²,b²), (0,c²,d²). The chosen block embedding realises
BMRT’s action on the two row spaces since the standard module of SL₂
is self-dual. The proof works with [these matrices](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/Adjoint.lean)
and [their images](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/Reductive.lean) directly. The predicate
[`MatrixGroups.ConnectedReductive`](../../AlgGroups/Structure/MatrixGroup/ParameterImage.lean#L18) includes closedness of
the matrix subgroup, integrality of the coordinate ring of its closure
and reductivity of the associated group scheme.

[`MatrixGroups.Parameter`](../../AlgGroups/Structure/MatrixGroup/ReductiveParameters.lean#L14) records a connected
reductive group and a surjection from its group of points onto the
parameter group. Regular matrix entries
give a [morphism to GL](../../AlgGroups/Structure/MatrixGroup/ParameterMorphism.lean). The
[connected reductive image theorem](../../AlgGroups/Structure/Radical/ConnectedImage.lean) gives the
closed subgroup on points and reductivity of the group scheme defined
by its vanishing ideal. It is also used for the actors in [Example 3.10](diagonal-example.md).
The [identity component formulas](../../AlgGroups/Structure/Subgroups/IntegralComponent.lean) apply to
both matrix examples and the [accuracy checks](accuracy.md).

After conjugation into [the diagonal torus of K](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/Torus.lean),
a cocharacter has weights s,u,−u,−s,v,−v. Simultaneously conjugate H.
Testing its two elementary matrices on each summand forces u = v = 0
and both s ≥ 0 and −s ≥ 0, giving [relative irreducibility](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/Relative.lean).
For the first factor alone the weights 1,0,0,−1,0,0 give a parabolic that
contains this factor. The actor lies in the corresponding Levi, so the
unipotent conjugator in K would have to be trivial. The first factor
[does not lie in that Levi](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/First.lean). There is also a direct
[witness that H does not normalise K°](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/AdjointExample/ActorNormaliser.lean).
This proves the cited failure of Theorem 4.8(i) with both subgroups
connected reductive.

## Example 4.10

[Example410](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Counterexample.lean#L22) collects the conclusions.
Use the split quadratic form ∑ xᵢyᵢ in degree 2r and z² + ∑ xᵢyᵢ in degree
2r+1. The distinguished first vector is x₀ and its opposite is y₀ in
zero-based indexing. The actor is the connected special orthogonal
group, including the odd-dimensional case in characteristic two.

The stabiliser H of the distinguished line has no other proper nonzero
stable subspace. A nontrivial orthogonal cocharacter in degree at least
three has at least two coordinates above its minimum weight. The
[resulting flag](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Irreducible.lean) rules out containment in its
parabolic. The [entrywise radical criterion](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Normaliser.lean)
identifies Rᵤ(H) with the matrices equal to the identity except for
arbitrary off-diagonal entries in the first row. This nontrivial normal
subgroup contracts under the cocharacter of weights 1 and −1 on the two
chosen vectors and zero elsewhere. Its parabolic stabilises [the line
and its perpendicular](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Flag.lean). The radical therefore fails
relative complete reducibility.

[The shear](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Shear.lean) has first row all ones. Choose t in kˣ
with t⁻¹ ≠ t and evaluate the cocharacter at t. The conjugate sends the
opposite vector to a vector of quadratic value (t⁻¹−t)t⁻¹, which is
nonzero. This [diagonal witness](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Witness.lean) proves that
Rᵤ(H) does not normalise K°, so H does not normalise K° and Rᵤ(H) does
not centralise K°.

### Printed qualifications

The journal permits n = 2 in odd characteristic. In degree two the
isotropic line equals its perpendicular. The same cocharacter already
has H itself as parabolic, and the nonidentity shear in its radical
excludes containment of H in any corresponding Levi. Thus H fails
relative complete reducibility there. The Lean counterexamples use
the corrected range n ≥ 3. In degree one the split nonsingular form
has no isotropic line.

The final sentence only needs one diagonal witness. Reading it as a
claim about every nonidentity diagonal element is false, since in even
degree and odd characteristic the scalar −I lies in SO and commutes with
the shear. The [scalar check](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/DiagonalScalar.lean) evaluates the cocharacter
associated with a maximal totally isotropic summand at −1. The
[diagonal witness](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/MatrixExample/Witness.lean) uses a suitable t to establish
the failure of normalisation.
