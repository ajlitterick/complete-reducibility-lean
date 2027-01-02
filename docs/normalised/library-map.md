# Where to find the proofs

The [article index](../relative-complete-reducibility-and-normalised-subgroups.md) follows the numbering in the journal.
For reuse, import the module containing the underlying construction or
criterion. The examples below trace four arguments across the library.

| Library | Subject | Typical results |
| --- | --- | --- |
| `AlgGroups` | Affine algebraic groups and their actions | [Finite supplements](../../AlgGroups/Structure/Disconnected/FiniteSupplements/Affine.lean), [lifting cocharacters](../../AlgGroups/Structure/Disconnected/CocharacterLifts.lean), [the quotient with its scheme kernel](../../AlgGroups/Structure/Morphisms/Quotient/NormaliserQuotient.lean) and [quotients over the ground field](../../AlgGroups/Structure/Morphisms/Quotient/GroundExistence.lean) |
| `ReductiveReps` | Rational representations of reductive groups | [Heights of operators](../../ReductiveReps/LowHeight/OperatorHeight.lean), [small-dimensional modules](../../ReductiveReps/SmallDimension/NaturalLabels.lean), [vector orbits](../../ReductiveReps/GIT/VectorOrbitCriterion.lean) and [matrix coefficients](../../ReductiveReps/Weights/LinearCoordinates.lean) |
| `CompleteReducibility` | Complete reducibility tests and comparison theorems | [Change of actor](../../CompleteReducibility/Relative/ConjugacyTest.lean), [transfer of rank bounds](../../CompleteReducibility/SerreRankBound/Transfer.lean), [commuting products](../../CompleteReducibility/CommutingReduction.lean) and [relative descent](../../CompleteReducibility/Relative/Descent/Conjugacy.lean) |
| `Papers.RelativeCompleteReducibilityAndNormalisedSubgroups` | The normaliser quotient comparison and its applications | [Theorems 1 and 3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Main.lean), [application to Clifford theory](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Applications/Clifford.lean), [the ground-field comparison](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean), [worked examples](diagonal-example.md) and [checks on statements and proofs](discrepancies.md) |

## Closed orbits of tuples

The [polynomial definition of orbit closure](../../AlgGroups/Structure/Kempf/DisconnectedOrbitBoundary.lean),
[translation on a fibre](../../AlgGroups/Structure/GIT/TupleOrbits/Translation.lean) and the
[description on scheme points](../../AlgGroups/Structure/GIT/TupleOrbits/Zariski.lean)
belong to `AlgGroups`. The [quotient presentation](../../AlgGroups/Structure/GIT/TupleOrbits/Presentation.lean)
identifies both the points and cocharacters of a closed acting subgroup.
These constructions use no complete reducibility hypothesis.

The [Hilbert–Mumford argument for tuples](../../ReductiveReps/GIT/TupleOrbits/HilbertMumford.lean)
uses rational representations to detect a limit outside the orbit.
It and [descent through a finite kernel](../../ReductiveReps/GIT/TupleOrbits/QuotientDescent.lean) are in
`ReductiveReps.GIT`. The [absolute criterion](../../CompleteReducibility/ClosedOrbits.lean)
relates this geometry to complete reducibility. The [four-way comparison](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/ClosedOrbits/Comparison.lean)
in Theorem 4.12 concerns the particular quotient N/C.

## Semisimplicity

The pairing with the positive coroot sum belongs to the root and weight
theory. The [operator height argument](../../ReductiveReps/LowHeight/OperatorHeight.lean) and
[exterior power bounds](../../ReductiveReps/SmallDimension/ExteriorHeight.lean) are representation theory.
The [forward low-height implication](../../CompleteReducibility/Semisimplicity/SerreForward.lean), its
[converse](../../CompleteReducibility/Semisimplicity/SerreConverse.lean) and the [small-dimension criterion](../../CompleteReducibility/Semisimplicity/SmallDimension.lean)
relate semisimplicity to complete reducibility. They can be used without
choosing a normaliser quotient.

The [application in 4.3](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Semisimplicity/Action.lean) takes the image of H in Q = N/C
and checks exactly which component index is needed. The
[examples](accuracy.md) and the [nondegenerate converse example](nondegenerate-counterexample.md)
explain why the paper needs qualifications.

## Separability and Lie algebras

The [definitions of separability and reductive pairs](../../AlgGroups/Structure/Lie/Separability/Basic.lean)
and [Lemma 5.6](../../AlgGroups/Structure/Lie/Separability/ReductivePair.lean) concern fixed vectors, centralisers and
splittings of Lie algebras. They are in `AlgGroups`.
[Destabilisation of a basis](../../ReductiveReps/Lie/BasisDestabilisation.lean) and
[conjugation into a Levi by a fixed lift](../../ReductiveReps/Lie/LeviConjugator.lean)
use the adjoint representation and belong in `ReductiveReps.Lie`. The
[relative criterion for Lie subalgebras](../../CompleteReducibility/Lie/RelativeCriterion.lean) and the
[adjoint closed-orbit criterion](../../CompleteReducibility/Lie/AdjointClosedOrbit.lean) are in
`CompleteReducibility.Lie`. The [specialisation to N/C](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/NormaliserQuotient.lean)
and [the connected-component formulas](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/LieAlgebras/IdentityComponents.lean) are part of
the paper.

## Ground fields

The [action of a cocharacter on a variety](../../AlgGroups/Structure/Dynamic/ActionLimits.lean),
[cocharacter closure](../../AlgGroups/Structure/Rationality/CocharacterClosure.lean) and its
[interpretation for tuples](../../AlgGroups/Structure/Rationality/CocharacterTuples.lean) work independently of
complete reducibility. These imports are enough for Definitions 5 and 6.
[Intermediate fields](../../AlgGroups/Structure/Rationality/IntermediateField.lean), [rational torus lattices](../../AlgGroups/Structure/Rationality/Apartment.lean)
and [lifting through quotients](../../AlgGroups/Structure/Morphisms/Quotient/RationalLift.lean) are treated in
`AlgGroups`. The [linear representation detecting parabolics](../../ReductiveReps/GIT/ParabolicDetector.lean)
belongs to `ReductiveReps.GIT`.
The [rational relative criterion](../../CompleteReducibility/Relative/Rationality/Descent/Criterion.lean)
and the [split centraliser test](../../CompleteReducibility/Relative/Descent/SplitCentraliser.lean) belong to
`CompleteReducibility.Relative`. The [paper proof](rationality.md) combines
them with the normaliser quotient and deals separately with the
imperfect-field obstruction in Lemma 7.1.

## Existing imports

Two papers use the [relative parabolic and Levi definitions](../../AlgGroups/Structure/Dynamic/RelativeParabolics.lean).
They need only a closed subgroup supplying the cocharacters. The
[existence of minimal members](../../AlgGroups/Structure/Dynamic/MinimalRelative.lean)
uses the descending chain condition on closed subgroups. This gives the
[cocharacter with a prescribed torus centraliser](../../AlgGroups/Structure/Levi/TorusCentraliser.lean)
used in Remark 3.7 and Corollary 7.8. The
[opposite partner criterion](../../CompleteReducibility/Relative/Parabolics/LeviWitness.lean)
belongs to the theory of relative complete reducibility.

The [existence of generic tuples](../../AlgGroups/Structure/GIT/GenericTuple.lean)
and the [calculation of the image of a topologically generated subgroup](../../AlgGroups/Structure/GIT/GeneratedImage.lean)
are results on algebraic groups. Both apply before any choice of reductive
actor. The [irreducibility of a maximal torus normaliser](../../CompleteReducibility/IrreducibleTorusNormaliser.lean)
uses the parabolic criterion. The [Weyl quotient example](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/WeylExample.lean)
in Remark 3.6 belongs with the paper.

Several constructions are used by both papers. For example,
[tuple limits](../../AlgGroups/Structure/GIT/TupleLimits.lean) and
[ground points](../../AlgGroups/Structure/Rationality/Points.lean) can now be
imported directly from `AlgGroups`. Existing paths in
`Papers.OnRelativeCompleteReducibility` import the shared modules. Its
[closed-orbit theorem](../../Papers/OnRelativeCompleteReducibility/ClosedOrbits/ClosedOrbit.lean)
and [rational generic-tuple criterion](../../Papers/OnRelativeCompleteReducibility/ClosedOrbits/Tuples/RationalCriterion.lean)
remain with that paper, as does the
[criterion using a minimal relative Levi image](../../Papers/OnRelativeCompleteReducibility/ClosedOrbits/Tuples/GeometricLeviImage.lean).
The [intrinsic weight filtration](../../AlgGroups/Structure/Classical/WeightFiltration.lean),
[scaling of paired spaces](../../AlgGroups/Structure/Classical/PairedScale.lean)
and [orthogonality of the weight cuts](../../AlgGroups/Structure/Classical/IsometricCuts.lean)
in the diagonal example are general facts about cocharacters. They are in
`AlgGroups`. The [diagonal example](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Actions.lean) imports the earlier
[classical action construction](../../Papers/OnRelativeCompleteReducibility/Classical/Groups.lean).
It uses the [test for an arbitrary classical form](../../Papers/OnRelativeCompleteReducibility/Classical/FlagTest.lean)
before the separate symplectic and orthogonal cases of Corollary 1.7.
