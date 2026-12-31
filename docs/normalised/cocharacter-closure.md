# Cocharacter-closure in Section 7

The declarations below are in `AlgebraicGeometry.GroupScheme.Action`.
Use F for the ground field and k for its algebraic closure. For an
F-variety with an action defined over F, supply the action on the
geometric fibre X. The group has ground coordinate ring A and geometric
coordinate ring k ⊗[F] A. Take K to be the whole group for the
definitions in the paper, or the indicated subgroup for relative tests.

* [HasCocharacterLimit](../../AlgGroups/Structure/Dynamic/ActionLimits.lean#L21) means that the orbit
  morphism from the punctured line to X extends to the affine line with
  the stated value at zero. This applies even when X is nonaffine.
* [Definition 5](../../AlgGroups/Structure/Rationality/CocharacterClosure.lean),
  `HasCocharacterClosedOrbitOver F α K x`, tests every F-cocharacter
  of K admitting a limit at x. Each limit must belong to K(F) · x.
  The point x itself can be geometric.
* [Definition 6](../../AlgGroups/Structure/Rationality/CocharacterClosure.lean),
  `IsCocharacterClosedSetOver F α K S`, requires the limits at all
  points of S to lie in S. The same file proves closure under arbitrary
  unions and constructs the topology whose closed sets are these subsets.

The [orbit comparison](../../AlgGroups/Structure/Rationality/CocharacterTuples.lean)
`isCocharacterClosedSetOver_rationalOrbit_iff` proves the agreement
of the two definitions on K(F)-orbits by conjugating cocharacters.
For simultaneous conjugation, [powerPointsEquiv](../../AlgGroups/Foundations/CartesianPowers.lean#L46)
identifies points of the product scheme with tuples.
`isCocharacterClosedSetOver_conjPow_iff` and
`hasCocharacterClosedOrbitOver_conjPow_iff` identify the two tests with
the existing tuple predicate `IsCocharacterClosedOver` in
[Theorems 7.6 and 7.7](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean) and [Theorem 7.9](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean).
In 7.9(2) the subset is the projected orbit under π(K(F)), tested using
all rational cocharacters of the quotient.
