# Boundary cases of Example 3.10

These checks address items 1, 2 and 5 of the
[example guide](diagonal-example.md#discrepancies-and-interpretations).
All declarations are in
`AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal.Boundary`.
The group statements use the connected classical groups over an
algebraically closed field.

## 1. Small orthogonal groups

[`special_orthogonal_line`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Odd.lean#L26) proves that
SO₁ acts trivially on the regular quadratic line. On the hyperbolic
plane with form xy, [`special_orthogonal_plane`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Hyperbolic.lean#L77)
identifies SO₂ with the maps (x,y) ↦ (tx,t⁻¹y). The other coset in the
full isometry group interchanges the null axes.

On the doubled space the two copies of SO₂ can act independently.
[`plane_centraliser_tori`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/BlockTori.lean#L81) places their
product in the connected centraliser of diagonal SO₂ in SO₄. Away from
characteristic two, the sign changes on the two individual planes give
distinct nonidentity involutions. Since kˣ has only one,
[`plane_centraliser_not_one_torus`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/BlockTori.lean#L89)
rules out the one-dimensional torus claimed in (1). In characteristic
two, [`plane_centraliser_not_unipotent`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/BlockTori.lean#L109)
uses a scaling with eigenvalue different from one to disprove the
unipotence claim in (2).

In characteristic two the diagonal SO₂ in SO₄ stabilises both the
diagonal plane and the sum of the second axes. They are nonzero,
distinct and totally isotropic by
[`two_null_planes`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Hyperbolic.lean#L106).
[`plane_diagonal_cr`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Orthogonal.lean#L76) proves that
this diagonal subgroup is completely reducible in SO₄. It is the
image of a cocharacter. These facts contradict the uniqueness and
failure of complete reducibility asserted in part (2) at this dimension.

## 2. Odd-dimensional orthogonal spaces in characteristic two

[`odd_double_singular`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Odd.lean#L44) starts with a regular
quadratic space of odd dimension. Its polar form is alternating and hence
has a nonzero radical vector r. Regularity implies Q(r) ≠ 0, yet (r,r)
has quadratic value zero in the orthogonal sum. It also lies in the
polar radical of that sum. No regular classical form can have both the
prescribed quadratic form and the prescribed bilinear form.

## 5. A reducible second module in part (3)

[`repeated_second`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Repeated.lean#L83) takes K = Sp₂,
W₁ its natural module and W₂ = W₁ ⊥ W₁, in characteristic different
from two. The second action is rational and nontrivial. Its dimension
is four, so W₂ cannot be isomorphic to W₁. A graph of slope i with
i² = −1 is a nonzero invariant totally isotropic subspace of W₂.

[`blockTorus_apply`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Torus.lean#L50) describes the identity
on W₁ and the reciprocal scalings on the two opposite null graphs in W₂.
[`repeated_obstruction`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Accuracy/Diagonal/Torus.lean#L98) places this torus
in the connected centraliser. Its cocharacter has a Levi containing the
diagonal K. If the associated parabolic were the whole ambient group,
the cocharacter would centralise Sp₆. Simplicity of its natural module
would force scalar action, contradicted by t = −1. Thus the subgroup
lies in a proper parabolic of Sp₆ and has nontrivial connected centraliser. The
hypotheses of [`SimpleAction.distinct`](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Diagonal/Reduction.lean#L58)
exclude this example by requiring the second module to be simple.
