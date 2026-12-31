# Ground models in Section 7

[GroundNormaliser.exists_of_defined](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/GroundQuotient.lean#L32)
proves the assertion at the start of §7.1 that the quotient is defined
over the ground field. It applies to the hypotheses of Theorems 7.4,
7.7 and 7.9. Write F for the ground field and k for the algebraically
closed extension used for geometric points. The construction works over
imperfect F.

Assume G and K are reductive with the stated field of definition, and
that the geometric normaliser N and centraliser C of K° are defined
over F in the sense of `IsDefinedOver`. The theorem gives both ground
coordinate rings D of N and B of N/C, the inclusion and quotient
comorphisms on the geometric fibre, and the `GroundNormaliser` data.
It also proves that the geometric coordinate rings of N, N/C and the
scheme kernel are reduced. In particular, all the data used by
[Theorems 7.4 and 7.7](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/Comparison.lean) and
[Theorem 7.9](../../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Rationality/OrbitFibre.lean) exist when k is an algebraic closure.
The field of definition of H or of the tuple is immaterial.

## Proof

[The two subgroup models](../../AlgGroups/Structure/Rationality/GroundInclusion.lean) come from
their vanishing ideals. Faithful scalar extension gives the inclusion
C → N over F. The proof then applies the following construction for a
normal subgroup.

1. Take [the geometric quotient](../../AlgGroups/Structure/Morphisms/Quotient/Existence.lean), whose kernel
   ideal is the full vanishing ideal of the subgroup. Its coordinate
   functions are invariant under left multiplication by the subgroup.
2. Express left invariance as a
   [kernel of a linear map](../../AlgGroups/Structure/Morphisms/Quotient/InvariantFunctions.lean). Flatness
   gives [descent of the invariant subspace](../../AlgGroups/Structure/Morphisms/Quotient/InvariantDescent.lean).
   Geometric reducedness lets us test the equations on pairs of
   geometric points. Normality gives right invariance as well.
3. Finitely many ground invariant functions suffice to span the
   [geometric generators](../../AlgGroups/Structure/Morphisms/Quotient/GroundGenerators.lean) after scalar
   extension. A finite-dimensional piece of the regular comodule
   contains those functions. Its [matrix coefficients](../../AlgGroups/Structure/Morphisms/Quotient/InvariantCoefficients.lean)
   generate an algebra containing them, and the subgroup acts trivially.
4. Take the [image over F](../../AlgGroups/Structure/Morphisms/Quotient/GroundImage.lean). Its geometric
   coordinate algebra contains the geometric quotient coordinates.
   Hence the new kernel ideal contains the original kernel ideal.
   Triviality on the subgroup gives the other inclusion. This
   [comparison](../../AlgGroups/Structure/Morphisms/Quotient/GroundExistence.lean) rules out any thickening of the
   kernel and supplies the required reducedness.
