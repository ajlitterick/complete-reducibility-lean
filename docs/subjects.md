# Find a subject

Use the import in the middle column of each table. The last column links
to a standalone Lean file that imports only that subject. Below each table
are smaller imports for individual definitions and specialised imports
for additional results. Copy the full module name in either case.
[Import costs](modules.md#import-costs) are generated from the dependency
graph. For declaration names see the [browser](declarations.md) or
[main results](main-results.md).

## Algebraic groups

| I want to… | Import | Worked file |
|---|---|---|
| Evaluate a morphism on points, detect a Hopf quotient or change point conventions | [`AlgGroups.Points`](../AlgGroups/Points.lean) | [Factor an algebra-valued point](../examples/Examples/Points.lean) |
| Work with derivations, the bracket, the differential or the adjoint action | [`AlgGroups.LieAlgebras`](../AlgGroups/LieAlgebras.lean) | [Fixed vectors and tangent points](../examples/Examples/LieAlgebras.lean) |
| Form the dynamic subgroups P, L, U over a ring | [`AlgGroups.Cocharacters`](../AlgGroups/Cocharacters.lean) | [Intersect opposite parabolics](../examples/Examples/Cocharacters.lean) |
| Compare intrinsic and ambient parabolics or conjugate R-Levi subgroups | [`AlgGroups.Parabolics`](../AlgGroups/Parabolics.lean) | [Choose a conjugator in K](../examples/Examples/Parabolics.lean) |
| Find or conjugate maximal tori, compute centralisers or work with bundled closed subgroups | [`AlgGroups.Tori`](../AlgGroups/Tori.lean) | [A torus through a semisimple point](../examples/Examples/Tori.lean) |
| Work with abstract root systems, Dynkin types and good or torsion primes | [`AlgGroups.RootSystems`](../AlgGroups/RootSystems.lean) | [Read the prime tables](../examples/Examples/RootSystems.lean) |
| Construct the root datum of a connected reductive group and identify its Weyl group | [`AlgGroups.RootDatum`](../AlgGroups/RootDatum.lean) | [Lift a Weyl element](../examples/Examples/RootDatum.lean) |
| Work with isogenies, finite kernels, root spaces or lifts of cocharacter multiples | [`AlgGroups.Isogenies`](../AlgGroups/Isogenies.lean) | [From a finite point kernel to a finite scheme kernel](../examples/Examples/Isogenies.lean) |
| Form a quotient with specified kernel or descend a representation | [`AlgGroups.Quotients`](../AlgGroups/Quotients.lean) | [Identify the point quotient](../examples/Examples/Quotients.lean) |
| Work with GL, symplectic and orthogonal groups, forms and Dynkin types | [`AlgGroups.ClassicalGroups`](../AlgGroups/ClassicalGroups.lean) | [Reductivity of SO from a radical test](../examples/Examples/ClassicalGroups.lean) |

For definitions alone try `AlgGroups.Foundations.Basic` (points and
linear algebraic groups), `AlgGroups.Foundations.ReductiveGroup`,
`AlgGroups.Foundations.Morphisms.PointIsogeny` or
`AlgGroups.RootData.PrimeTables`. The abstract `RootData` directory
depends only on Mathlib and itself. The bridge to an actual group is in
`AlgGroups.Structure.RootDatum.RootDatumBridge`. Use
`AlgGroups.Foundations.ClassicalComparison` for the equivalence of the two
quadratic tests without the classification of classical groups.

For more specialised arguments the following are full module names.

| Subject | Direct import |
|---|---|
| Reductivity of reduced normal subgroups and conjugation of unipotent radicals | `AlgGroups.Structure.Radical.NormalSubgroups` |
| Factor a point of a dynamic parabolic over a field as a Levi factor times a unipotent factor | `AlgGroups.Structure.Dynamic.DynamicScheme` |
| Rational points of Zariski closures | `AlgGroups.Foundations.Hopf.Closure` |
| Behaviour of parabolic, Levi and unipotent subgroups under pushforward | `AlgGroups.Structure.Dynamic.Images` |
| Images and kernels of conjugate limit maps | `AlgGroups.Structure.Levi.ConjugateLimits` |
| Dynamics on affine products | `AlgGroups.Structure.Products.AffineProductDynamics` |
| Semidirect products and reductivity of extensions | `AlgGroups.Structure.Products.SemidirectHopf` |
| Reductivity of a fixed identity component under the regularity criterion | `AlgGroups.Structure.FixedPoints.FixedReductive` |
| Descent of conjugacy into a Levi | `AlgGroups.Structure.Rationality.DescentLevi` |
| Quotient of a reduced affine group of finite type by a closed normal subgroup of points over an algebraically closed field | `AlgGroups.Structure.Morphisms.Quotient.Existence` |
| Ground-field quotient with prescribed geometric kernel for a normal geometric image | `AlgGroups.Structure.Morphisms.Quotient.GroundExistence` |
| The integral model of split G₂ | `AlgGroups.Structure.G2.Integral` |

## Representations

| I want to… | Import | Worked file |
|---|---|---|
| Pull back a rational representation or recover a comodule | [`ReductiveReps.Rational`](../ReductiveReps/Rational.lean) | [Restriction and reconstruction](../examples/Examples/Rational.lean) |
| Use semisimplicity, equivariant projections, subquotients or averaging | [`ReductiveReps.Semisimplicity`](../ReductiveReps/Semisimplicity.lean) | [Project onto an invariant subspace](../examples/Examples/Semisimplicity.lean) |
| Decompose a module under a torus and evaluate a weight vector | [`ReductiveReps.Weights`](../ReductiveReps/Weights.lean) | [Internal direct sums and the dual](../examples/Examples/Weights.lean) |
| Use dominant weights, simple modules or Steinberg's tensor product theorem | [`ReductiveReps.HighestWeight`](../ReductiveReps/HighestWeight.lean) | [Realise a dominant weight](../examples/Examples/HighestWeight.lean) |

For just the matrix-coefficient definition use
`AlgGroups.Foundations.Rational.Basic`. This imports only Mathlib.
With this import alone, write `WithConv (A →ₐ[k] k)` for `GPoints k A`.
Use
`AlgGroups.Foundations.Rational.Pullback` for `IsRational.comp_pull`,
`AlgGroups.Foundations.Rational.Operations`
for duals and invariant subspaces, and `AlgGroups.Foundations.Rational.Comodule`
to recover a comodule from a finite-dimensional rational representation.
This last step uses an algebraically closed field k and a reduced coordinate
algebra A of finite type. The geometry layer uses these definitions too.

For weights alone, `ReductiveReps.Weights.Basic` provides `wt` and
`mem_wt`, with `mem_wt_iff_forall_torusPts` for the pointwise test.
The evaluation maps `torusPtChar` and `torusVal` come from
`AlgGroups.Foundations.Hopf.Characters`. Use
`AlgGroups.Structure.Tori.Characters` for evaluation on cocharacters
and, over an algebraically closed field, surjectivity of a nonzero
character on torus points. The proof of the weight space
decomposition is in `ReductiveReps.Weights.Decomposition`.

`ReductiveReps.ComoduleComparison` compares complete reducibility of a
comodule with semisimplicity on points for k algebraically closed and
A reduced of finite type. For Weyl's theorem in characteristic
zero use `ReductiveReps.CharZeroSemisimple` and search for
`hasComplements_of_charZero`.

`ReductiveReps.Intervals`, `ReductiveReps.Subquotients` and
`ReductiveReps.IntertwiningProjection` require no algebraic group.
Use Mathlib's `Representation`, `Subrepresentation` and
`Representation.IntertwiningMap` directly. The subquotient helpers
`subquotRep` and `compl_of_isSemisimple` are in `AlgebraicGeometry.GroupScheme`.
The second yields `LatticeIntervals.Compl X Y`. See
[Semisimplicity](../examples/Examples/Semisimplicity.lean) for the interval calculation.

To descend a representation along a surjective group homomorphism use
`point_quotient_representation` from
`AlgGroups.Foundations.RepresentationQuotient`. This imports only Mathlib.
For rationality of the result use `rational_quotient` from `AlgGroups.Quotients`.
Read the [kernel conditions](conventions.md#ideals-and-subgroups) first.

## Complete reducibility

| I want to… | Import | Worked file |
|---|---|---|
| Use G-complete reducibility, compare points and schemes or prove semisimplicity for GL | [`CompleteReducibility.Absolute`](../CompleteReducibility/Absolute.lean) | [Invariant complements and scheme irreducibility](../examples/Examples/Absolute.lean) |
| Vary the actor K, use relative irreducibility or find a unipotent conjugator | [`CompleteReducibility.Relative`](../CompleteReducibility/Relative.lean) | [Conjugate by a point of K](../examples/Examples/Relative.lean) |
| Test geometric subgroups with parabolics and Levi witnesses over F | [`CompleteReducibility.Rationality`](../CompleteReducibility/Rationality.lean) | [Find a rational partner](../examples/Examples/Rationality.lean) |
| Test separability, including in characteristic zero, or work with a reductive pair | [`CompleteReducibility.Separability`](../CompleteReducibility/Separability.lean) | [Transfer separability](../examples/Examples/Separability.lean) |

Start with `CompleteReducibility.GCR` or `CompleteReducibility.RelativeCR`
for the point definitions. `CompleteReducibility.MathlibBridge` is often
enough for GL. Use `CompleteReducibility.Closure` for `isGCR_iff_closure`
on abstract subgroups. `CompleteReducibility.SchemeCR` treats subgroup schemes.
The [conversion guide](conventions.md#complete-reducibility) explains
the hypotheses needed to switch. Use `CompleteReducibility.AffineClosedSubgroupCR`
if you prefer a bundled Hopf ideal.

For complete reducibility in characteristic zero import
[`CompleteReducibility.CharZeroCR`](../CompleteReducibility/CharZeroCR.lean).
Over an algebraically closed field, for G reductive and X a Zariski-closed
subgroup of G(k), [`isGCompletelyReducible_iff_isReductive_closureIdentity`](../CompleteReducibility/CharZeroCR.lean#L54)
says that X is G-completely reducible exactly when its identity component
is reductive.

The conjugacy test for a subgroup of algebra maps lives in
`CompleteReducibility.Relative.ConjugacyTest`. For rational **descent**
look at `CompleteReducibility.Relative.Rationality.Descent.Criterion`.
For absolute closed orbits use `CompleteReducibility.ClosedOrbits`.
The relative closed-orbit proof uses a substantial paper-specific argument,
so its entry point is still
[`Papers.OnRelativeCompleteReducibility.ClosedOrbits.ClosedOrbit`](../Papers/OnRelativeCompleteReducibility/ClosedOrbits/ClosedOrbit.lean).

## Boundaries and applications

A topic import is a starting point. For example, the root system topic does
not include every computation for each exceptional group. The general topics
avoid the integral G₂ model, the E₈ construction, form calculation and
exhaustive Levi enumeration,
and the files under [`ReductiveReps/SmallModules/`](../ReductiveReps/SmallModules/)
and [`CompleteReducibility/SerreRankBound/`](../CompleteReducibility/SerreRankBound/).
For Levi types, use [LeviSubdiagrams](../AlgGroups/RootData/LeviSubdiagrams.lean)
for the Cartan submatrices, connected components and F₄ calculations.
[LeviSubsystems](../AlgGroups/RootData/LeviSubsystems.lean) also checks all
256 subsets of E₈ nodes to list the types of nonempty subsets with every
component of rank at least three.
Some general results do use small exceptional root tables. The root imports
are for readers who want a whole library.

The [first paper guide](on-relative-complete-reducibility.md) and
[normalised subgroups guide](relative-complete-reducibility-and-normalised-subgroups.md)
list applications by number, with links to qualifications and examples.
Read the [limitations](../README.md#limitations) and
[external hypotheses](conventions.md#external-hypotheses) before treating
a cited result as unconditional.
