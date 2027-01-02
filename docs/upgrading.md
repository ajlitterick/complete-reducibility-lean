# Versions, imports and verification

## Reproducible versions

Pin the Git commit, `lean-toolchain` and `lake-manifest.json` together.
For the four-library version before the subject imports, the commit is
`c65a6c3cb0fed76d40b1ccddd60456c8b317e5e5`. Use its own scripts and
manifest to reproduce its checks. The transition from Lean v4.37.0-rc1
to v4.37.1 preceded these usability changes.

The current pin is Lean v4.37.1 and Mathlib v4.37.1. The release
procedure should record the resolved Mathlib commit and the Lean version
with each tag. Port on a separate branch. Update both pins and the
manifest, fetch the matching Mathlib cache and build the subjects, examples
and full library. A passing build alone does not check changes in conventions.
For example, type D in Mathlib v4.37.1 uses the reverse of Bourbaki's order.
This library retains `CartanMatrix.DBourbaki` and the comparison
`CartanMatrix.D_eq_submatrix_rev`.

## Migrating imports

The four library names, existing module paths and declaration names are
retained. A move changes where Go to Definition lands. For smaller closures
import the new home directly. A few examples follow.

| Previous entry | Smaller or more general entry |
|---|---|
| `AlgGroups.Structure.Dynamic.DynamicScheme` for algebra-valued points | `AlgGroups.Foundations.Hopf.AlgebraPoints` |
| `AlgGroups.Structure.Levi.LeviConjugacy` for `exists_levi_mul_unipotent` | `AlgGroups.Structure.Dynamic.DynamicScheme` |
| `AlgGroups.Structure.Radical.Basic` for `isHopfIdeal_comap_mk` | `AlgGroups.Foundations.IdentityComponent` |
| `AlgGroups.Structure.Lie.FixedUnipotent` for the basic closure lemmas | `AlgGroups.Foundations.Hopf.Closure` |
| `CompleteReducibility.NormalSubgroupCR` for `isGCompletelyReducible_map_iff_closure` | `CompleteReducibility.Closure` |
| `AlgGroups.Structure.Morphisms.QuotientRepresentation` for `point_quotient_representation` | `AlgGroups.Foundations.RepresentationQuotient` |
| `AlgGroups.Structure.Kempf.RationalRep` for matrix coefficients | `AlgGroups.Foundations.Rational.Basic` |
| `AlgGroups.Structure.Kempf.RationalPullback` | `AlgGroups.Foundations.Rational.Pullback` |
| `AlgGroups.Structure.Kempf.RationalOperations`, `RationalComodule` | `AlgGroups.Foundations.Rational.Operations`, `AlgGroups.Foundations.Rational.Comodule` |
| `AlgGroups.Structure.Levi.LeviTorus` for the lattices, `RootSubgroups.Coordinate` for evaluating characters | `AlgGroups.Foundations.Hopf.Characters` |
| `AlgGroups.Structure.RootSubgroups.Weyl` for character surjectivity | `AlgGroups.Structure.Tori.Characters` |
| `ReductiveReps.Weights.Rational` for weight spaces | `ReductiveReps.Weights.Basic` for the definition, `ReductiveReps.Weights.Decomposition` for the decomposition |
| `ReductiveReps.Weights.Subquotients` for the ordinary lattice and quotient API | `ReductiveReps.Subquotients` |
| `ReductiveReps.Weights.Linearise` for `exists_glHopf` | `ReductiveReps.Linearisation` |
| `ReductiveReps.Isomorphism.IsogenyData` | `AlgGroups.Structure.Isogeny.IsogenyData` |
| `CompleteReducibility.Separability.ConnectedCriterion` for `separable_charZero` | `AlgGroups.Structure.Lie.Separability.CharacteristicZero` |
| `CompleteReducibility.CharZeroSemisimple` | `ReductiveReps.CharZeroSemisimple` |
| `CompleteReducibility.SemidirectHopf`, `CompleteReducibility.DescentLevi` | `AlgGroups.Structure.Products.SemidirectHopf`, `AlgGroups.Structure.Rationality.DescentLevi` |
| `CompleteReducibility.Relative.Actors` for `actor_test` | `CompleteReducibility.Relative.ConjugacyTest` |
| The first paper's `Parabolics.IntrinsicParabolics` | `AlgGroups.Structure.Dynamic.IntrinsicParabolics` |
| The first paper's `Opposition.Basic` | `CompleteReducibility.Relative.Parabolics.Partners` |

### Incidental imports

Code using an unrelated name or instance supplied by an old dependency
can need an extra import. Prefer importing the module defining the
missing declaration. To restore the previous coverage, use the following
table. Apply it to imports reached transitively, including through
a module you restore.

| Previous route | Extra import if needed |
|---|---|
| `AlgGroups.Structure.Levi.LeviRootDatum` and its users, for `levi_components_rank_ge_three_E8` or `exists_levi_types_E8` | `AlgGroups.RootData.LeviSubsystems` |
| `CompleteReducibility.Relative.QuotientCriterion` or `CompleteReducibility.Lie.QuotientCriterion`, including users of `Relative.Actors` | `CompleteReducibility.NormalCentraliserCR` |
| `AlgGroups.Structure.GIT.VectorPolynomials`, `AlgGroups.Structure.Morphisms.QuotientRepresentation` or `AlgGroups.Structure.Morphisms.Quotient.{CyclicModule,EquivariantProjection,SchemeKernel}` | `AlgGroups.Structure.Kempf.RationalRep` |
| `AlgGroups.Structure.Morphisms.Quotient.RepresentationImage` or `ReductiveReps.UnipotentRadical` | `AlgGroups.Structure.Kempf.RationalComodule` |
| `AlgGroups.Structure.Morphisms.Quotient.{LineStabiliser,Existence,GroundExistence,NormaliserQuotient}` | Both `AlgGroups.Structure.Kempf.RationalComodule` and `AlgGroups.Structure.Kempf.RationalOperations` |
| `AlgGroups.RootData.ReflectionParabolic` and abstract root data using it | `Mathlib.RingTheory.Flat.TorsionFree` |
| `ReductiveReps.SL2.Family`, `ReductiveReps.Weights.Intervals` or `ReductiveReps.Weights.FourWeights` | `Mathlib.Tactic` |

Braces abbreviate several names. Write a separate `import` line for
each module and combine rows when more than one applies. For example,
to recover the full previous coverage of `CompleteReducibility.Relative.Actors`
or either quotient criterion, add `CompleteReducibility.NormalCentraliserCR`,
`Mathlib.Tactic` and `AlgGroups.RootData.LeviSubsystems`. Restoring a
`Kempf` import in the table also leaves out the two E₈ enumeration
theorems. Add `AlgGroups.RootData.LeviSubsystems` if you use them.

Smaller repairs often suffice. For `IsRational` after `CyclicModule`,
use `AlgGroups.Foundations.Rational.Basic`. For pointwise complete
reducibility after the Lie quotient criterion, add `CompleteReducibility.GCR`.
For `IsReductivePair` after either quotient criterion, use
`CompleteReducibility.Separability`.

The four full library imports retain their previous coverage.
The cuts let the cyclic module and projection files use Mathlib alone.
They keep the quotient criteria independent of unrelated representation
theory. The smaller tactics imports
also reduce the cost of starting with abstract weights or intervals.

The two E₈ enumeration theorems remain at their original import. The lighter
[LeviSubdiagrams](../AlgGroups/RootData/LeviSubdiagrams.lean) supplies the
other declarations from that file. In particular the isogeny, quotient
and highest weight imports no longer require the exhaustive enumeration.

## Instances

* Over a field, `isHopfIdeal_bot` now supplies the Hopf ideal instance
  for the zero ideal, at low priority. For example the full-group case
  of `isSeparableFor_of_charZero` no longer needs a local construction.
* `isHopfIdeal_comap_mk` is now a low-priority instance. A local
  registration is no longer necessary when pulling a Hopf ideal back
  along the quotient by a Hopf ideal. The lemma still takes both ideals
  explicitly when applied by name.
* Mathlib's convolution group instance currently asks for a bialgebra
  on the target. `convGroupGen` covers any commutative algebra, at low
  priority so Mathlib wins when both apply. Check both cases in
  [Points](../examples/Examples/Points.lean) after an upgrade.
* `ReductiveReps.Subquotients` adds modularity to the subrepresentation
  lattice and both well-founded orders in finite dimension. The
  [semisimplicity tests](../examples/Examples/Semisimplicity.lean)
  exercise these instances.
* `ReductiveReps.HighestWeight.PAdic` contains a finite-dimensionality
  instance for multiple tensor products. Check for overlap with
  `PiTensorProduct.finite` from `Mathlib.LinearAlgebra.PiTensorProduct.Finite`.
  Other upgrade checks include separatedness of group schemes, base
  change along field extensions and the Hopf ideal instance for kernels.
* The coordinate and scheme round trips `comorph_ofBialgHom` and
  `ofBialgHom_comorph` are simp lemmas for morphisms. Each removes two
  operations. Other conversions such as `pointsPullHom_eq_pullOnPoints`
  are explicit rewrites. Use `simp only` to select the former rules.

## Verification

From a clean checkout with the committed manifest run

```bash
python3 scripts/check_layers.py
python3 scripts/module_list.py --check
python3 scripts/check_docs.py
lake exe cache get AlgGroups ReductiveReps CompleteReducibility Papers
lake build
lake env lean scripts/AxiomAudit.lean
lake env python3 scripts/check_docs.py --lean
```

The named roots select the Mathlib files for a full build of this library.
For a cache of all of Mathlib, omit the four module names. The download
does not include compiled objects for this library.

Then run the [downstream examples and their audit](../examples/README.md).
On pull requests and manual CI runs a separate job also installs the
checkout as a Git dependency in a new directory. It builds the starter
without restoring the project's CI build cache.

The graph checks cover all four roots, layers and subject boundaries.
`python3 scripts/module_list.py` regenerates the inventory after module
changes. The documentation checker validates relative links, declaration
anchors and example imports offline. With `--lean` it compiles each distinct
Lean code block in its own process. External URLs need a separate check.

The axiom audit reads the compiled libraries, including private and
generated declarations. It checks stored proofs even when another import
supplies a proof of the same name. The only allowed axioms are
`propext`, `Classical.choice` and `Quot.sound`. Review changed signatures,
definition bodies and explicit premises separately.
