# From group schemes to points and back

Start with the object in your goal. Here R is a commutative ring, k a field,
A and B commutative Hopf algebras and T a commutative R-algebra. Most group
declarations are in `AlgebraicGeometry.GroupScheme`. The file name tells
you the import, which can differ from the namespace. The
[first project](getting-started.md) shows the namespace and scope openings.
Use `_root_.IsReduced A` when you mean the ring property and
`AlgebraicGeometry.IsReduced X` for a scheme.

## Choose a presentation

| Mathematics | Lean expression | How to use it |
|---|---|---|
| Group scheme over S | `G : Over S`, `[GrpObj G]` | `G.left` is the total space and `G.hom` its structure morphism |
| Affine group | `Spec[R] A`, `[HopfAlgebra R A]` | The scheme over Spec R corresponding to A |
| T-points | `Points G (Spec[R] T)` | Morphisms over the base, with their group structure |
| Ground-ring points | `Points G (baseSpec R)` | `baseSpec R` is Spec R over itself |
| T-points in coordinates | `WithConv (A →ₐ[R] T)` | `x.ofConv` is the algebra map. Wrap a map with `WithConv.toConv` |
| Ground-field points in coordinates | `GPoints k A` | Abbreviation for `WithConv (A →ₐ[k] k)` |
| Closed subgroup scheme | `H : ClosedSubgroupScheme G` | `H.carrier`, `H.incl` and `H.pointsSubgroup` |
| Closed subgroup of an affine group over k | `H : AffineClosedSubgroup k A` | Bundled Hopf ideal with `H.ideal`, `H.toScheme`, `H.points` |
| Subgroup defined by equations | `I : Ideal A`, `[I.IsHopfIdeal R]` | Its coordinate algebra is `A ⧸ I` |
| Lie algebra at the identity | `PointDerivation R A` | Derivations into R at the counit |

In this library `IsAlgebraicGroup G` over a field means finite type.
`IsLinearAlgebraicGroup G` requires affine total space and a locally
finite type structure morphism. Both allow nonreduced groups.
`IsReductive k G` requires affineness, smoothness and the stated geometric
unipotent-radical condition. A reductive group can be disconnected.
Use `hG.isLinearAlgebraicGroup` locally. Many structure theorems also
require `[IsAlgClosed k]`, `[Algebra.FiniteType k A]` and `[IsDomain A]`.

## Morphisms and points

Take `φ : Spec[R] A ⟶ Spec[R] B` with `[IsMonHom φ]`. Its comorphism
`comorph φ : B →ₐc[R] A` goes backwards on functions. A bialgebra map
`f : B →ₐc[R] A` gives `ofBialgHom f`. Both round trips are simp lemmas.
For T-points, the two routes through the following table agree by
`affinePointsEquiv_pullOnPoints`.

| Starting group | Forward map | Target |
|---|---|---|
| `WithConv (A →ₐ[R] T)` | `pullOnPoints T f` | `WithConv (B →ₐ[R] T)` |
| `Points (Spec[R] A) (Spec[R] T)` | `homPoints (ofBialgHom f) (Spec[R] T)` | `Points (Spec[R] B) (Spec[R] T)` |

The vertical equivalence `affinePointsEquiv` sends an algebra map to a
scheme point. Use its `.symm` for the reverse direction. Supply
`(R := R) (A := A) (T := T)` if the target does not fix the types.
On subgroups use `Subgroup.map` with `.toMonoidHom`, or `Subgroup.comap`
for inverse image. Over k use `pointsPullHom_eq_pullOnPoints` or
`kPointsPullHom_eq_pullOnPoints` to change spellings. See
[Points.lean](../examples/Examples/Points.lean).

## Ideals and subgroups

For a Hopf ideal I, `ClosedSubgroupScheme.ofHopfIdeal R A I` is the
subgroup defined by I. The following three tests on x are equivalent.

* The corresponding scheme point belongs to its group of T-points.
* `KillsIdeal R A I x` holds, meaning that `x.ofConv` vanishes on I.
* x lies in the range of `quotientPull R T I`.

Use `affinePointsEquiv_mem_pointsSubgroup_iff` and `quotientPull_range`.
For k-points use `mem_killSubgroup_iff` or transport the entire subgroup
with `map_killSubgroup_affinePointsEquiv`. These conversions do not use
density. Inferring equations from their values on k-points does use
density. For example, `eq_of_forall_point` assumes a reduced finite type
algebra over an algebraically closed field.

For an abstract subgroup `J : Subgroup (GPoints k A)`, the Hopf ideal
`vanishingIdeal k A J` defines `zariskiClosure k A J`. The subgroup
of k-points in algebra-map coordinates is
`killSubgroup (k := k) (vanishingIdeal k A J)`.
Use `le_killSubgroup_vanishingIdeal` for the inclusion of J and
`killsIdeal_of_mem_killSubgroup_vanishingIdeal` to extend an equation
from J to that closure.

For nested subgroups over a field, if `I : Ideal A` and
`J : Ideal (A ⧸ I)` are Hopf ideals, the defining ideal of the smaller
subgroup in A is `J.comap (Ideal.Quotient.mk I)`. Lean can now infer
that this is a Hopf ideal with `isHopfIdeal_comap_mk`.

For the bundled presentation import `AlgGroups.Tori` and use
`AffineClosedSubgroup.of`. The order is subgroup containment, so
`H ≤ K` means `K.ideal ≤ H.ideal`. Use `le_iff_ideal_le` or
`toScheme_le_toScheme_iff` in that namespace.
`AffineClosedSubgroup.le_iff_points_le` assumes k algebraically closed,
A finite type and **H** reduced. Here `H.IsConnected` abbreviates the
domain condition on its coordinate ring. `g ∈ H` tests rational points.

A finite kernel on points and a finite scheme kernel are different
statements. [Isogenies.lean](../examples/Examples/Isogenies.lean) shows
the hypotheses for the passage between them. `IsIsogeny` includes
surjectivity on the chosen k-points. Use `h.surjective y` for a lift
and `h.finite_ker` for finiteness of the point kernel.
`IsCentralIsogenyOnPoints` also tests centrality there. Use
`h.isIsogeny` to forget centrality. For chosen maximal tori, `IsCentralIsogenyData`
includes simple connectedness of the source and bijectivity on the
corresponding root spaces. With this data,
[`exists_lift_cochar`](../AlgGroups/Structure/Isogeny/Cocharacters.lean#L452)
lifts a **positive multiple** of a cocharacter. The multiple can depend
on the cocharacter. `IsCentralStep` retains the root space conditions
without that simple connectedness assumption. Neither predicate has
a finite-kernel field. Supply finiteness of the point kernel separately
when the statement asks for it. A quotient morphism can carry a separate
`kerIdeal` equality, as in [Quotients.lean](../examples/Examples/Quotients.lean).

To factor a representation of an abstract group along a surjection,
`point_quotient_representation` needs triviality on the kernel.
For a morphism with comorphism `π : B →ₐc[k] A` use `rational_quotient`
to descend a finite-dimensional **rational** representation. Here k is
algebraically closed and A and B are reduced and of finite type. Besides
surjectivity on points and trivial action of the point kernel, supply
`kerIdeal π = vanishingIdeal k A (kPointsPullHom π).ker`. This records
the scheme kernel. The quotient example gets both kernel equalities
from `SmoothQuotient.exists_quotient`.

For the universal property of a scheme quotient, use
[`IsQuotient H π`](../AlgGroups/Foundations/Quotient.lean).
Here π is a morphism of schemes over the base. Supply flatness,
surjectivity, local finite presentation and the coset criterion on
points over **every** test scheme. The point surjectivity and kernel
equalities above do not by themselves supply this Lean structure.

## Tori and representations

A maximal torus is often given by `hT : IsMaxTorusIdeal k A I`. Its
coordinate algebra is `A ⧸ I`. In a proof, `have := hT.isHopfIdeal`
and `have := hT.isDomain` make the instances available for `hT.isTorus`.
If the statement itself names `CharLattice k I`, supply the Hopf ideal
instance in the binders. For `hs : IsSemisimplePoint s` and
`[IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]`,
`hs.exists_isMaxTorusIdeal` supplies a maximal torus through s.
The domain assumption matters even for reductive groups, which may
be disconnected here. See [Tori.lean](../examples/Examples/Tori.lean).

`CharLattice k I` writes the group-like elements of `A ⧸ I` additively.
`CocharLattice k I` is its dual over ℤ. These characters are defined
over k. For a nonsplit torus the geometric character lattice can be
larger. For a torus over an algebraically closed field use
`cocharLatticeOf_injective` and `exists_cocharLatticeOf_eq` from
[LeviTorus](../AlgGroups/Structure/Levi/LeviTorus.lean) to move between
cocharacters through the torus and elements of the dual.

With the point t fixed,
`torusPtChar I t ht` evaluates a character, written `Multiplicative.ofAdd χ`.
With the character χ fixed, `torusVal χ` is a monoid homomorphism on
`torusPts I`, the points killing I viewed as a submonoid. Use
`torusPtChar_cocharEval` to evaluate χ along a cocharacter and
`exists_torusPtChar_eq` for surjectivity onto units over an algebraically
closed field when χ is nonzero and the quotient represents a torus.

* A point representation has type `Representation k (GPoints k A) V`.
  `IsRational ρ` says that every matrix coefficient, evaluated by any
  linear functional, is given on points by an element of A.
* A comodule `C : Comodule k A V` has a coaction into `V ⊗[k] A` and a
  representation `C.rep`. For finite-dimensional V over an algebraically
  closed field, with A reduced and of finite type, use
  `hρ.exists_comodule` to obtain C with `C.rep = ρ`.
  `exists_comodule_of_isRational` accepts a particular basis.
* `wt I ρ χ` is a submodule. Use `mem_wt` with an algebra map,
  `mem_wt_iff_forall_torusPts` with a bundled point,
  `exists_wt_decomp` to split one and `hρ.isInternal_wt hT.isTorus`
  for Mathlib's `DirectSum.IsInternal`. For this direct sum take V
  finite-dimensional and rational, k algebraically closed, A of finite
  type, A and `A ⧸ I` domains, and a decidable equality on the character lattice. See
  [Weights.lean](../examples/Examples/Weights.lean) for a local classical choice.
* Highest weights require a base of the root datum. Use
  `hasSimple_iff_dominant` for existence and `exists_equiv_of_isHighest`
  for uniqueness up to equivariant linear equivalence for finite-dimensional
  simple rational representations. The latter theorem uses `NoSub` to
  exclude proper nonzero invariant subspaces. The highest-weight hypothesis
  supplies a nonzero weight space through `IsHighest.ne_bot`.

## Lie algebras

A `PointDerivation R A` is an R-linear map from A to R satisfying Leibniz
at the counit. Over a commutative ring, the bracket is on these
derivations and `affineTangentGroupEquiv R A` identifies the multiplicative
wrapper of their additive group with the tangent group. Over a **field** k,
`PointDerivation.map` gives the differential using the map on functions.
For Lie subalgebras, look for `PointDerivation.mapLieHom`. The identity
`affineTangentGroupEquiv_Ad` compares `Ad` with the tangent group action. This group
equivalence alone does not transport a Lie bracket. See
[LieAlgebras.lean](../examples/Examples/LieAlgebras.lean).

## Complete reducibility

The library uses the cocharacter formulation via R-parabolics and
R-Levi subgroups. The comparison with Serre’s original definition
using parabolic subgroups is outside the scope of
[`CompleteReducibility.GCR`](../CompleteReducibility/GCR.lean).

A cocharacter `c` defines `dynamicParabolic R A c`,
`dynamicLevi R A c` and `dynamicUnipotent R A c`. These are subgroups of
the ground-ring points. The corresponding subgroup schemes have names ending
in `Scheme`, for example `dynamicLeviScheme`. To pass to points use
`dynamicLeviScheme_pointsSubgroup`. The Levi is the intersection obtained
from c and `c.neg`. A relative test starts with a cocharacter of K
and uses its image `K.cocharacter R c` in G.

Over a field, `killsIdeal_parabolic_iff_mem` changes the test from
equations to scheme points. The same pattern works with `levi` and
`unipotent`. Use `exists_levi_mul_unipotent` for the factorisation
as algebra maps. See [Cocharacters](../examples/Examples/Cocharacters.lean).

| Input | Predicate or conversion |
|---|---|
| A subgroup H of scheme points | `IsGCompletelyReducible R A H` |
| A closed actor K and a subgroup H of scheme points | `IsRelativelyGCompletelyReducible R A K H` |
| A subgroup X of `GPoints k A` | `IsGCR X`. For the points killed by an ideal use `isGCR_killSubgroup_iff` |
| A closed subgroup scheme H | `ClosedSubgroupScheme.IsGCompletelyReducible R A H` and the relative version in the same namespace |
| A subgroup of invertible matrices | Map it with `(GL.ofMatrix k).toMonoidHom` and use `GL.isGCompletelyReducible_iff_isSemisimpleRepresentation` over any field |
| A subgroup of geometric points, tested over F | `IsGCompletelyReducibleOver F` or `IsRelativelyGCompletelyReducibleOver F K` applied to the subgroup |

The actor precedes the subgroup under test. Relative irreducibility means
that any such parabolic containing H is the whole group. The trivial
cocharacter always gives the whole group. Use
`isRelativelyGCompletelyReducible_top_iff` or
`isRelativelyGIrreducible_top_iff` for K = G. For schemes use the same
names prefixed by `ClosedSubgroupScheme.`. In both presentations
`h.isGCompletelyReducible` works on an absolute irreducibility proof.
For a reductive group over an algebraically closed field the relative
topic also provides `h.exists_unipotent_conjugator hG c hc` on
both absolute and relative complete reducibility proofs on points.

The specialised rank files also use `SerreRankBound.GCR X`. This unfolds
to the same formula as `IsGCR X` on algebra maps. Use `IsGCR` in new
work to keep the import small.

For an abstract J over an algebraically closed field with A of finite type,
`isGCR_iff_closure J` allows replacing J by the points of its Zariski
closure. See [Absolute](../examples/Examples/Absolute.lean).

The comparison with scheme-theoretic complete reducibility has extra
hypotheses. Over an algebraically closed field take H reduced and locally
of finite type. For absolute or relative complete reducibility
`h.pointsSubgroup` gives the implication from schemes to points.
The iff lemmas in [`CompleteReducibility.SchemeCR`](../CompleteReducibility/SchemeCR.lean)
also assume A of finite type. The complete reducibility comparisons require
`ClosedSubgroupScheme.DynamicParabolicsReduced`. Both topics include the
instance for reduced A. The irreducibility comparisons instead assume
`AlgebraicGeometry.IsReduced (Spec ↧A)`.

For `H : AffineClosedSubgroup k A`, `H.IsGCR` uses **points**.
`H.IsCRIn X` pulls X back along `H.incl`, so it tests the intersection
when X is not contained in `H.points`. For a relative test on algebra
maps over an algebraically closed field with reductive ambient group use
`actor_test`. The lemma `component_actor` takes a subgroup of
scheme points and lets you replace the actor by its **reduced** identity
component when k is algebraically closed and A has finite type.
See [Relative](../examples/Examples/Relative.lean) for a direct
application. Both lemmas are in
[`CompleteReducibility.Relative.ConjugacyTest`](../CompleteReducibility/Relative/ConjugacyTest.lean).

## Ground fields

Take `[Algebra F k]` and a Hopf algebra A₀ over F. In the predicates
ending in `Over`, H lies in the k-points of the group for
`k ⊗[F] A₀`. For the geometric interpretation one typically takes k
to be an algebraic closure of F. Test the parabolics defined over F
and ask for Levi witnesses defined over F. Compare this with applying
`IsGCompletelyReducible F A₀` directly to a subgroup of F-points.

The relative definitions take a closed subgroup scheme K over k.
They require no separate F-model of H or K. The condition `RationalIn F K c`
asks that the ambient cocharacter c descend to F and factor through K over k.

`CocharacterCriterionOver` and `RelativeCocharacterCriterionOver`
explicitly request rational cocharacters. Do not silently replace
definedness by such a witness. See
[`ParabolicOverSubfield`](../CompleteReducibility/ParabolicOverSubfield.lean)
for the absolute comparison and the
[descent criterion](../CompleteReducibility/Relative/Rationality/Descent/Criterion.lean)
for the relative hypotheses. The [rationality example](../examples/Examples/Rationality.lean)
keeps F and k distinct.

## External hypotheses

Check the full type with `#check @name`. Use Go to Definition on named
propositions. `#print axioms name` checks a different question. A
theorem proved from an explicit premise can pass the axiom audit even
when the premise still needs proof.

* Look for `TupleQuotientMapFinite` and
  `ClosedOrbitsSeparatedByInvariants` in arguments using finiteness and
  invariant functions. Look for surjectivity assumptions on Lang maps
  when working with Frobenius.
* For reductive pairs, [the transfer theorem](../CompleteReducibility/ReductivePair.lean#L477)
  needs `UnipotentFixedDimEqLieFixed`. This compares the dimension of the
  reduced fixed subgroup in a unipotent radical with that of the fixed
  subspace in its Lie algebra. It can fail in characteristic two.
* In the normalised subgroups paper the precise
  [exceptional-factor inputs](relative-complete-reducibility-and-normalised-subgroups.md#exceptional-factor-inputs)
  concern the residual rank bound in 4.2(2), 4.3(1) and 4.4, and the
  commuting product input in 4.11. These hypotheses remain explicit in
  the general positive-characteristic results.
* Consult the [normalised subgroup discrepancies](normalised/discrepancies.md)
  and [relative paper conventions](on-relative-complete-reducibility.md#conventions)
  for corrections, qualifications and the scope of individual claims.
  The [library limitations](../README.md#limitations) also cover the extent
  of classification, the Lie algebra interface and degenerate ranks.
