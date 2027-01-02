# complete-reducibility-lean

A Lean 4 library for working with affine group schemes, reductive groups,
their representations and complete reducibility. The general theory can
be used independently of the [two paper formalisations](#paper-formalisations).

**[Start a project](docs/getting-started.md)** · [Find a subject](docs/subjects.md) ·
[Translate between models](docs/conventions.md) · [Worked examples](examples/README.md) ·
[Search declarations](docs/declarations.md) · [Upgrade notes](docs/upgrading.md)

## First import

From a Git checkout of a published revision, `python3 scripts/start_project.py ../groupStudy`
creates a small project pinned to that revision. Add `--topic Tori`
or `--topic Relative` to start from a worked example. For a source
archive use `--path`. The guide also shows how to write the three files
yourself.

Use the [pinned Lean and Mathlib setup](docs/getting-started.md) for **v4.37.1**.
In a project with this dependency, a first file might say

```lean
import AlgGroups.Points

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

universe u

-- A morphism of affine groups is recovered from the map on coordinates.
example {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    [HopfAlgebra k A] [HopfAlgebra k B] (φ : Spec[k] A ⟶ Spec[k] B) [IsMonHom φ] :
    ofBialgHom (comorph φ) = φ := by
  simp
```

To find a name before building, run `python3 scripts/find_import.py IsRational`
in the checkout. See [source lookup](docs/declarations.md#find-an-import-without-building)
for other searches. Build just the points topic with `lake build AlgGroups.Points`. For other
tasks try `AlgGroups.Parabolics`, `ReductiveReps.Weights` or
`CompleteReducibility.Relative`. The [import table](docs/modules.md#import-costs)
counts how much project code each topic pulls in. All four original library
imports remain available. The largest ones include expensive special calculations.

The [main results](docs/main-results.md), [scope and assumptions](#limitations)
and [paper guides](#paper-formalisations) distinguish proved theorems from
results with explicit external hypotheses. The audit checks every project
declaration against `propext`, `Classical.choice` and `Quot.sound`.
The code was written by AI agents (Claude, Gemini and Codex) under the
direction of Alastair Litterick. Lean checks every statement. The proofs
have not all been read by a human.

## Paper formalisations

- [*On relative complete reducibility*](docs/on-relative-complete-reducibility.md)
  (Attenborough, Bate, Gruchot, Litterick and Röhrle, *Q. J. Math.* **71**, 2020).
  The guide links the numbered results, examples and qualifications to Lean.

```lean
import Papers.OnRelativeCompleteReducibility
```

For this paper alone and its prerequisites, run `lake build Papers.OnRelativeCompleteReducibility`.

- [*Relative complete reducibility and normalized subgroups*](docs/relative-complete-reducibility-and-normalised-subgroups.md)
  (Gruchot, Litterick and Röhrle, *Forum of Mathematics, Sigma* **8**, 2020).
  The guide explains the normaliser quotient, [corrections and scope](docs/normalised/discrepancies.md)
  and the [exceptional-factor inputs](docs/relative-complete-reducibility-and-normalised-subgroups.md#exceptional-factor-inputs)
  to four results.

```lean
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups
```

For this paper and its prerequisites, run
`lake build Papers.RelativeCompleteReducibilityAndNormalisedSubgroups`.

## Building

```bash
lake exe cache get AlgGroups ReductiveReps CompleteReducibility Papers
lake build
```

The first command fetches the Mathlib files needed for the four roots.
The second builds all four libraries. To work on one topic you can name
that topic in both commands, for example `lake exe cache get AlgGroups.Tori`
and `lake build AlgGroups.Tori`.

Use the committed `lean-toolchain` and `lake-manifest.json`. For a local
checkout the [downstream tests](examples/README.md) and
[declaration browser](docs/declarations.md) are optional.
For a separate project see the [installation guide](docs/getting-started.md).

## Layout and rules

The four Lake libraries are organised in layers. A layer may import its
own modules and permitted earlier layers in this table. The first three
libraries are independent of `Papers`.
Importing the root `CompleteReducibility` also brings in all of `AlgGroups`.

| Layer | Contents |
|---|---|
| `AlgGroups.LinearAlgebra` | linear algebra used by the other layers (imports Mathlib only) |
| `AlgGroups.Foundations` | group schemes over a base, base change, closed subgroup schemes, actions, `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, diagonalisable groups, comodules, the tangent group, identity component, dimension, `IsReductive`, `GL_n` reductive |
| `AlgGroups.RootData` | Dynkin types and prime tables, root subsets of a root datum, classification of finite Cartan matrices (imports Mathlib only) |
| `AlgGroups.Structure` | Structure of reductive groups, including dynamic subgroups `P_λ`, `L_λ` and `U_λ`, R-parabolics and R-Levi subgroups |
| `ReductiveReps` | Representations, invariant forms, Clifford theory, tensor products, highest weights and Steinberg's tensor product theorem. For simply connected groups of simple type and rank at least two in odd characteristic `p`, `SmallModules` proves semisimplicity below dimension `2p`. |
| `CompleteReducibility` | Absolute, relative and scheme-theoretic versions, optimal cocharacters, centralisers, reductive pairs and closed orbits. The rank results in `SerreRankBound` cover connected reductive subgroups of classical groups and images of `SL₂` in simply connected groups of type `F₄`, `E₆`, `E₇` and `E₈`. |
| `Papers` | Paper-specific proofs, examples and checks, grouped by title. Each paper has its own import and theorem index. |

Some conventions apply across the libraries.

- Most group scheme declarations live in `AlgebraicGeometry.GroupScheme`.
  Open `AlgebraicGeometry` as well for `IsLinearAlgebraicGroup` and
  `IsAlgebraicGroup`. Module names need not match namespaces. For example
  `SimpleDynkinType` belongs to `AlgebraicGeometry.GroupScheme`.
- Results quoted from the literature are **never** introduced with `axiom`. State them as named
  propositions next to their use (e.g. `TupleQuotientMapFinite`) and take them as hypotheses,
  so that every theorem shows which cited facts it depends on. Put all the conditions of the source (connected, reductive,
  reduced, the characteristic) inside the proposition, as in `KempfOptimalOfInvariantForm`. A theorem that assumes a false statement
  for every group is vacuous, and the axiom check cannot see this.
- CI checks the layers, the generated module list, documentation links,
  all four libraries and the downstream examples. See
  [local verification](docs/upgrading.md#verification) for the commands.

## Conventions

A group scheme is `G : Over S` with `[GrpObj G]`. An affine group scheme over a commutative ring
`R` is `Spec[R] A` (notation for `(Spec ↧A).asOver (Spec ↧R)`) for a commutative Hopf algebra `A`. `Points G T` is the group
of morphisms `T ⟶ G`, and `baseSpec R` is `Spec R` over itself, so `Points G (baseSpec R)` is
`G(R)`. A cocharacter is a homomorphism `𝔾ₘ ⟶ G` over `R`.

The [conversion guide](docs/conventions.md) covers coordinate Hopf algebras,
bundled subgroups, Lie algebras and the different point conventions. For
Cartan type D this library uses Bourbaki numbering. The comparison with
Mathlib v4.37.1 is `CartanMatrix.D_eq_submatrix_rev` for `CartanMatrix.DBourbaki`.

## Modules and main results

- [docs/main-results.md](docs/main-results.md): the main theorems, with the names of their declarations.
- [docs/modules.md](docs/modules.md): every module, one line each (generated).
- [docs/module-notes.md](docs/module-notes.md): longer notes on many of the modules.

In outline, over an algebraically closed field unless stated:

- **Structure theory:** conjugacy of Borel subgroups and of maximal tori, roots and root subgroups, the
  homomorphisms `SL₂ → G`, Levi subgroups and the Weyl group, and a Mathlib `RootDatum` for every connected
  reductive group.
- **Split G₂:** `import AlgGroups.Structure.G2.Integral` for the seven-dimensional form
  model over commutative rings, its smoothness, big cell and orders over finite local rings.
  See the [theorem guide](docs/main-results.md#the-integral-model-of-split-g2).
- **Root systems and primes:** the classification of finite Cartan matrices, Herpel's lemma, and Steinberg's
  theorem on torsion primes.
- **Dynamic subgroups:** `P_λ`, `L_λ`, `U_λ` as subgroup schemes over any commutative ring, conjugacy of
  R-Levi subgroups, and Lemma 6.2 of Bate–Martin–Röhrle.
- **Complete reducibility.** The library treats both ordinary and relative
  complete reducibility, for subgroups of points and for subgroup schemes.
  Over any field `k`, a subgroup `H ≤ GL_n(k)` is completely reducible
  using `k`-cocharacters exactly when `kⁿ` is semisimple as an `H`-module.

## Definitions that involve a choice

- A *Levi subgroup* is a subgroup `L_G(λ)` for a cocharacter `λ` of `G` (`IsLeviIdeal`).
- A *parabolic subgroup* of `W` is a subgroup generated by the reflections in a subset of the simple
  roots for some choice of positive roots. Equivalently it is the stabiliser in `W` of an element
  of `Y(T)`.
- `IsReductive K G`: `G` is affine and smooth over the field `K`, and every smooth connected normal
  unipotent closed subgroup scheme of `G` over the algebraic closure is trivial. `G` is not
  required to be connected, as in Bate–Martin–Röhrle.
- `IsUnipotent K G`: `G` embeds as a closed subgroup scheme in the upper unitriangular matrices.
- Relative `G`-irreducibility: Definition 2.1 of *On relative complete reducibility* says
  "`H` is not contained in any subgroup `P_λ` with `λ ∈ Y(K)`". Read literally this never holds,
  since `λ = 0` gives `P_λ = G` (`not_forall_notLE_dynamicParabolic_cocharacter`). The library
  formalises the intended condition, `H ≤ P_λ` implies `P_λ = G`.

## Limitations

- **Normalised subgroups.** The general positive characteristic statements
  in 4.2(2), 4.3(1), 4.4 and 4.11 have explicit
  [exceptional-factor hypotheses](docs/relative-complete-reducibility-and-normalised-subgroups.md#exceptional-factor-inputs).
  The [statement checks](docs/normalised/discrepancies.md) explain
  separately which printed claims require corrections.
- **Structure theory is partial.** Most results concern connected groups
  over algebraically closed fields. The Bruhat decomposition is proved on `k`-points as `G(k) = B N_G(T) B` (`exists_bruhat`), without uniqueness
  of the double coset. There are no exact structure constants in the commutator formula. The existence theorem and the
  isomorphism theorem are proved for simply connected simple groups only (`simplyConnectedGroupExists`, `isomorphismTheoremSC`), not
  for groups with an arbitrary root datum. `IsReductive` is verified directly only for the classical groups, subgroups of them, and `E₈`.
- **Geometric invariant theory.** `kempfOptimal_of_form` proves optimality
  for nonzero unstable Lie algebra vectors of a connected reductive group,
  with length from an invariant positive definite integral form.
  Richardson's closed-orbit criterion for tuples (`gcrIffClosedOrbitTuples`)
  is proved. The finite closed-orbit intersection results in
  [Tuples](CompleteReducibility/Tuples.lean) take three extra hypotheses.
  They use `TupleQuotientMapFinite` (Martin, with the positive characteristic
  argument by Cotner), `ClosedOrbitsSeparatedByInvariants` and the dimension
  equality below. Invariants are functions fixed by `G(k)`.
- **Reductive pairs.** [`UnipotentFixedDimEqLieFixed`](CompleteReducibility/ReductivePair.lean#L209)
  compares dimensions of a reduced fixed subgroup and a Lie fixed space
  in a unipotent radical. It can fail in characteristic two.
  [`isGCompletelyReducible_of_isReductivePair`](CompleteReducibility/ReductivePair.lean#L477)
  also requires this equality. Check the hypotheses even where a name
  suggests an unconditional result.
- **Lang maps.** [Frobenius](AlgGroups/Structure/FixedPoints/Frobenius.lean)
  assumes the required surjectivity of the Lang map. The general
  `frobeniusEndo` requires `r^p = r` for every base element. The formulas
  for entrywise `p^m` powers on `GL` and `SL` points and the corresponding
  scheme morphism for `GL` work over a commutative ring of prime characteristic `p`.
- **Lie algebras are on point derivations.** The bracket, `p`-power map and `Ad` live on
  `PointDerivation k A`; `Ad` agrees with `TangentGroup.adjoint` under `affineTangentGroupEquiv`
  (`affineTangentGroupEquiv_Ad`), but the bracket is not transported to `TangentGroup`.
- **The prime tables in `AlgGroups.RootData.PrimeTables` are definitions by cases.** They agree with the definition by highest
  roots for canonical types (`isBadPrime_iff_exists_dvd_highestRootCoeff`), but give literal entries for degenerate
  ranks such as `B_1`.
- **Global instances.** `AlgGroups.Foundations.Hopf.AlgebraPoints` supplies
  `convGroupGen` at low priority for algebra-valued points. The
  [instance notes](docs/upgrading.md#instances) describe this and other
  interactions with Mathlib.

## Licence

Released under the Apache License 2.0 (see `LICENSE`), the licence used by Lean and Mathlib.
