# complete-reducibility-lean

A Lean 4 / Mathlib library on affine group schemes, reductive groups
and complete reducibility. It treats `G`-complete reducibility in the work
of Serre and of Bate, Martin and Röhrle, and the relative version of
Bate, Martin, Röhrle and Tange.
The [paper guides](#paper-formalisations) cover *On relative complete
reducibility* and *Relative complete reducibility and normalized subgroups*.

- **Lean / Mathlib:** `v4.37.1` (see `lean-toolchain`, `lake-manifest.json`; ported from `v4.37.0-rc1` in December 2026).
  Mathlib `v4.37.1` lists the nodes of `CartanMatrix.D n` in the reverse of Bourbaki's order. This library keeps
  Bourbaki's order, which its tables follow, as `CartanMatrix.DBourbaki`, with `CartanMatrix.D_eq_submatrix_rev`
  relating the two.
- **Four libraries in one package:** `AlgGroups` (general theory of affine group schemes and algebraic groups),
  `ReductiveReps` (representation theory of reductive groups) and `CompleteReducibility` (general complete
  reducibility) form the base for `Papers`. The original three imports remain independent of `Papers`.
  Importing `CompleteReducibility` also imports all of `AlgGroups`.
- **Status:** the library builds with no errors and no `sorry`. The theorems in
  [docs/main-results.md](docs/main-results.md) depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Not done:** see "Limitations".

The code was written by AI agents (Claude, Gemini and Codex) under the direction of Alastair Litterick. Every
statement is checked by Lean; the proofs have not all been read by a human.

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
lake exe cache get   # fetch Mathlib's compiled files
lake build           # all four libraries
```

To use the library in another project, add it to that project's `lakefile.toml`, fixed at a tag or commit, and
use the same Lean and Mathlib versions:

```toml
[[require]]
name = "completeReducibility"
git = "https://github.com/ajlitterick/complete-reducibility-lean"
rev = "<tag or commit>"
```

Then:

```lean
import AlgGroups              -- or import CompleteReducibility, or individual modules

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj   -- needed for the group structure on points
```

## Layout and rules

The library is organised in layers (`AlgGroups`, then `ReductiveReps`, then `CompleteReducibility` and finally `Papers`). A module may import only from its own layer or lower ones
(`python3 scripts/check_layers.py` checks this):

| Layer | Contents |
|---|---|
| `AlgGroups.LinearAlgebra` | linear algebra used by the other layers (imports Mathlib only) |
| `AlgGroups.Foundations` | group schemes over a base, base change, closed subgroup schemes, actions, `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, diagonalisable groups, comodules, the tangent group, identity component, dimension, `IsReductive`, `GL_n` reductive |
| `AlgGroups.RootData` | Dynkin types and prime tables, root subsets of a root datum, classification of finite Cartan matrices (imports Mathlib only) |
| `AlgGroups.Structure` | everything else of the general theory; `Structure.Dynamic` holds the dynamic subgroups `P_λ`, `L_λ`, `U_λ`, R-parabolic and R-Levi subgroups |
| `ReductiveReps` | representation theory of reductive groups (mostly in the namespaces `Representation`, `ReductiveReps` and `AlgebraicGeometry.GroupScheme`); Serre's theorem on factors of semisimple tensor products, Clifford's theorem, isotypic components and invariant forms, commuting sets of operators, semisimple modules of connected reductive groups and their simple factors, semisimple tensor products for `SL₂` and its Frobenius kernels, weights of modules with invariant forms, highest weights and Steinberg's tensor product theorem, semisimplicity of modules of dimension less than `2p` in rank at least two (`SmallModules`) |
| `CompleteReducibility` | general complete reducibility: `G`-complete reducibility, relative and scheme-theoretic versions, comparisons with Mathlib, optimal cocharacters, reductivity of centralisers, reductive pairs, closed orbits of tuples; connected reductive subgroups of classical groups, and images of `SL₂` in exceptional groups, in characteristic larger than the rank (`SerreRankBound`) |
| `Papers` | Paper-specific proofs, examples and checks, grouped by title. Each paper has its own import and theorem index. |

Further rules:
- Declarations of `AlgGroups` and `CompleteReducibility` about group schemes live in the namespace `AlgebraicGeometry.GroupScheme` whatever
  the module, so moving a file between layers never renames a theorem. Results on linear algebra, matrices and root data use
  the namespace of their subject.
- Results quoted from the literature are **never** introduced with `axiom`. State them as named
  propositions next to their use (e.g. `TupleQuotientMapFinite`) and take them as hypotheses,
  so that every theorem shows which cited facts it depends on. Put all the conditions of the source (connected, reductive,
  reduced, the characteristic) inside the proposition, as in `KempfOptimalOfInvariantForm`. A theorem that assumes a false statement
  for every group is vacuous, and the axiom check cannot see this.
- `scripts/` holds checking tools. GitHub Actions runs all of them, and the build, on every push:
  `check_layers.py` (layers, and that every module is built), `module_list.py --check` (that `docs/modules.md` is up
  to date; run it without `--check` after adding a module) and `AxiomAudit.lean` (axioms).

The shared Lean project on the author's machine uses this library as a path dependency.

## Conventions

A group scheme is `G : Over S` with `[GrpObj G]`. An affine group scheme over a commutative ring
`R` is `Spec[R] A` (notation for `(Spec ↧A).asOver (Spec ↧R)`) for a commutative Hopf algebra `A`. `Points G T` is the group
of morphisms `T ⟶ G`, and `baseSpec R` is `Spec R` over itself, so `Points G (baseSpec R)` is
`G(R)`. A cocharacter is a homomorphism `𝔾ₘ ⟶ G` over `R`.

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
- **Complete reducibility:** `G`-complete reducibility and its relative version, for subgroups of points and for
  subgroup schemes; for `GL_n` over any field, equivalence with semisimplicity.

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
- **Structure theory is partial.** It is restricted to algebraically closed fields, and most of it
  to connected groups. The Bruhat decomposition is proved on `k`-points as `G(k) = B N_G(T) B` (`exists_bruhat`), without uniqueness
  of the double coset. There are no exact structure constants in the commutator formula. The existence theorem and the
  isomorphism theorem are proved for simply connected simple groups only (`simplyConnectedGroupExists`, `isomorphismTheoremSC`), not
  for groups with an arbitrary root datum. `IsReductive` is verified directly only for the classical groups, subgroups of them, and `E₈`.
- **Geometric invariant theory is partly cited.** Kempf's optimality theorem is proved, for the length of an invariant form
  (`kempfOptimal_of_form`). Richardson's closed-orbit criterion for tuples is proved too (`gcrIffClosedOrbitTuples`). Martin's finiteness theorem and the
  separation of closed orbits by invariants enter as named hypotheses (`TupleQuotientMapFinite`,
  `ClosedOrbitsSeparatedByInvariants`). Invariants are `G(k)`-fixed functions.
- **No Lang–Steinberg theorem.** The lemmas in `Frobenius` take surjectivity of the Lang map as a
  hypothesis, and the Frobenius endomorphism is built only over bases with `r^p = r`.
- **Lie algebras are on point derivations.** The bracket, `p`-power map and `Ad` live on
  `PointDerivation k A`; `Ad` agrees with `TangentGroup.adjoint` under `affineTangentGroupEquiv`
  (`affineTangentGroupEquiv_Ad`), but the bracket is not transported to `TangentGroup`.
- **The prime tables in `AlgGroups.RootData.PrimeTables` are definitions by cases.** They agree with the definition by highest
  roots for canonical types (`isBadPrime_iff_exists_dvd_highestRootCoeff`), but give literal entries for degenerate
  ranks such as `B_1`.
- **One global instance on Mathlib types** to be aware of is in `DynamicScheme`: `convGroupGen`, a low-priority copy of
  Mathlib's convolution group on `A →ₐ[R] T` for an arbitrary commutative `R`-algebra `T`
  (Mathlib's instance asks for a bialgebra structure on `T` that its proof does not use).

## Licence

Released under the Apache License 2.0 (see `LICENSE`), the licence used by Lean and Mathlib.
