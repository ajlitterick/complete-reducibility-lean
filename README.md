# complete-reducibility-lean

A Lean 4 / Mathlib library on affine group schemes and complete reducibility, written towards
formalising results on `G`-complete reducibility (Serre; Bate–Martin–Röhrle) and relative
`G`-complete reducibility (Bate–Martin–Röhrle–Tange; Attenborough–Bate–Gruchot–Litterick–Röhrle,
*On relative complete reducibility*, Q. J. Math. 71 (2020)).

- **Lean / Mathlib:** `v4.37.0-rc1` (see `lean-toolchain`, `lake-manifest.json`).
- **Size:** 26 modules, about 15,000 lines, under `CompleteReducibility/`, with barrel file
  `CompleteReducibility.lean`.
- **Status:** the library builds with no errors and no `sorry`. The theorems listed under
  "Main results" depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Not done:** the library does not yet suffice to state the main theorems of the papers it is
  aimed at. See "Limitations".

The code was written by AI agents (Claude) under the direction of Alastair Litterick. Every
statement is checked by Lean; the proofs have not all been read by a human.

## Building

```bash
lake exe cache get   # fetch Mathlib's compiled files
lake build CompleteReducibility
```

To use the library:

```lean
import CompleteReducibility

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj   -- needed for the group structure on points
```

The sources are developed inside a shared Lean project, where the modules carry an extra
`Workbench.` prefix; `sync.sh` copies them here and removes the prefix. The tree in this
repository has been compiled file by file against the pinned Mathlib, but `lake build` has not
been run in a fresh clone.

## Conventions

A group scheme is `G : Over S` with `[GrpObj G]`. An affine group scheme over a commutative ring
`R` is `(Spec ↧A).asOver (Spec ↧R)` for a commutative Hopf algebra `A`. `Points G T` is the group
of morphisms `T ⟶ G`, and `baseSpec R` is `Spec R` over itself, so `Points G (baseSpec R)` is
`G(R)`. A cocharacter is a homomorphism `𝔾ₘ ⟶ G` over `R`.

## Modules

| Module | Contents |
|---|---|
| `Basic` | Functor of points, rational points, basic properties of group schemes. |
| `BaseChange` | Base change of group schemes and of points; the geometric fibre `geom K G`. |
| `Subgroup` | `ClosedSubgroupScheme`, subgroup schemes from Hopf ideals (`ofHopfIdeal`), kernels, intersections, centralisers of points. |
| `SubgroupOrder` | Containment `H ≤ H'` of closed subgroup schemes; `ofHopfIdeal I ≤ ofHopfIdeal J ↔ J ≤ I`; over an algebraically closed field, containment of a reduced subgroup scheme of finite type is detected on rational points. |
| `Action` | Actions of group schemes, conjugation, fixed points. |
| `Linear` | `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, upper unitriangular matrices, as Hopf algebras and group schemes over any commutative ring. |
| `Diagonalizable` | Characters, cocharacters, `End(𝔾ₘ) ≃ ℤ`, split tori. |
| `Representations` | Comodules, weight-space decomposition for `𝔾ₘ`, Jordan–Chevalley decomposition of automorphisms of a vector space over a perfect field. |
| `LieAlgebra` | Dual numbers and the tangent group `ker(G(R[ε]) → G(R))` (group structure only; no bracket). |
| `Dynamic` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as subgroups of `G(R)`; limit map; `P = L ⋉ U`; `P_λ ∩ P_{-λ} = L_λ`; description of `P` and `L` for `GL_n`. |
| `DynamicScheme` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as closed subgroup schemes, cut out by explicit Hopf ideals; their `R`-points are the subgroups of `Dynamic`. |
| `Reductive` | R-parabolic and R-Levi subgroups of `G(R)`; tables of bad and torsion primes; root subsets attached to a cocharacter of a `RootDatum` (combinatorial only). |
| `ReductiveGroup` | `IsUnipotent` and `IsReductive` for group schemes over a field. |
| `GLReductive/` | `GL_n` is reductive over every field. |
| `GCR` | `G`-complete reducibility and `G`-irreducibility for subgroups of `G(R)`; for `GL_n` over a field, equivalence with complete reducibility of the natural module. |
| `RelativeCR` | Relative `G`-complete reducibility and irreducibility with respect to a closed subgroup scheme `K`, for subgroups of `G(R)`. |
| `SchemeCR` | The same four notions for closed subgroup schemes `H`, with comparison theorems to the versions on points. |
| `CommutingCocharacters` | Lemma 6.2(i) of Bate–Martin–Röhrle for two cocharacters of a commutative closed subgroup scheme. |
| `MaximalTorus` | Split-torus and maximal-torus subgroup schemes; root subgroups and roots relative to a torus; the diagonal torus of `GL_m` and its elementary root subgroups. |
| `BMRLemma62` | Statements (not proofs) of Lemma 6.2(ii), (iii) of Bate–Martin–Röhrle and of conjugacy of maximal tori. |
| `MathlibBridge` | Agreement of library notions with Mathlib's (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation). |
| `Frobenius` | Frobenius of a Hopf algebra over a base with `r^p = r`; abstract lemmas on fixed points assuming surjectivity of the Lang map. |

## Main results

- **`GL_n` is reductive** (`isReductive_GLScheme`): over any field, `GL_n` is affine, smooth, and
  every smooth normal unipotent closed subgroup scheme of its geometric fibre is trivial.
- **Dynamic subgroup schemes** (`dynamicParabolicScheme_pointsSubgroup`,
  `dynamicLeviScheme_pointsSubgroup`, `dynamicUnipotentScheme_pointsSubgroup`): over any
  commutative ring `R`, the `R`-points of the schemes `P_λ`, `L_λ`, `U_λ` are the subgroups
  defined by limits.
- **Lemma 6.2(i) of Bate–Martin–Röhrle** (`exists_nat_forall_lemma_6_2_i`): for cocharacters `λ`,
  `μ` of a commutative closed subgroup scheme of an affine group scheme of finite type over any
  commutative ring, for all large `m`: `P_{mλ+μ} = P_μ(L_λ) ⋉ U_λ`, `L_{mλ+μ} = L_λ ∩ L_μ`,
  `P_{mλ+μ} ⊆ P_λ` and `U_λ ⊆ U_{mλ+μ}`; the Levi statement and the inclusions also hold for the
  subgroup schemes. The proof is by weights on the coordinate ring.
- **The diagonal torus of `GL_m`** is a split torus over any commutative ring
  (`isSplitTorus_diagTorus`), a maximal split torus over an algebraically closed field
  (`isMaximalSplitTorus_diagTorus`), and `ε_i − ε_j` (`i ≠ j`) are roots, with the elementary
  subgroups as root subgroups (`isRoot_diagTorus`).
- **Rational points detect containment** (`ClosedSubgroupScheme.le_ofHopfIdeal_iff_pointsSubgroup_le`).
- **Scheme and point versions agree** (`ClosedSubgroupScheme.isRelativelyGCompletelyReducible_iff_pointsSubgroup`
  and three analogues): over an algebraically closed field, for `H` reduced of finite type, under
  the hypothesis `DynamicParabolicsReduced` for the two complete-reducibility statements.
- **Relative complete reducibility with respect to `G` is `G`-complete reducibility**
  (`isRelativelyGCompletelyReducible_top_iff`), and relative complete reducibility is invariant
  under conjugation by points of `K` (`isRelativelyGCompletelyReducible_conj_iff`).
- **Lemma 2.6(ii) of the relative complete reducibility paper**
  (`isRelativelyGCompletelyReducible_iff_unipotentConjCondition`), assuming conjugacy of R-Levi
  subgroups (`LeviConjugacy`); one direction is unconditional.
- **`GL_n`-complete reducibility is semisimplicity** of the natural representation
  (`GL.isGCompletelyReducible_iff_isSemisimpleRepresentation`), over any field, with cocharacters
  defined over that field.

## Definitions that involve a choice

- `IsReductive K G`: `G` is affine and smooth over the field `K`, and every smooth connected normal
  unipotent closed subgroup scheme of `G` over the algebraic closure is trivial. `G` is not
  required to be connected, as in Bate–Martin–Röhrle.
- `IsUnipotent K G`: `G` embeds as a closed subgroup scheme in the upper unitriangular matrices.
- Relative `G`-irreducibility: Definition 2.1 of the relative complete reducibility paper says
  "`H` is not contained in any subgroup `P_λ` with `λ ∈ Y(K)`". Read literally this never holds,
  since `λ = 0` gives `P_λ = G` (`not_forall_notLE_dynamicParabolic_cocharacter`). The library
  formalises the intended condition, `H ≤ P_λ` implies `P_λ = G`.

## Limitations

- **Structure theory is mostly missing.** Maximal tori and root subgroups are defined, and
  checked on `GL_m`, but nothing general is proved about them: no existence or conjugacy of
  maximal tori, no Borel subgroups, no root datum attached to a group scheme, no classification.
  Roots are defined by existence of a root subgroup, which is the usual notion only for reductive
  groups; it is not shown that `ε_i − ε_j` are all the roots of `GL_m`. Maximality of the diagonal
  torus is proved among split tori; that every torus over an algebraically closed field is split
  is not proved. `IsReductive` is verified only for `GL_n`.
- **Lemma 6.2(ii), (iii) of Bate–Martin–Röhrle are stated, not proved** (`BMR.Lemma62ii`,
  `BMR.Lemma62iii`). Their proofs need conjugacy of maximal tori in connected groups (Borel 11.3,
  stated as `BMR.MaximalToriConjugateInParabolics`), which goes through Borel subgroups and the
  Borel fixed point theorem, and connectedness of unipotent groups normalised by a torus
  (Borel 14.4). The clause of (iii) about `R_u(P ∩ Q)` is not stated, because there is no
  unipotent radical of a general subgroup.
- **Conjugacy of R-Levi subgroups is a hypothesis.** `LeviConjugacy` is Corollary 6.7 of
  Bate–Martin–Röhrle (Invent. Math. 161 (2005)) combined with Lemma 3.3(i) of
  Bate–Martin–Röhrle–Tange (Math. Z. 269 (2011)). Their proofs use conjugacy of maximal tori and
  root subgroups, which are not available here or in Mathlib.
- **Reducedness of `P_λ` is a hypothesis.** `DynamicParabolicsReduced` holds for smooth `G`
  (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, Proposition 2.1.8), but that is not
  formalised. It is used only to pass from `P_λ(k) = P_ν(k)` to `P_λ = P_ν`.
- **No geometric invariant theory.** The Hilbert–Mumford theorem, closed-orbit criteria and
  Kempf–Rousseau optimal cocharacters are absent, so the geometric characterisations of complete
  reducibility cannot be stated.
- **No Lang–Steinberg theorem.** The lemmas in `Frobenius` take surjectivity of the Lang map as a
  hypothesis, and the Frobenius endomorphism is built only over bases with `r^p = r`.
- **No Lie algebra.** `TangentGroup` has no bracket and no module structure.
- **The prime tables in `Reductive` are definitions by cases**, not derived from root systems, and
  give literal entries for degenerate ranks such as `B_1`.
- **One global instance** is added in `DynamicScheme`: `convGroupGen`, a low-priority copy of
  Mathlib's convolution group on `A →ₐ[R] T` for an arbitrary commutative `R`-algebra `T`
  (Mathlib's instance asks for a bialgebra structure on `T` that its proof does not use).

## Licence

Released under the Apache License 2.0 (see `LICENSE`), the licence used by Lean and Mathlib.
