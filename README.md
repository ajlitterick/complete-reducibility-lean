# complete-reducibility-lean

A Lean 4 / Mathlib library on affine group schemes, the structure theory of reductive groups, and
complete reducibility. It is written towards formalising results on `G`-complete reducibility
(Serre; Bate–Martin–Röhrle) and relative `G`-complete reducibility (Bate–Martin–Röhrle–Tange;
Attenborough–Bate–Gruchot–Litterick–Röhrle, *On relative complete reducibility*, Q. J. Math. 71
(2020)).

- **Lean / Mathlib:** `v4.37.1` (see `lean-toolchain`, `lake-manifest.json`; ported from `v4.37.0-rc1` in December 2026).
  Mathlib `v4.37.1` lists the nodes of `CartanMatrix.D n` in the reverse of Bourbaki's order. This library keeps
  Bourbaki's order, which its tables follow, as `CartanMatrix.DBourbaki`, with `CartanMatrix.D_eq_submatrix_rev`
  relating the two.
- **Three libraries in one package:** `AlgGroups` (general theory of affine group schemes and algebraic groups),
  `ReductiveReps` (representation theory of reductive groups) and `CompleteReducibility` (general complete
  reducibility, built on `AlgGroups`), each with a barrel file of the same name; `import CompleteReducibility` alone does not import all of `AlgGroups`.
- **Status:** the library builds with no errors and no `sorry`. The theorems listed under
  "Main results" depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Not done:** see "Limitations".

The code was written by AI agents (Claude and Gemini) under the direction of Alastair Litterick. Every
statement is checked by Lean; the proofs have not all been read by a human.

## Building

```bash
lake exe cache get   # fetch Mathlib's compiled files
lake build           # all three libraries
```

To use the library:

```lean
import AlgGroups              -- or import CompleteReducibility, or individual modules

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj   -- needed for the group structure on points
```

## Layout and rules

The library is organised in layers (`AlgGroups`, then `ReductiveReps`, then `CompleteReducibility`). A module may import only from its own layer or lower ones
(`python3 scripts/check_layers.py` checks this):

| Layer | Contents |
|---|---|
| `AlgGroups.Foundations` | group schemes over a base, base change, closed subgroup schemes, actions, `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, diagonalisable groups, comodules, the tangent group, identity component, dimension, `IsReductive`, `GL_n` reductive |
| `AlgGroups.RootData` | Dynkin types and prime tables, root subsets of a root datum, classification of finite Cartan matrices (imports Mathlib only) |
| `AlgGroups.Structure` | everything else of the general theory; `Structure.Dynamic` holds the dynamic subgroups `P_λ`, `L_λ`, `U_λ`, R-parabolic and R-Levi subgroups |
| `ReductiveReps` | representation theory of reductive groups (in the namespace `Representation`); Serre's theorem on factors of semisimple tensor products, Clifford's theorem, isotypic components and invariant forms, commuting sets of operators, semisimple modules of connected reductive groups and their simple factors, semisimple tensor products for `SL₂` and its Frobenius kernels, and weights of modules with invariant forms |
| `CompleteReducibility` | general complete reducibility: `G`-complete reducibility, relative and scheme-theoretic versions, comparisons with Mathlib, optimal cocharacters, reductivity of centralisers, reductive pairs, closed orbits of tuples |

Further rules:
- Declarations of `AlgGroups` and `CompleteReducibility` live in the namespace `AlgebraicGeometry.GroupScheme` whatever the module, so
  moving a file between layers never renames a theorem.
- Results quoted from the literature are **never** introduced with `axiom`. State them as named
  propositions next to their use (e.g. `CentralizerGCROfGCR`, `KempfOptimal`) and take them as hypotheses,
  so that every theorem shows which cited facts it depends on.
- `Drafts/` holds unfinished files that are not built; `scripts/` holds checking tools.

The library is developed in this repository. The shared Lean project on the author's machine
`require`s it by path, so there is no copy of the sources elsewhere.

## Conventions

A group scheme is `G : Over S` with `[GrpObj G]`. An affine group scheme over a commutative ring
`R` is `(Spec ↧A).asOver (Spec ↧R)` for a commutative Hopf algebra `A`. `Points G T` is the group
of morphisms `T ⟶ G`, and `baseSpec R` is `Spec R` over itself, so `Points G (baseSpec R)` is
`G(R)`. A cocharacter is a homomorphism `𝔾ₘ ⟶ G` over `R`.

## Modules

### `AlgGroups.Foundations`

| Module | Contents |
|---|---|
| `Basic` | Functor of points, rational points, basic properties of group schemes. |
| `BaseChange` | Base change of group schemes and of points; the geometric fibre `geom K G`. |
| `Subgroup` | `ClosedSubgroupScheme`, subgroup schemes from Hopf ideals (`ofHopfIdeal`), kernels, intersections, centralisers of points. |
| `SubgroupOrder` | Containment `H ≤ H'` of closed subgroup schemes; `ofHopfIdeal I ≤ ofHopfIdeal J ↔ J ≤ I`; over an algebraically closed field, containment of a reduced subgroup scheme of finite type is detected on rational points. |
| `Action` | Actions of group schemes, conjugation, fixed points. |
| `FixedScheme` | The fixed-point scheme `X^J` of a set `J` of rational points (`Action.fixedBy`), a closed subscheme representing `T ↦ X(T)^J` for `X` separated. |
| `Quotient` | `IsQuotient H π`: `π : G ⟶ X` is an fppf cover whose fibres on `T`-points are the cosets of `H`. Universal property, uniqueness, the action of `G`, `X` separated, `H` the stabiliser of the base point, change of base point; if `V × H ⟶ G` is an open immersion, so is `V ⟶ G/H`. |
| `QuotientAtlas` | Gluing a quotient from open pieces `W_i` of `G` with sections (used for `G/P` with translates of the opposite cell). |
| `EpiGeneric` | An injective epimorphism of finite type of domains is an isomorphism after inverting one element; an epimorphism of domains of equal dimension is injective. |
| `AffineFixedPoint` | Group theory: if `J = Z · ⁅J, J⁆` with `Z` commutative and `p`-divisible and `⁅J, J⁆` perfect (`Subgroup.IsDivisibleAbelianMulPerfect`), every action of `J` on a field of characteristic `p` by affine maps has a fixed point. |
| `Linear` | `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, upper unitriangular matrices, as Hopf algebras and group schemes over any commutative ring. |
| `Diagonalizable` | Characters, cocharacters, `End(𝔾ₘ) ≃ ℤ`, split tori. |
| `Representations` | Comodules, weight-space decomposition for `𝔾ₘ`, Jordan–Chevalley decomposition of automorphisms of a vector space over a perfect field. |
| `LieAlgebra` | Dual numbers, the tangent group `ker(G(R[ε]) → G(R))` and point derivations `Lie G = PointDerivation k A` (an `R`-module). |
| `Lie/Adjoint` | `Ad : G(k) →* (Lie G ≃ₗ[k] Lie G)`, `Ad g D = D ∘ c_g`, agreeing with `TangentGroup.adjoint`; `Ad(H(k))` preserves `Lie H`; the differential of a bialgebra map is linear and `Ad`-equivariant. |
| `Lie/Bracket` | The Lie bracket (convolution commutator) and, in characteristic `p`, the `p`-power map on `Lie G`; both preserved by `Ad` and by differentials. |
| `Lie/Finite` | `Lie G` is finite-dimensional when `A` is of finite type. |
| `Lie/GL` | `Lie GL_n ≅ gl_n` as Lie algebras, with `D^[p] ↦ X^p`. |
| `Lie/AdDiff` | The differential of `Ad` is `ad`: `Ad_{1+εD} E = E + ε⁅D,E⁆`; an `Ad`-invariant form is `ad`-invariant. |
| `SL2Frobenius` | The Frobenius kernels of `SL₂`: their coordinate Hopf algebras and points; the intersection of their ideals is zero. |
| `Lie/SL2` | `Lie SL₂ ≅ 𝔰𝔩₂` as Lie algebras, with `E`, `F`, `H` the differentials of the upper, lower and diagonal subgroups. |
| `SL2` | `k[SL₂]` is a domain of finite type; the big cell `k[SL₂][1/x₁₁] ≅ k[t^{±1}, a, b]`; `k[SL₂] = k[SL₂][1/x₁₁] ∩ k[SL₂][1/x₂₁]`. |
| `IdentityComponent`, `Dimension` | Nullstellensatz for points, closures, the identity component; dimension, closed images, fibre dimension. |
| `ReductiveGroup` | `IsUnipotent` and `IsReductive` for group schemes over a field. |
| `GLReductive/` | `GL_n` is reductive over every field. |

### `AlgGroups.RootData`

| Module | Contents |
|---|---|
| `PrimeTables` | `SimpleDynkinType`; tables of bad, good, very good and torsion primes (by cases); parabolic, Levi and unipotent root subsets of a `RootDatum` for a cocharacter. |
| `DynkinClassification` | Classification of indecomposable finite Cartan matrices into canonical Dynkin types `A_n`–`G_2`, determinants, highest root/coroot coefficients, and the bound `6` on the former. |
| `Components` | The non-orthogonality relation on the roots of a root datum vanishing on a covector `c` and its equivalence classes (irreducible components of the root system of the Levi subgroup `L_c`). |
| `InvariantForm` | Gram matrix of a Cartan matrix, symmetrisers and the Gram matrix of the fundamental coweights; for a positive definite form with `B(v, α_i^∨) = (B(α_i^∨, α_i^∨)/2) α_i(v)`, `2/B(α_i^∨, α_i^∨)` is a symmetriser and `B(ω_i, ω_j)` is the coweight Gram matrix; orthogonality for reflection-invariant forms and the Kempf-type inequality `(ℓt)²/‖γ‖² ≤ ℓ²/‖ω‖²` for `γ = tω + γ'` with `γ' ⊥ ω` (Kempf, Ann. of Math. 1978). |
| `ExceptionalCartanData` | Explicit Cartan matrices, highest-root coefficients, normalised symmetrisers and inverse coweight Gram matrices for `G₂, F₄, E₆, E₇, E₈`. |

### `AlgGroups.Structure.Dynamic`

| Module | Contents |
|---|---|
| `Dynamic` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as subgroups of `G(R)`; limit map; `P = L ⋉ U`; `P_λ ∩ P_{-λ} = L_λ`; description of `P` and `L` for `GL_n`. |
| `RParabolic` | R-parabolic and R-Levi subgroups of `G(R)`; cocharacters of a closed subgroup scheme; the statement `LeviConjugacy`. |
| `DynamicScheme` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as closed subgroup schemes, cut out by explicit Hopf ideals; their `R`-points are the subgroups of `Dynamic`. |
| `SchemeContainment` | `L_λ, U_λ ≤ P_λ` as schemes; containment in `P_λ`, `L_λ`, `U_λ` detected on rational points; `DynamicParabolicsReduced`. |
| `DynamicSmooth`, `DynamicCell` | Smoothness and connectedness of `P_G(λ)`, `L_G(λ)`, `U_G(λ)` and of centralisers of tori; the open cell; `Lie U_λ` is the sum of the positive weight spaces. |
| `ParabolicsReduced` | The schemes `P_G(λ)` are reduced. |
| `CommutingCocharacters` | Lemma 6.2(i) of Bate–Martin–Röhrle for two cocharacters of a commutative closed subgroup scheme. |

### `AlgGroups.Structure` (over an algebraically closed field unless stated)

| Module | Contents |
|---|---|
| `Frobenius` | Frobenius of a Hopf algebra over a base with `r^p = r`; abstract lemmas on fixed points assuming surjectivity of the Lang map. |
| `MaximalTorus` | Split-torus and maximal-torus subgroup schemes; root subgroups and roots relative to a torus; the diagonal torus of `GL_m` and its elementary root subgroups. |
| `Dynamic/ParabolicLeviStatements` | Statements of Lemma 6.2(ii), (iii) of Bate–Martin–Röhrle and of conjugacy of maximal tori in `P_λ` (proved in `Dynamic/ParabolicIntersection`, `Dynamic/ParabolicsInParabolic`). |
| `Lie/Weights` | `Ad(L_λ(k))` preserves the λ-weight spaces of `Lie G`; `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ`, compatibly with `lieFixed J` for `J ≤ L_λ(k)` (any field). |
| `Lie/Fixed` | `Lie C_G(J) = Lie(G)^J` for the scheme-theoretic centraliser of a group `J` of `k`-points; `Lie(C_G(J)_red) ≤ Lie(G)^J`; `IsSeparablePts J` and its dimension criterion. |
| `Lie/LeviSeparable` | `dim C_G(J) = dim Q_{-λ}^J + dim C_L(J) + dim Q_λ^J` for `J ≤ L_λ(k)`; separability of `J` in `G` reduces to the Levi part when the `Q_{±λ}` terms agree. |
| `Lie/SubgroupSeparable` | Separability in a closed subgroup `K` in terms of `G`: `X` is separable in `K` iff `dim (Lie(G)^X ∩ Lie K) = dim (K ∩ C_G(X))`; separability in `G` and in a Levi subgroup are equivalent when the `Q_{±λ}` terms agree (`isSeparablePts_levi_iff`). |
| `Lie/FixedUnipotent` | `dim Q_λ^J = dim Lie(C_G(J))_{>0}`, and `= dim Lie(Q_λ)^J` when `J` is separable; `dim Lie(G)^J` splits over `Q_{-λ}`, `L_λ`, `Q_λ`. |
| `JordanKolchin` | Jordan decomposition in `G(k)`, Kolchin's theorem, the unipotent radical. |
| `ToriRigidity` | Tori and diagonalisable groups; centralisers, normalisers, the centre; rigidity of tori. |
| `ChevalleyQuotient` | Subgroups as stabilisers of lines; affine quotients by normal subgroups. |
| `BorelFixedPoint`, `SolvableTori` | The Borel fixed point theorem, Lie–Kolchin, maximal tori of connected solvable groups. |
| `BorelConjugacy` | Borel subgroups; conjugacy of Borel subgroups and of maximal tori; semisimple elements lie in maximal tori. |
| `Luna`, `Radical` | Centralisers of maximal tori, the centre, and the radical. |
| `TorusCent`, `Regular` | Centralisers of tori are reductive; the Borel subgroups containing `T` are the `P_G(λ)` for regular `λ`. |
| `LeviTorus`, `Roots`, `RankOne`, `Reflections` | The Weyl group, `X(T)` and `Y(T)`, the roots, one-dimensional root spaces, and the reflection attached to each root. |
| `Lie/Cochar` | The differential `dγ(1)` of a cocharacter and `⁅dγ(1), X⁆ = ⟨β, γ⟩ X` on the `β`-weight space. |
| `Lie/SubgroupRoots` | For a closed subgroup `K = Spec(A/J)`: the injection `Lie K → Lie G`; `Lie U_K(λ) = Lie K ∩ Lie U_G(λ)`; `Ad` transport; the root decomposition of `Lie U_K(λ)` with one-dimensional root spaces, inside `Lie G`. |
| `Lie/FormComplement` | Given an `Ad`-invariant bilinear form on `Lie G` pairing `Lie U_β` and `Lie U_{-β}` nontrivially for every root `β` of a connected reductive subgroup `K`, `Lie U_K(λ)` has a complement in `Lie U_G(λ)` stable under `N_G(K) ∩ L_λ`. |
| `Transporter/Graded` | Graded commutative algebra: graded Nakayama modulo a homogeneous ideal; a weighted-homogeneous polynomial map with surjective linear part is onto on points; a quotient of `k[X_1, …, X_d]` of dimension `d` is the polynomial ring. |
| `Transporter/Basic` | The transporter `Z = {u ∈ Q : u⁻¹ (j u j⁻¹) ∈ R for all j ∈ J}` as a closed subscheme: its points, its tangent space at `1` (`(Ad j − 1)x ∈ Lie R`), and λ-homogeneity of its ideal. |
| `Transporter/Mult`, `Transporter/Main` | For `J ≤ L_λ ∩ H`, a `J`-stable complement of `Lie U_H(λ)` in `Lie U_G(λ)` and `dim Q^J = dim Lie(Q)^J`: every point of `Z` is `g r` with `g ∈ C_Q(J)`, `r ∈ U_H(λ)` (proved without the quotient `Q/R` by a graded argument). |
| `Transporter/Cell` | The opposite cell: for `J ≤ L_λ` the `J`-fixed locus of the cell `Q_λ` is the scheme `C_{Q_λ}(J)`, which is reduced iff `dim Q_λ^J = dim Lie(Q_λ)^J`, and then is an affine space. |
| `GammaPoints` | `G(T) = G(Γ(T))` for `G` affine and any `k`-scheme `T`; membership in a closed subgroup scheme is Zariski-local on `T`. |
| `Dynamic/OpenCell` | **The open cell**: `U_{-λ} × P_λ ⟶ G` is an open immersion for `G` reduced, possibly disconnected, over `k = k̄` (`isOpenImmersion_cellMul`), and its `G(k)`-translates cover `G`. |
| `FlagVariety/Exists` | **`G/P_λ` exists as a scheme** (`exists_isQuotient_dynamicParabolicScheme`), and `U_{-λ} ⟶ G/P_λ` is an open immersion. |
| `FlagVariety/BasePoint`, `FlagVariety/LocalRing`, `FlagVariety/Local` | For `J ≤ L_λ(k)`, `C_{U_{-λ}}(J)` is an open subscheme of `(G/P_λ)^J`; dimensions of the tangent space and of the local ring at a point with such a chart. |
| `Lie/Curve`, `Transporter/Exp`, `Transporter/Lift`, `Transporter/LiftTorus` | Lifting fixed tangent vectors: the left-invariant derivation `D_v`, curves `A → k[X]` whose specialisations are `J`-fixed have tangent vector in `Lie(C_G(J)_red)`; in characteristic 0 the exponential `Σ ε(D_vⁿ a)Xⁿ/n!` puts every `v ∈ Lie(Q_λ)^J` in `Lie(C_G(J)_red)`; in characteristic `p`, a `J`-fixed `v` of `λ`-weight `s` in `Lie U_H(λ)` lies in `Lie(C_G(J)_red)` if `Lie H` has no `λ`-weight `js` with `j ≥ p` (graded coordinates, truncated exponential). The same holds if `Lie H` has no `λ`-weight `js` with `j > p`, the weight `ps` has multiplicity `≤ 1`, and `J.IsDivisibleAbelianMulPerfect p` (`mem_lieCentralizerRed_of_top_weight`; the top coefficient of the curve is a fixed point of an affine action of `J`). `Transporter/LiftTorus` applies the lifting lemma in the Levi subgroup of a cocharacter with gap hypotheses phrased through the weights of a torus `S` (`mem_lieCentralizerRed_of_subtorus_weight_gap`). |
| `ReductiveDecomposition` | Structure of a connected reductive group on `k`-points (Borel, *Linear Algebraic Groups*, Prop. 14.2; Springer, *Linear Algebraic Groups*, 8.1.5–8.1.6): `G(k) = R(G)(k) · ⁅G(k), G(k)⁆` with `R(G) = Z(G)°`, `R(G)(k)` commutative with `n`-th roots, and `⁅D, D⁆ = D` for `D = ⁅G(k), G(k)⁆` (`reductive_points_structure`); root elements are commutators with coroot values. |
| `Transporter/LiftReductive` | A closed connected reductive subgroup `J` satisfies `J.IsDivisibleAbelianMulPerfect p` (`isDivisibleAbelianMulPerfect_of_isReductive`), so the top-weight lifting lemma holds for connected reductive `J` (`mem_lieCentralizerRed_of_top_weight_of_isReductive`). |
| `Kempf/MinWeight` | The least weight `m(v, γ)` of a cocharacter `γ` on `v ∈ Lie G` (`minWeight`); `m(Ad g v, gγg⁻¹) = m(v, γ)` and `m(cv, γ) = m(v, γ)` for `c ≠ 0`; weight projections are `Ad`-equivariant under conjugation of the cocharacter. |
| `Kempf/SelfNormalizing` | Parabolic subgroups are self-normalising: for `G` connected reductive, `N_G(P_λ)(k) = P_λ(k)` (Borel, *Linear Algebraic Groups*, Theorem 11.16); in particular `P_{gλg⁻¹} = P_λ` implies `g ∈ P_λ`. |
| `Kempf/Optimal` | Conjugation-invariant lengths on cocharacters, the Kempf ratio `m(v, γ)/‖γ‖`, optimal cocharacters, and Kempf's optimality theorem (Kempf, Ann. of Math. 1978, Lemma 3.2(c) and Theorem 3.4, for `G` acting on `Lie G`) as the named hypothesis `KempfOptimal`. |
| `Kempf/CentralizerTorus` | A cocharacter centralising `X` and a maximal torus `S` of `C_G(X)°` factors through `S`. |
| `WeylLength` | A Weyl-invariant, positive definite, even quadratic form on `Y(T)` and the induced conjugation-invariant length on `Y(G)` (`weylLength`); `G`-conjugate cocharacters of `T` are `W`-conjugate. |
| `SimplyConnected`, `RestrictedNullcone` | `IsSimplyConnected` and `IsOfDynkinType` for a connected reductive group and a maximal torus; the cited statement `SimplyConnectedCoversOfLeviComponents` (simple factors of Levi subgroups have simply connected covers; Springer, *Linear Algebraic Groups*, 8.1.13 and 9.6.5; a named hypothesis, never an axiom); the statement `RestrictedNullconeInWeightGeTwo` that a cocharacter has weight at least two on every nonzero `p`-nilpotent vector of `Lie` of a group. |
| `Kempf/CentralizerMaxTorus`, `Lie/SubtorusWeights`, `Lie/WeightSpaceMap` | A maximal torus `S` of `C_G(J)°` containing the image of `λ`: `J` centralises `S`, `C_G(S)` is a Levi subgroup, `S` is maximal among tori centralising `J`; weight spaces of a subtorus as sums of root spaces; the `p`-map multiplies weights by `p`. |
| `RootDatum/CartanSubmatrix`, `RootDatum/DominantBase`, `RootDatum/LeviCover` | Root-datum lemmas: principal submatrices of the Cartan matrix of a base are nonsingular; covectors vanishing on prescribed vectors, dominant bases, roots in the zero set of a dominant covector; the base, Dynkin type and highest-root-coefficient bound of a simply connected cover of a Levi component (`LeviCover`). |
| `WeylForm` | The bilinear form of `weylLength` (`weylInvariantForm`), its invariance under coreflections, the symmetriser `weylSymmetriser` of the Cartan matrix, and its Gram values on the fundamental coweights, matching `AlgGroups.RootData.InvariantForm`. |
| `GIT/Tuples`, `GIT/ZariskiPoints`, `GIT/Invariants` | `G^n` as `Spec` of the tensor power `A^{⊗n}`, whose `k`-points are tuples in `G(k)^n`, with `H^n ⊆ G^n` for a Hopf ideal and simultaneous conjugation; Zariski-closed sets of `k`-points, closures and closed orbits; invariant subalgebras, the points of the quotient map `G^n → G^n//G`, and the restriction `k[G^n]^G → k[H^n]^H`. |
| `SimpleFactors/Components`, `SimpleFactors/Generation` | Components of a root datum (`RootComponent`, `rootComp`; base-free, equal to `compOfRoot` classes for any base) and of `Φ(H, T)` (`GroupRootComponent`); roots in different components are orthogonal and their root subgroups commute; `H(k)` is generated by `T(k)` and the `U_α(k)`, and `[H, H](k)` by the `U_α(k)` (`derivedPoints_eq_rootElements`). |
| `SimpleFactors/Factors`, `SimpleFactors/Classification` | Simple factors `H_C = ⟨U_α : α ∈ C⟩` (`simpleFactorPoints`, `simpleFactorIdeal`) and complements `M_C = ⟨Z°, U_β : β ∉ C⟩`: connected, normal, pairwise commuting, `H_C ∩ M_C` finite and central, `[H, H] = ∏ H_C`; the `H_C` are exactly the minimal nontrivial connected closed normal subgroups of `[H, H]` (`isSimpleFactor_iff`, proved), hence independent of `T`; `H_C` is reductive (`isReductive_simpleFactor`); its type `simpleFactorType b C` (Dynkin type of `C` for a base `b`). |
| `SimpleFactors/TupleHopf`, `SimpleFactors/CentralProduct`, `SimpleFactors/Isogeny` | The Hopf algebra of `G^ι` (`instHopfAlgebraTupleRing`, points `ι → G(k)`); the product `H~ = Z° × ∏_C H_C` (`CentralProductRing`) with the multiplication map `φ = centralProductMul` and projections `p_C = centralProductProjFactor`; `φ` is surjective on `k`-points with finite central kernel (the central product isogeny). |
| `SimpleFactors/Projection` | Connected projections `π_C(K) = (p_C(φ⁻¹K))°` (`connectedProjection`, and `connectedProjectionInFactor` inside `H_C(k)`; BMR 2008 Def. 4.1): `π_C(K) = (H_C ∩ K M_C)°` (`connectedProjection_eq`), the image is closed for closed `K`; for commuting `X, Y`, `π_C(X)` and `π_C(Y)` commute and `π_C(XY) = π_C(X)π_C(Y)` (closed `X, Y`). |
| `RootSubgroups/*` | Root subgroups: `k[U_G(λ)]` is a polynomial ring; `x_α : 𝔾ₐ ≅ U_α` with `t x_α(a) t⁻¹ = x_α(α(t)a)`; the two notions of root agree; `∏ U_α ≅ U_G(λ)` in any order; the qualitative commutator formula; Weyl elements `n_α`; the rank-one Bruhat decomposition on points; the Steinberg relations; the `𝔰𝔩₂`-triple of a root; the homomorphism `φ_α : SL₂ → G` (`SL2Chart`, `SL2Hom`, `SL2Bialg`, `SL2Diff`). |
| `ReflectionParabolic`, `LeviWeyl`, `LeviParabolic` | Levi subgroups containing `T` and parabolic subgroups of the Weyl group. |
| `LeviNormalizer` | Normalisers of Levi subgroups: `N_G(L) = L·(N_G(L) ∩ N_G(T))`, `N_G(L)/L ≅ N_W(W_L)/W_L`, `N_G(L)° = L`, and inclusions of normalisers in terms of `W`. |
| `VeryGoodCentralizers` | Very good primes and `p`-local subgroups: `p` does not divide the order of `Ω/X` for `G` or `[G,G]`, `Φ_E = Φ ∩ ℚΦ_E`, `C_G(E)` is a Levi subgroup for a finite `p`-subgroup `E ≤ T`, and `N_G(E) ≤ N_G(C_G(E))`. |
| `LeviCentre` | Centres of Levi subgroups: `Z(L) = ⋂_{α∈Φ_L} ker α` with character group `X/ℤΦ_L`, the order of `Z(L)_p`, and `C_G(Z(L)_p) = L` for very good `p`. |
| `CentreQuotient`, `CentreQuotientWeyl` | The quotient `G → G/Z(G)`: it is reductive; maximal tori, Levi subgroups and their normalisers correspond; the Weyl groups agree; very good primes for `G` are very good for `G/Z(G)`. |
| `NilpotentH1`, `TwistedCover`, `SemisimpleAut`, `FixedRadical`, `InvariantEigenReps`, `CentralizerE` | Fixed points of automorphisms of order prime to the characteristic, and centralisers of finite abelian subgroups. |
| `CentralizerContraction` | If the image of `λ` centralises `S ⊆ G(k)`, then `U_λ(k) ∩ C_G(S)(k) ⊆ C_G(S)°(k)`: an element contracted to `1` inside `C_G(S)` lies in its identity component (`killsIdeal_centralizerIdentityIdeal_of_mem_uniSubgroup`). |
| `CitedMalleTesterman` | Named hypotheses from Malle–Testerman, *Linear algebraic groups and finite groups of Lie type* (2011): `MalleTestermanBorelCover` (Thm. 6.10: a connected `G` is the union of the conjugates of a Borel subgroup) and `MalleTestermanBorelTits` (Thm. 17.10, Borel–Tits: a closed unipotent subgroup `U` of a Borel subgroup of connected reductive `G` has `U ≤ U_λ` and `N_G(U) ≤ P_λ` for some `λ`; parabolics rendered as `P_λ`, Springer 8.4.5–8.4.6). |
| `LeviConjugacy` | Conjugacy of R-Levi subgroups. |
| `CocharImage` | The image `λ(𝔾ₘ)` of a cocharacter is a connected closed subgroup (a torus when `G` is connected), and lies in `C_G(X)` when `λ` centralises `X`; every cocharacter of a connected closed subgroup `K` is `K(k)`-conjugate into any given maximal torus of `K`; `U_{gλg⁻¹} = g U_λ g⁻¹` (likewise `L`, `P`) for any `G`, and `Lie(gHg⁻¹) = Ad g (Lie H)`. |
| `Dynamic/ParabolicIntersection`, `Dynamic/ParabolicsInParabolic` | Lemma 6.2 of Bate–Martin–Röhrle. |
| `UnipotentRadicalParabolic`, `UnipotentRadicalRelative` | The unipotent radical of a closed subgroup of `G(k)`; the unipotent radicals of `P_λ`, of `P_λ(K)` and of `P_λ ∩ P_μ`. |
| `SubgroupClass` | Classes of subgroups of `G(k)` closed under conjugation (`IsConjInvariant`): Zariski closed, closed connected (`IsConnectedClosedPoints`) and finite subgroups; the vanishing ideal of a conjugate and of the image of `X ≤ H(k)` in `G(k)`; each class holds for `X` in `H(k)` iff for its image in `G(k)`. |
| `RootDatumBridge` | Mathlib `RootDatum` attached to a connected reductive group with maximal torus `T`; irreducible component decomposition and Cartan determinant bounds. |
| `Herpel` | Borel–de Siebenthal theory for closed subsystems and Herpel's lemma on `p`-torsion of `X/ℤΨ` and `Y/ℤΨ^∨`. |
| `CenterDerived` | The derived subgroup `[H, H]` of a connected reductive group and divisibility `|Z([H, H])| ∣ |X/ℤΦ|`. |
| `AffineWeyl` | The extended affine Weyl group, alcoves, Steinberg's stabiliser theorem, and torsion-prime witnesses. |
| `SteinbergTorsion` | Component-group injection for single-element semisimple centralisers and Steinberg's theorem on torsion primes. |
| `LinearlyReductive` | Comodules (`RationalModule.IsCoaction`, `IsSubcomodule`) and linearly reductive Hopf algebras (`IsLinearlyReductive`); actions `S × G → G` by automorphisms checked on points (`IsActionByAutomorphisms`), the fixed points `C_{G(k)}(S)` (`fixedPtsAction`) and the ideal of `C_G(S)°` (`centralizerActionIdentityIdeal`). |

### `CompleteReducibility`

| Module | Contents |
|---|---|
| `GCR` | `G`-complete reducibility and `G`-irreducibility for subgroups of `G(R)`; for `GL_n` over a field, equivalence with complete reducibility of the natural module. |
| `RelativeCR` | Relative `G`-complete reducibility and irreducibility with respect to a closed subgroup scheme `K`, for subgroups of `G(R)`. |
| `SchemeCR` | The same four notions for closed subgroup schemes `H`, with comparison theorems to the versions on points. |
| `LeviConjugacyCR`, `UnipotentRadicalCR` | Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle, with `U_λ ∩ K` and with `R_u(P_λ(K))`. |
| `UnipotentConjugacy` | The limit map `c_λ` on `P_λ(k)` and `c_λ(X)` (`limitImage`); if `X` is `U_λ(k)`-conjugate to `c_λ(X)` for every `λ` with `X ≤ P_λ(k)` then `X` is `G`-cr (`isGCompletelyReducible_of_forall_conj_eq_limitImage`), and the same for `X ≤ H(k)` with `R_u(P_λ(H))` (`isGCompletelyReducible_quotient_of_forall_conj_eq_limitImage`); no reductivity or characteristic hypothesis. |
| `ReductivePair` | Reductive pairs: a `G`-cr `X ≤ P_λ(H)` is `U_H(λ)`-conjugate to `c_λ(X)` given a `c_λ(X)`-stable complement and `dim Q^J = dim Lie(Q)^J` (`exists_conj_eq_limitImage_of_dim_eq`); the statement `UnipotentFixedDimEqLieFixed`; for a reductive pair `(G, H)` satisfying it, every `G`-cr subgroup of `H` is `H`-cr (`isGCompletelyReducible_of_isReductivePair`); the same for a conjugation-invariant class of subgroups under the class form `UnipotentFixedDimEqLieFixedOn`, in any characteristic (`isGCompletelyReducible_of_isReductivePair_of_unipotentFixedDimEqLieFixedOn`). |
| `FlagVariety*` | Fixed points on flag varieties: for `J` `G`-completely reducible, every closed point of `(G/P)^J` has an open neighbourhood `C_U(J)`, `U` an opposite cell (`IsQuotient.exists_chart`); all `(G/P)^J` are smooth iff `dim C_Q(J) = dim Lie(Q)^J` for every `Q` (`forall_smooth_fixed_iff`). If `(G/P)^J` is smooth, its connected components are the orbits of `C = C_G(J)°`, each isomorphic to `C/P_ν(C)` (`IsQuotient.exists_fixed_component`). No cited input. |
| `OptimalCocharacter` | From Kempf's theorem (`KempfOptimal`): the Kempf ratio attains a maximum `κ > 0`, and a `G`-cr subgroup stabilising `kv` lies in `L_γ` for an optimal `γ` (`exists_optimal_cochar_levi_of_gcr_stabilises_line`); optimal cocharacters through a maximal torus of the centraliser (`exists_optimal_cochar_factorsThrough_torus_of_gcr`, `..._weylLength`). |
| `Tuples` | For a reductive pair `(G, H)` with `G·x` closed and the statement `UnipotentFixedDimEqLieFixed`, `G·x ∩ H^n` is a finite union of closed `H`-orbits (`exists_finite_closedOrbits_eq_preimage_orbit`, `exists_finite_closedOrbits_eq_orbit_inter_zeroLocus`); the cited inputs (Richardson's criterion as in Bate–Martin–Röhrle `GCRIffClosedOrbitTuples`, Martin's finiteness theorem `TupleQuotientMapFinite`, separation of closed orbits by invariants `ClosedOrbitsSeparatedByInvariants`) are named hypotheses. |
| `AdjoinCentralisingTorus` | If `X` is `G`-cr and a torus `S` centralises `X`, then `⟨X, S⟩` is `G`-cr (`isGCompletelyReducible_closure_union_of_isTorus_commute`). |
| `CitedResults` | Named hypotheses from Bate–Martin–Röhrle (Invent. Math. 161 (2005); J. reine angew. Math. 621 (2008)): `NormalSubgroupGCROfGCR` (closed normal subgroups of `G`-cr subgroups are `G`-cr; 2005 Thm. 3.10 = 2008 Thm. 1.1), `GCRIffNormalSubgroupCR` (`G`-cr iff `N`-cr for `K ≤ N ⊴ G`; 2008 Prop. 2.8), `CentralizerGCROfGCR` (2005 Cor. 3.17), `IdentityComponentReductiveOfGCR` (2005 §2.4), `GCROfNormalGCRFiniteQuotient` (2008 Cor. 3.7(ii), finite quotients of order prime to `p`), `GCRIffFiniteIndexSubgroupCR` (2008 Prop. 2.12). |
| `NormalSubgroupCR` | `G`-cr passes to and from Zariski closures (`isGCompletelyReducible_map_iff_closure`); removing a centralising torus preserves `G`-cr, modulo `NormalSubgroupGCROfGCR` (`isGCompletelyReducible_of_closure_union_of_isTorus_commute`); `G`-cr iff `N`-cr for abstract subgroups of a closed normal `N`, and for `N = [G, G]`, modulo `GCRIffNormalSubgroupCR` (`isGCompletelyReducible_map_pull_iff_of_normal`, `isGCompletelyReducible_map_pull_derivedIdeal_iff`). |
| `ReductiveCentralizer` | `C_G(J)°` reductive for `G`-cr `J` and `G` connected reductive (`isReductive_centralizerIdentity_of_isGCompletelyReducible`; closed form `isReductive_centralizerIdentity_of_cited`), derived from `CentralizerGCROfGCR` and `IdentityComponentReductiveOfGCR`, and `Lie(C_G(J)_red) = Lie(C_G(J)°)`. |
| `NormaliserProduct` | For `G` reductive, `X` `G`-cr and `M` reductive with `C_G(X)° ≤ M ≤ N_G(X)`, an `M`-cr `Y ≤ M(k)` gives `XY` `G`-cr (`isGCompletelyReducible_sup_of_normalizer`); if `M ≤ C_G(X)`, `XY` `G`-cr gives `Y` `M`-cr (`isGCompletelyReducible_of_sup_of_le_centralizer`); compare Bate–Martin–Röhrle 2008, Prop. 3.9, and Bate–Martin–Röhrle–Tange 2010, Prop. 6.1. |
| `CitedLinearlyReductive` | Cited results of Bate–Martin–Röhrle 2005 (Cor. 3.21, 3.22, Ex. 3.23–3.24) as named hypotheses: `CentralizerLinearlyReductiveCR` (for `S` linearly reductive acting on connected reductive `G`, `C_G(S)°` is reductive and a closed subgroup of it is `C_G(S)°`-cr iff `G`-cr), `LeviSubgroupCR` (the same for Levi subgroups), `FixedPointsFiniteOrderCR` (the same for `C_G(σ)°`, `σ` of finite order prime to `p`); hence these subgroups are `G`-hereditary (`isGHereditary_centralizerActionIdentity_of_cited`, `isGHereditary_dynamicLevi_of_cited`, `isGHereditary_fixedIdentity_of_cited`). |
| `Hereditary` | `G`-hereditary closed subgroups (`IsGHereditaryHom`, `IsGHereditary`): reductive, and a closed connected subgroup is `K`-cr iff `G`-cr; the derived subgroup of a connected `G`-hereditary subgroup is `G`-hereditary, modulo `GCRIffNormalSubgroupCR` (`isGHereditaryHom_derived`). |
| `DoubleCentraliser` | `C_G(S)` is closed with `[C_G(S) : C_G(S)°]` finite; the double centraliser `D = C_G(C_G(H))` of a `G`-cr `H` is `G`-cr and lies in every `P_λ ⊇ H` (`isGCompletelyReducible_doubleCentralizer`, `doubleCentralizer_le_parSubgroup`), `[C_G(S) : C_G(S)°]` as the index of the identity component of `A ⧸ I(C_G(S))` (`relIndex_centralizerIdentity_eq_index`); `G°`-cr iff `G`-cr modulo `GCRIffFiniteIndexSubgroupCR` (`isGCompletelyReducible_map_pull_identityComponentIdeal_iff`). |
| `UnipotentCentraliser` | Unipotent elements of `C_G(H)` (`unipotent_mem_centralizerIdentity_and_not_dvd_relIndex`) modulo `MalleTestermanBorelCover`, `MalleTestermanBorelTits`: for `H` `G`-cr, unipotent elements of `C_G(H)` lie in `C_G(H)°` (`killsIdeal_centralizerIdentityIdeal_of_isUnipotentPoint`) and `p ∤ [C_G(H) : C_G(H)°]` (`not_dvd_relIndex_centralizerIdentity`); generally, if the unipotent points of `G` lie in `G°` then `p ∤ [G : G°]` (`not_dvd_index_identityComponent`, via: a semisimple `s` with `s^p ∈ G°` lies in `G°`); `p ∤ [D : D°]` for `D = C_G(C_G(H))` (`not_dvd_relIndex_doubleCentralizer`). |
| `CommutingProducts` | The property `(∗)` that products of commuting closed `G`-cr subgroups are `G`-cr (`CommutingProductGCR`, connected form `CommutingConnectedProductGCR`); `(∗)` for connected subgroups implies `(∗)` (`commutingProductGCR_of_connected`, modulo `NormalSubgroupGCROfGCR`, `CentralizerGCROfGCR`, `GCROfNormalGCRFiniteQuotient` and Malle–Testerman 6.10, 17.10 via Lemma 6.1); a reduced closed subgroup with reductive identity component is reductive (`isReductive_quotient_of_isReductive_identityComponent`), so `C_G(X)` is reductive for `G`-cr `X` (`isReductive_quotient_vanishingIdeal_centralizer`); `C_G(X)`-cr implies `G`-cr (Bate–Martin–Röhrle 2008, Cor. 3.10, `isGCompletelyReducible_map_pull_of_centralizer`) and, under `(∗)`, the converse (`isGCompletelyReducible_quotient_of_commutingProductGCR`). |
| `CitedProducts` | Named hypothesis `ProductCRViaIsogeny` (Bate–Martin–Röhrle 2008, Def. 4.1 and Lemma 4.2, second assertion): a connected reductive `X ≤ G` is `G`-cr iff every connected projection `π_C(X)` is `H_C`-cr. |
| `CommutingReductive` | The product of two commuting connected closed subgroups is connected and closed (`isDomain_vanishingIdeal_sup`), and reductive if both are (`isReductive_vanishingIdeal_sup_of_commute`; via `commute_of_isReductive_of_isUnipotent` and `isSemisimplePoint_of_central`: central points of a connected reductive group are semisimple). |
| `SurjectiveCR` | A surjective homomorphism `π` of connected groups maps `U_λ` onto `U_{π∘λ}` (`exists_uniSubgroup_kPointsPullHom_eq`). If `π(X)` is `G'`-cr and `ker π` is finite then `X` is `G`-cr (`isGCompletelyReducible_of_map_of_finite_ker`), with no citation; compare Bate–Martin–Röhrle 2008, Lemma 2.7(ii). |
| `SimpleFactorCR` | Complete reducibility and simple factors: `π_C(X)` as a connected closed subgroup of `H_C` (`exists_ideal_connectedProjectionInFactor`); a non-`G`-cr connected reductive `X` has a non-`H_C`-cr projection (`exists_not_isGCompletelyReducible_connectedProjection`); reduced reductive normal subgroups are `G`-hereditary (`isGHereditary_of_normal`, modulo `GCRIffNormalSubgroupCR`); `(∗)` passes to connected `G`-hereditary subgroups (`commutingConnectedProductGCR_of_isGHereditary`), and holds for `G` iff for every `H_C` (`commutingConnectedProductGCR_iff_simpleFactors`, modulo `GCRIffNormalSubgroupCR`, `ProductCRViaIsogeny`, `IdentityComponentReductiveOfGCR`). |
| `MathlibBridge` | Agreement of library notions with Mathlib's (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation). |

### Further modules

One line each; the header of each file gives the statements and any cited hypotheses.

**`AlgGroups/Foundations`**

| Module | Contents |
|---|---|
| `ClassicalForms` | Standard forms for the classical groups, and linear algebra of quadratic forms. |
| `ClassicalGroups` | The classical groups `SL(V)`, `Sp(V, ω)`, `O(V, q)`, `SO(V, q)` as closed subgroups of `GL(V)`. |
| `MatrixGroup/Curves` | Polynomial curves in a matrix group: tangent vectors, the Lie upper bound, identity component. |
| `NormalForms` | Normal forms of alternating and quadratic forms; symplectic transvections generate `Sp(V, ω)`. |

**`AlgGroups/RootData`**

| Module | Contents |
|---|---|
| `ChainPairing` | Pairing in the `A₂` configuration. |
| `ClassicalRoots` | Classical root systems `B_n`, `C_n`, `D_n` in `ℤ^n`. |
| `CorootRatioThree` | Coroot length ratio `3` forces rank at most `2`. |
| `CorootSaturation` | Coroots of a base of a simply connected root datum span a saturated sublattice. |
| `G2Roots` | Roots of a reduced root pairing with a `G₂` base. |
| `LeviSubsystems` | Levi (node-subset) subsystems of the exceptional Dynkin diagrams. |
| `RootLength` | Root lengths and Weyl-group transitivity on roots of a given length. |

**`AlgGroups/Structure`**

| Module | Contents |
|---|---|
| `BialgEquivTransport` | Transport of structure along a bialgebra isomorphism between different rings. |
| `CitedGaribaldi` | Cited result: the invariant bilinear form on `Lie G` (Garibaldi). |
| `CitedIsogeny` | A central isogeny from a simply connected group (cited). |
| `CitedIsomorphism` | The isomorphism theorem for simply connected groups (cited). |
| `DerivedGroupType` | The derived group of a group of Dynkin type `t` is semisimple of type `t`. |
| `DerivedSemisimple` | The derived group of a connected reductive group is semisimple. |
| `DimRootBound` | Dimension bounds from the root system. |
| `E8Form` | The Weyl-invariant form of a simply connected group of type `E₈`. |
| `G2RootData` | `G₂` root data of groups. |
| `ImageReductive` | Homomorphic images of connected reductive groups are reductive. |
| `LeviComponentType` | Levi subgroups whose derived group has a prescribed type inside one simple factor. |
| `LeviRootDatum` | Sub-bases of root data cut out by a sub-diagram. |
| `RankTwoSubgroup` | Reductive subgroups of rank two of the groups of type `A₂` and `B₂`. |
| `ReductiveInParabolic` | Reductive subgroups of parabolic subgroups. |
| `SimplyConnectedDetOne` | Semisimple groups with unimodular Cartan matrix are simply connected. |
| `SubgroupClassSurjective` | Closed connected subgroups and surjective bialgebra maps. |
| `SubgroupCorootLength` | Coroot lengths of a simple subgroup measured by the Weyl-invariant form of `G`. |
| `SubgroupCorootRatio` | No coroot length ratio `3` in a simple subgroup of rank at least `3`. |
| `SubgroupRankBound` | Rank bounds for closed subgroups. |
| `SubtorusForm` | The Weyl-invariant form on the cocharacters of a subtorus. |
| `TorusIndependence` | Independence of the maximal torus: transport of the root set along conjugation. |
| `TorusIndependenceSemisimple` | Independence of the maximal torus for semisimple groups. |
| `Classical/BlockSubgroups` | Block subsystem subgroups of `Sp_{2(a+b)}`: `H = (Sp_{2a} × Sp_{2b})° ⊆ G = Sp_{2(a+b)}°`. |
| `Classical/BlockSubgroupsB` | Block subsystem subgroups of `SO_{2(a+b)+1}`: `H = (SO(V_1) × SO(V_2))° ⊆ G = SO_{2(a+b)+1}`. |
| `Classical/BlockSubgroupsBReductive` | `H = (SO(V_1) × SO(V_2))° ⊆ SO_{2(a+b)+1}` is reductive (`a, b ≥ 2`, every characteristic). |
| `Classical/BlockSubgroupsReductive` | `H = (Sp(V_1) × Sp(V_2))°` is reductive. |
| `Classical/BlockSubgroupsSO` | Block subsystem subgroups of `SO_{2(a+b)}`: `H = (SO(V_1) × SO(V_2))° ⊆ G = SO_{2(a+b)}`. |
| `Classical/BlockSubgroupsSOReductive` | `H = (SO(V_1) × SO(V_2))°` is reductive (`a, b ≥ 2`). |
| `Classical/DiagonalSL2` | Diagonal images of `SL₂` in classical groups. |
| `Classical/FlagLevels` | Levels of the flag cocharacters `λ_m`. |
| `Classical/FlagLie` | Level 1 of `Lie(U_λ)` for the flag cocharacter of `SO_{2n}`, `SO_{2n+1}`. |
| `Classical/FlagParabolics` | Parabolics and Levis of isotropic flags in `Sp°`, `SO_{2n}`, `SO_{2n+1}`. |
| `Classical/FlagUnipotent` | The unipotent radical `U_λ` of the flag parabolic of `Sp°`, `SO_{2n}`, `SO_{2n+1}`. |
| `Classical/GLInSO` | Diagonal cocharacters and `GL_n(k)` in `SO_{2n}`, `SO_{2n+1}`. |
| `Classical/GLInSp` | Cocharacters of matrix groups in diagonal form, and `GL_n(k) ⊆ Sp_{2n}°(k)`. |
| `Classical/Linear` | `GL_n` and `SL_n`: connected, reductive, maximal torus, type `A_{n-1}`; `SL_n` is simply connected. |
| `Classical/Orthogonal` | `SO_{2n}` and `SO_{2n+1}`: torus and root curves. |
| `Classical/OrthogonalMaxTorus` | The diagonal torus of `SO_{2n}` and `SO_{2n+1}` is a maximal torus. |
| `Classical/OrthogonalReductive` | `SO_{2n}` and `SO_{2n+1}` are reductive. |
| `Classical/OrthogonalReductiveChar2` | `SO_{2n+1}` is reductive in characteristic 2. |
| `Classical/OrthogonalRoots` | The roots of `SO_{2n}` and `SO_{2n+1}`, in every characteristic. |
| `Classical/OrthogonalSmall` | `SO_{2n}` for small `n`: `SO_2` is a torus, `SO_4` has type `A₁ × A₁`, `SO_6` has type `D_3 = A_3`. |
| `Classical/OrthogonalType` | `SO_{2n}` has Dynkin type `D_n` and `SO_{2n+1}` has type `B_n`. |
| `Classical/Symplectic` | The symplectic group `Sp_{2n}`: identity component, torus and root curves. |
| `Classical/SymplecticConnected` | `Sp(V, ω)` is connected. |
| `Classical/SymplecticReductive` | `Sp°` is reductive with maximal torus the diagonal torus. |
| `Classical/SymplecticRoots` | Roots of `Sp_{2n}`: `Lie(Sp°) ⊆ sp` and `Φ(Sp°, T) = Φ_C`. |
| `Classical/SymplecticType` | `Sp_{2n}°` has Dynkin type `C_n` and is simply connected. |
| `Classical/Types` | The Dynkin types of `GL(V)`, `SL(V)`, `Sp(V, ω)` and `SO(V, q)`, for every form and every maximal torus. |
| `Disconnected/TorusData` | Maximal tori `S ≤ T` of `C_G(J)°` and `G`, `G` possibly disconnected. |
| `Disconnected/WeylDatum` | A finite group acting on a root datum. |
| `Dynamic/ScalarExtension` | The dynamic subgroups under extension of the base field. |
| `Isogeny/ConnectedCosets` | Connected subgroups and finite sets of cosets. |
| `Lie/RootBracket` | Root elements acting on root vectors. |
| `Lie/RootFormValue` | The value of an invariant form on a root pair. |
| `Lie/SubgroupRootHomogeneous` | Root elements of a reductive subgroup in terms of the root groups of the ambient group. |
| `Lie/TwoRootFixed` | Fixed vectors in a two-dimensional sum of root spaces `𝔤_β ⊕ 𝔤_{β+α}`. |
| `MatrixGroup/AdMatrix` | `Ad` of a matrix group is conjugation of matrices. |
| `MatrixGroup/ChangeOfBasis` | A change of basis of `k^n` as an isomorphism of matrix groups. |
| `MatrixGroup/DynamicBlocks` | Dynamic parabolics, Levis and unipotent radicals of matrix groups: block form. |
| `MatrixGroup/RootDatumOfModel` | The root datum of a group whose roots match a classical model. |
| `MatrixGroup/RootSpaces` | Root spaces of a matrix group containing a diagonal torus. |
| `MatrixGroup/TypeA` | Type `A_n` from weights `χ_0, …, χ_n` whose differences are the roots; independence of the maximal torus. |
| `MatrixGroup/WeightTorus` | Diagonal tori of matrix groups from a weight map. |
| `RootDatum/BaseConjugacy` | Any two bases of a root datum are conjugate under the Weyl group. |
| `RootDatum/CorootOfRoots` | Coroots are determined by the root set. |
| `RootSubgroups/CommutatorUnit` | The commutator of two root subgroups with a single sum root. |
| `RootSubgroups/G2Calculus` | Root elements in Levi subgroups, and the `G₂` subgroup `⟨α^∨(ζ), n_α(1)⟩`. |
| `RootSubgroups/WeylAction` | The action of `N_G(T)(k)` on the root subgroups. |
| `RootSubgroups/WeylElements` | The Weyl elements `n_α(t)` and their squares. |
| `RootSubgroups/WeylS3` | The subgroup `⟨α^∨(ζ), n_α(1)⟩ ≅ S₃` in characteristic `2`. |
| `SimpleFactors/FactorLie` | Root spaces of a component lie in the Lie algebra of its simple factor. |
| `SimpleFactors/OfType` | If `G` has canonical Dynkin type `t`, every simple factor of `G` has type `t`. |
| `SimpleFactors/Simple` | A group of canonical Dynkin type has one simple factor; if its centre is finite, its radical is trivial (`radicalPoints_eq_bot_of_finite`) and its closed connected normal subgroups are `1` and `G` (`IsOfDynkinType.eq_bot_or_eq_top_of_normal`). |
| `SimpleFactors/FactorSimple` | A simple factor, as a group in its own right, is simple: its closed connected normal subgroups are trivial or everything (`simpleFactor_eq_bot_or_eq_top_of_normal`), and it is perfect (`derivedPoints_simpleFactor_eq_top`). |
| `SimpleFactors/RankOneCover` | A perfect connected reductive group whose maximal tori have dimension at most one is the image of `SL₂` on `k`-points (`exists_sl2_surjective_of_finrank_charLattice_le_one`). |
| `SimpleFactors/ProjectionCentralizer` | Projections to a simple factor preserve centralising a torus. |
| `SimpleFactors/ProjectionFixed` | Fixed points and parabolics under the projection to a simple factor. |
| `SimpleFactors/ProjectionReductive` | Connected projections of reductive subgroups are reductive. |
| `Transporter/LeadingTerm` | Leading terms of the fixed points of `R_u(P_λ)`. |
| `Transporter/LiftNoMultiple` | Lifting fixed vectors of a weight without large multiples. |

**`CompleteReducibility`**

| Module | Contents |
|---|---|
| `BialgEquivTransportCR` | Transport of complete reducibility along a bialgebra isomorphism. |
| `BlockReductivePair` | `(Sp_{2(a+b)}°, (Sp_{2a} × Sp_{2b})°)` is a reductive pair (given the cited Lemma 3.9). |
| `BlockReductivePairB` | `(SO_{2(a+b)+1}, (SO_{2a} × SO_{2b+1})°)` is a reductive pair (given the cited Lemma 3.9). |
| `BlockReductivePairSO` | `(SO_{2(a+b)}, (SO_{2a} × SO_{2b})°)` is a reductive pair (given the cited Lemma 3.9). |
| `CitedClassical` | Cited: complete reducibility in `Sp(V)` and `SO(V)` (named hypotheses). |
| `CitedCommuting` | Commuting complete reducibility subgroups (cited). |
| `CitedEpiCR` | `G`-complete reducibility under an isogeny (cited). |
| `CitedExistence` | Existence of simply connected groups, and `F₄` by folding `E₆` (cited). |
| `CitedIrreducible` | `G`-complete reducibility and irreducibility in `C_G(S)` (cited). |
| `CitedIsogenyCR` | `G`-complete reducibility under a central isogeny (cited). |
| `CitedSeparability` | Separability and reductive pairs (cited). |
| `CitedSubgroupStructure` | Subgroup structure and complete reducibility (cited). |
| `ClassicalGCR` | `G`-complete reducibility in the classical groups, in terms of `V = k^n`. |
| `LeviConjugate` | A `G`-cr subgroup of `P_c(k)` is `U_c(k)`-conjugate into `L_c(k)` (`exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible`). |
| `SpecialLinearCR` | `SL_n` is reductive for any finite index type; a closed subgroup of `SL_n` is `SL_n`-cr iff it is `GL_n`-cr, iff `k^n` is semisimple (`sl_iff`, `isCRInClosed_slGroupIdeal_iff`). No cited input. |
| `DescentLevi` | Descent of conjugacy into a Levi subgroup. |
| `FlagVarietyCharts` | Charts of `(G/P_λ)^J` at its rational points. |
| `FlagVarietyComponents` | The connected components of `(G/P_λ)^J`. |
| `FlagVarietyPoints` | Rational points of `G/P_λ` and completely reducible subgroups fixing them. |
| `FlagVarietySmooth` | Smoothness of `(G/P_λ)^J`. |
| `IrreducibleCocharForm` | Irreducibility in a closed subgroup, in cocharacter form. |
| `NonDescendingWitness` | Witnesses that a subgroup is not `G`-descending hereditary. |
| `OptimalCocharacterDisc` | Kempf's optimal cocharacters for `G` reductive, possibly disconnected. |
| `OverSubfield` | `G`-complete reducibility over a subfield. |
| `PPowFixed` | The `p`-map on weight vectors fixed by a `G`-completely reducible subgroup. |
| `SimpleFactorIrreducible` | The simple factors of a connected reductive group have irreducible root systems. |
| `SimpleFactorType` | The simple factor `H_C` is connected reductive of type `simpleFactorType b C`. |
| `SimplyConnectedOfTypeConcrete` | `Sp_{2n}°` satisfies `IsSimplyConnectedOfType` (type `C_n`). |
| `SimplyConnectedOfTypeDetOne` | The derived group of a group of type `G₂`, `F₄` or `E₈` is simply connected of that type. |
| `TorusWeylCR` | Complete reducibility of `⟨t, w⟩` for `t` in a maximal torus and `w` in its normaliser. |

**`AlgGroups`**

| Module | Contents |
|---|---|
| `LinearAlgebra/TransvectionSubspace` | Subspaces and transvections. |

## Main results

### Structure theory

Here `k` is an algebraically closed field and `G = Spec A` is a connected affine algebraic group
over `k`, that is, `A` is a commutative Hopf algebra of finite type over `k` and a domain. Closed
subgroups are given by Hopf ideals of `A`.

- **Maximal tori are conjugate** under `G(k)` (`maximalTori_conjugate`,
  `maximalTori_conjugate_closedSubgroupScheme`).
- **Every semisimple element of `G(k)` lies in a maximal torus**
  (`exists_maximalTorus_mem_of_isSemisimple`).
- **Maximal tori are self-centralising in reductive groups**
  (`centralizerIdeal_maximalTorus_eq_self`): `C_G(T) = T` as subgroup schemes.
- **Centralisers of finite abelian subgroups**
  (`isReductive_centralizer_identityComponent_of_finite`,
  `isReductive_centralizer_of_elementaryAbelian`): if `G` is reductive and `E` is a finite abelian
  subgroup of `G(k)` of order prime to `char k`, then `C_G(E)°` is reductive. `E` is not assumed to
  lie in a torus. More generally `(G^Γ)°` is reductive for a finite abelian group `Γ` of order
  prime to `char k` acting on `G` (`isReductive_fixedPoints_action`).
- **The centre and maximal tori:** an element of `G(k)` in every maximal torus is central
  (`mem_center_of_forall_maximalTorus_mem`). For `G` reductive the centre is contained in every
  maximal torus as a subgroup scheme (`centerScheme_le_maximalTorus`), and an element of `G(k)` is
  central if and only if it lies in every maximal torus (`center_kPoints_eq_iInter_maximalTori`).
- **Levi subgroups and the Weyl group** (`leviParabolicOrderIso`): for `G` reductive with maximal
  torus `T` and `W = N_G(T)/T`, the map `L ↦ N_L(T)/T` is an isomorphism of ordered sets from the
  Levi subgroups containing `T` to the parabolic subgroups of `W`. Two such Levi subgroups are
  conjugate in `G` if and only if their images are conjugate in `W`
  (`isLeviIdeal_conj_iff_leviWeyl_conj`).
- **The radical of a reductive group** is the reduced identity component of its centre, and is a
  torus (`radicalIdeal_eq_identityComponent_center`, `radical_isTorus_and_le_centerScheme`).
- **Roots:** root spaces are one-dimensional (`finrank_pdWeightSpace_eq_one_of_mem_rootSet`), the
  only roots proportional to `α` are `±α` (`eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq'`), and every
  root has a reflection in `W` (`hasReflections`).
- **Root subgroups** (`Structure/RootSubgroups`): for every cocharacter `λ`, `k[U_G(λ)]` is a
  polynomial ring in generators of positive `λ`-degree (`exists_algEquiv_mvPolynomial_dynamicUnipotent`,
  any characteristic). For a root `α` of a connected reductive `G`, `U_α := C_α ∩ U_G(λ)` satisfies
  `Lie U_α = 𝔤_α` (`pointDerivationKill_rootSubgroupIdeal`), there is a Hopf isomorphism
  `x_α : 𝔾ₐ ≅ U_α` (`rootSubgroupBialgEquiv`) with `t x_α(a) t⁻¹ = x_α(α(t) a)`
  (`torusPt_mul_rootPt_mul_inv`), and the roots defined by root subgroups in `MaximalTorus` are exactly
  the weight roots (`roots_eq_image_rootSet`). Multiplication `∏_{⟨α,λ⟩>0} U_α → U_G(λ)` is an
  isomorphism for any order of the factors (`prodComorph_bijective`, `existsUnique_prodPt_eq`), and
  for roots `β ≠ ±α`, `[x_α(a), x_β(b)] = ∏ x_γ(f_γ(a,b))` where every monomial `a^i b^j` of `f_γ` has
  `i, j > 0` and `iα + jβ = γ` (`commutator_rootPt`).
- **The homomorphism `φ_α : SL₂ → G`** (`exists_sl2Hom`, `Structure/RootSubgroups/SL2Diff`): for a
  root `α` and a cocharacter `γ` realising `α^∨`, there are `c ≠ 0` and a Hopf algebra map
  `φ^* : k[G] → k[SL₂]` with `φ(x(a)) = x_α(a)`, `φ(y(b)) = x_{-α}(cb)`, `φ(diag(t,t⁻¹)) = γ(t)`, and
  `dφ` sends `E, F, H` to `e_α`, `c·e_{-α}`, `dγ(1)`. On the way: the rank-one Bruhat decomposition on
  `k`-points (`rankOne_bruhat`), the Steinberg relation `x_α(a) x_{-α}(b) = x_{-α}(b/(1+ab)) α^∨(1+ab)
  x_α(a/(1+ab))` (`rootPt_mul_steinY`), and the differential of `Ad` (`AdR_toDualAlgHom`).
- **The types of the classical groups** (`Structure/Classical/Types`), over an algebraically closed field of
  any characteristic, for every maximal torus. `GL_{n+1}` and `SL_{n+1}` have type `A_n`
  (`isOfDynkinType_gl_of_isMaxTorus`, `isOfDynkinType_sl_of_isMaxTorus`). For every nondegenerate
  alternating form `ω` on `k^{2m}`, `m ≥ 1`, `Sp(ω)` is connected reductive and simply connected of type
  `C_m` (`isDomain_sp`, `isReductive_sp`, `isOfDynkinType_sp_of_card`, `isSimplyConnected_sp_of_card`). For
  every nonsingular quadratic form `q`, `SO(q)` is reductive (`isReductive_so`), of type `D_m` in dimension
  `2m ≥ 4` and `B_m` in dimension `2m + 1 ≥ 3` (`isOfDynkinType_so_even`, `isOfDynkinType_so_odd`; here
  `D_2` means `A_1 × A_1`). In low rank, `Sp_2` and `SO_3` have type `A_1`, `Sp_4` type `B_2`, `SO_6` type
  `A_3`, and `SO_2` has no roots.
- **Dynkin classification of finite Cartan matrices**
  (`Matrix.IsFiniteCartan.existsUnique_canonical_type`, `rootPairing_existsUnique_canonical_type`):
  every indecomposable finite Cartan matrix is permutation-equivalent to a unique canonical Dynkin
  type (`A_n` with `n ≥ 1`, `B_n` with `n ≥ 2`, `C_n` with `n ≥ 3`, `D_n` with `n ≥ 4`, `G_2`,
  `F_4`, `E_6`, `E_7`, `E_8`), with explicit determinants (`SimpleDynkinType.det_cartanMatrix`) and
  characterisations of bad, torsion, and very good primes via highest root/coroot coefficients
  (`isBadPrime_iff_exists_dvd_highestRootCoeff`,
  `isTorsionPrime_iff_exists_dvd_highestCorootCoeff`,
  `isVeryGoodChar_iff_isGoodChar_and_not_dvd_det`).
- **Root datum of a reductive group** (`reductiveRootDatum`): every connected reductive group `G`
  with maximal torus `T` carries a reduced Mathlib `RootDatum` on `(X(T), Y(T))`.
- **Borel–de Siebenthal and Herpel's lemma** (`herpel_lemma_rootDatum`,
  `herpel_lemma_coroot_rootDatum`, `herpel_lemma`, `herpel_lemma_coroot`): for any connected
  reductive group `G` (or reduced `RootDatum`) and any prime `p` that is very good for `G`,
  neither `X(T)/ℤΨ` nor `Y(T)/ℤΨ^∨` has `p`-torsion for any closed subsystem `Ψ ⊆ Φ`. More
  precisely, `p` is not a torsion prime of `G` if and only if `Y(T)/ℤΨ^∨` has no `p`-torsion for
  every closed subsystem `Ψ ⊆ Φ` (`not_isTorsionPrimeRootDatum_iff_no_closed_coroot_p_torsion`).
- **Centre of the derived subgroup** (`derived_center_divisibility`,
  `card_centerDerived_dvd_rootQuot_of_finite`, `card_centerDerived_dvd_det`,
  `not_dvd_centerDerived_of_isVeryGood`): for a connected reductive group `H` with maximal torus
  `T`, the derived subgroup `[H, H]` is connected semisimple, its centre `Z([H, H])(k)` is finite,
  and `|Z([H, H])(k)|` divides the order of the torsion subgroup of `X(T)/ℤΦ` (hence divides
  `|X(T)/ℤΦ|` when finite, and divides `|det C|`).
- **Steinberg's theorem on torsion primes** (`steinberg_torsion_primes_tfae`,
  `centralizer_component_injects_corootQuot`, `centralizer_connected_of_no_p_torsion`,
  `finiteAbelianPSubgroup_contained_in_maxTorus_of_not_isTorsionPrime`,
  `finiteAbelianPSubgroup_connected_centralizer_of_not_isTorsionPrime`,
  `exists_finiteAbelianPSubgroup_not_in_maxTorus_of_isTorsionPrime`): for a connected reductive
  group `G` over an algebraically closed field `k` and a prime `p ≠ char k`, the following are
  equivalent: (1) `p` is not a torsion prime of `G`; (2) `Y(T)/ℤΨ^∨` has no `p`-torsion for every
  closed subsystem `Ψ ⊆ Φ`; (3) every finite abelian `p`-subgroup of `G(k)` is contained in a
  maximal torus; (4) every finite abelian `p`-subgroup of `G(k)` has connected centraliser. Also
  instantiated for very good primes (`finiteAbelianPSubgroup_contained_in_maxTorus_of_isVeryGood`,
  `finiteAbelianPSubgroup_connected_centralizer_of_isVeryGood`).
- **Normalisers of Levi subgroups** (`exists_eq_mul_of_mem_leviNormalizer`,
  `mem_leviNormalizer_iff_mem_normalizer`, `leviNormalizerQuotEquiv`,
  `le_of_forall_mem_leviNormalizer`, `leviNormalizer_le_iff`, `exists_leviNormalizer_le_conj_iff`,
  `exists_conj_isLeviIdeal_le`): for a connected reductive group `G` with maximal torus `T` and a
  Levi subgroup `L ⊇ T`, `N_G(L) = L·(N_G(L) ∩ N_G(T))`; an element of `N_G(T)` normalises `L` iff
  its image in `W` normalises `W_L`; `N_G(L)(k)/L(k) ≅ N_W(W_L)/W_L` (so it is finite); every
  connected closed subgroup normalising `L` lies in `L` (`N_G(L)° = L`); for Levi subgroups
  `L₁, L₂ ⊇ T`, `N_G(L₁) ≤ N_G(L₂)` iff `W_{L₁} ≤ W_{L₂}` and `N_W(W_{L₁}) ≤ N_W(W_{L₂})`, and
  `N_G(L₁)` lies in a conjugate of `N_G(L₂)` iff the same holds for `W_{L₁}` and some `W`-conjugate
  of `W_{L₂}`. Every Levi subgroup is conjugate to one containing `T`.
- **Centralisers of `p`-subgroups for very good `p`** (`finite_fundamentalGroup_and_card_dvd_det`,
  `not_dvd_fundamentalGroup_derived_of_isVeryGood`, `rootsTrivialOnClosed_of_isVeryGood`,
  `isLeviIdeal_centralizerIdentityIdeal`, `mem_leviNormalizer_centralizerIdentityIdeal_of_mem_normalizer`,
  `centralizer_isLevi_and_normalizer_le_of_isVeryGood`): for a root datum, `Ω/X` is finite of order
  dividing the Cartan determinant (`RootDatumFundamentalGroup`); if `p` is very good for a connected
  reductive group `G` then `p ∤ |Ω'/X(T')|` for a maximal torus `T'` of `[G,G]`. If `E ≤ T(k)` and the
  roots trivial on `E` satisfy `Φ_E = Φ ∩ ℚΦ_E`, then `C_G(E)°` is a Levi subgroup `C_G(λ)`. For `p`
  very good and `E ≤ T(k)` a finite `p`-subgroup, `C_G(E)` is a Levi subgroup containing `T`, it is
  proper iff `E` is non-central, and `N_G(E) ≤ N_G(C_G(E))`.
- **Centres of Levi subgroups** (`subgroupCentre_killSubgroup_eq_torusKernel`, `torusKernelEquivHom`,
  `natCard_centrePTorsion_eq_pow_finrank`, `eq_of_centrePTorsion_le_subgroupCentre`,
  `centralizer_centrePTorsion_eq_killSubgroup_of_isVeryGood`): for a Levi subgroup `L ⊇ T` of a connected
  reductive group `G`, `Z(L) = ⋂_{α∈Φ_L} ker α ≤ T`, whose group of points is `Hom(X/ℤΦ_L, kˣ)`; for a prime
  `p ≠ char k`, `Z(L)_p` has `|Hom(X/ℤΦ_L, ℤ/p)|` elements, i.e. `p^r` with `r` the rank of `X/ℤΦ_L` when
  `X/ℤΦ_L` has no `p`-torsion. If `p` is very good and `L ≠ G`, then `Z(L)_p ≠ 1` and `C_G(Z(L)_p) = L`.
- **The quotient by the centre** (`exists_isCentreQuotient`, `IsCentreQuotient.isReductive`,
  `IsCentreQuotient.isMaxTorusIdeal_pushIdeal`, `IsCentreQuotient.leviIdealEquiv`,
  `IsCentreQuotient.map_leviNormalizer_pushIdeal`, `IsCentreQuotient.weylEquiv`,
  `IsCentreQuotient.isVeryGoodCharGroup`): there is a surjective homomorphism `π : G → G'` with kernel `Z(G)`
  on `k`-points, and any such `G'` is connected reductive; `π` maps maximal tori to maximal tori, gives a
  bijection between Levi subgroups with `π⁻¹(π(L)) = L` and `π(N_G(L)) = N_{G'}(π(L))`, and an isomorphism of
  Weyl groups. Roots of `G'` pull back to positive multiples of roots of `G` (only point-level data is used,
  so `B_n` and `C_n` may be exchanged in characteristic 2), and a prime very good for `G` is very good for `G'`.

### Complete reducibility and dynamic subgroups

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
  the hypothesis `DynamicParabolicsReduced` for the two complete-reducibility statements. This
  hypothesis holds for `G` reduced of finite type (`dynamicParabolicsReduced_of_isReduced`).
- **Relative complete reducibility with respect to `G` is `G`-complete reducibility**
  (`isRelativelyGCompletelyReducible_top_iff`), and relative complete reducibility is invariant
  under conjugation by points of `K` (`isRelativelyGCompletelyReducible_conj_iff`).
- **Conjugacy of R-Levi subgroups** (`leviConjugacy_of_isReductive`): let `G` be reductive, not
  necessarily connected, over an algebraically closed field, and `K` a closed subgroup scheme. If
  `λ, μ ∈ Y(K)` and `P_λ = P_μ`, then `L_{u·λ} = L_μ` for some `u ∈ U_λ ∩ K`. For `K = G`, any two
  R-Levi subgroups of an R-parabolic subgroup are conjugate under `U_λ`
  (`exists_dynamicUnipotent_dynamicLevi_conj_eq`). `K` is not assumed to be reductive.
- **Unipotent radicals** (`unipotentRadicalOfPoints_dynamicParabolic`,
  `dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`): over an algebraically closed
  field, `R_u(P_λ) = U_λ` for `G` reductive, not necessarily connected. If `K` is a reductive closed
  subgroup of an affine algebraic group `G` and `λ ∈ Y(K)`, then `R_u(P_λ(K)) = U_λ ∩ K`.
- **Lemma 2.6(ii) of the relative complete reducibility paper**
  (`isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical`): for `G` and `K` reductive,
  `H` is relatively `G`-completely reducible with respect to `K` if and only if, for every
  `λ ∈ Y(K)` with `H ≤ P_λ`, there is `u ∈ R_u(P_λ(K))` with `H ≤ L_{u·λ}`. With `U_λ ∩ K` in place
  of `R_u(P_λ(K))` this holds for every closed subgroup scheme `K` (`LeviConjugacyImpliesUnipotentConjCondition`,
  `isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive`).
- **Lemma 6.2 of Bate–Martin–Röhrle**, over an algebraically closed field: part (i) when `λ(k*)` and
  `μ(k*)` commute (`BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute`); part (ii), that the R-parabolic subgroups contained in
  `P_λ` are the groups `P_μ(L_λ) ⋉ U_λ` (`BMR.parabolicsInParabolic_description`, `G` reductive); part (iii), the
  factorisation of `P ∩ Q` (`BMR.parabolicIntersection_decomposition`, any affine algebraic group) and of `R_u(P ∩ Q)`
  (`unipotentRadical_parabolicIntersection_decomposition`, `G` reductive).
- **`GL_n`-complete reducibility is semisimplicity** of the natural representation
  (`GL.isGCompletelyReducible_iff_isSemisimpleRepresentation`), over any field, with cocharacters
  defined over that field.

## Definitions that involve a choice

- A *Levi subgroup* is a subgroup `L_G(λ)` for a cocharacter `λ` of `G` (`IsLeviIdeal`).
- A *parabolic subgroup* of `W` is a subgroup generated by the reflections in a subset of the simple
  roots for some choice of positive roots. Equivalently it is the stabiliser in `W` of an element
  of `Y(T)`.
- `IsReductive K G`: `G` is affine and smooth over the field `K`, and every smooth connected normal
  unipotent closed subgroup scheme of `G` over the algebraic closure is trivial. `G` is not
  required to be connected, as in Bate–Martin–Röhrle.
- `IsUnipotent K G`: `G` embeds as a closed subgroup scheme in the upper unitriangular matrices.
- Relative `G`-irreducibility: Definition 2.1 of the relative complete reducibility paper says
  "`H` is not contained in any subgroup `P_λ` with `λ ∈ Y(K)`". Read literally this never holds,
  since `λ = 0` gives `P_λ = G` (`not_forall_notLE_dynamicParabolic_cocharacter`). The library
  formalises the intended condition, `H ≤ P_λ` implies `P_λ = G`.

## Limitations

- **Structure theory is partial.** It is restricted to algebraically closed fields, and most of it
  to connected groups. While a connected reductive group now carries a Mathlib `RootDatum` and
  finite indecomposable Cartan matrices are classified and root subgroups exist, there is still no
  Bruhat decomposition beyond rank one, no exact structure constants in the
  commutator formula, and no existence/isomorphism theorems for reductive groups from root data.
  `IsReductive` is verified directly only for the classical groups and subgroups of them.
- **Geometric invariant theory is cited, not proved.** Kempf's optimality theorem, Richardson's
  closed-orbit criterion, Martin's finiteness theorem and the separation of closed orbits by
  invariants enter as named hypotheses (`KempfOptimal`, `GCRIffClosedOrbitTuples`, `TupleQuotientMapFinite`,
  `ClosedOrbitsSeparatedByInvariants`); the Hilbert–Mumford theorem is absent. Simply connected
  covers are not constructed (`SimplyConnectedCoversOfLeviComponents`); the only isogeny constructed is the central
  product `Z° × ∏ H_C → H` of `Structure.SimpleFactors`. Invariants are `G(k)`-fixed functions.
- **No Lang–Steinberg theorem.** The lemmas in `Frobenius` take surjectivity of the Lang map as a
  hypothesis, and the Frobenius endomorphism is built only over bases with `r^p = r`.
- **Lie algebras are on point derivations.** The bracket, `p`-power map and `Ad` live on
  `PointDerivation k A`; `Ad` agrees with `TangentGroup.adjoint` under `affineTangentGroupEquiv`
  (`affineTangentGroupEquiv_Ad`), but the bracket is not transported to `TangentGroup`.
- **The prime tables in `AlgGroups.RootData.PrimeTables` are definitions by cases**, not derived from root systems, and
  give literal entries for degenerate ranks such as `B_1`.
- **One global instance** is added in `DynamicScheme`: `convGroupGen`, a low-priority copy of
  Mathlib's convolution group on `A →ₐ[R] T` for an arbitrary commutative `R`-algebra `T`
  (Mathlib's instance asks for a bialgebra structure on `T` that its proof does not use).

## Licence

Released under the Apache License 2.0 (see `LICENSE`), the licence used by Lean and Mathlib.
