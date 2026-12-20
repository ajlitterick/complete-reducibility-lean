# complete-reducibility-lean

A Lean 4 / Mathlib library on affine group schemes, the structure theory of reductive groups, and
complete reducibility. It is written towards formalising results on `G`-complete reducibility
(Serre; Bate–Martin–Röhrle) and relative `G`-complete reducibility (Bate–Martin–Röhrle–Tange;
Attenborough–Bate–Gruchot–Litterick–Röhrle, *On relative complete reducibility*, Q. J. Math. 71
(2020)).

- **Lean / Mathlib:** `v4.37.0-rc1` (see `lean-toolchain`, `lake-manifest.json`).
- **Two libraries in one package:** `AlgGroups` (general theory, about 100,000 lines) and
  `CompleteReducibility` (complete reducibility, built on `AlgGroups`), with barrel files
  `AlgGroups.lean` and `CompleteReducibility.lean`. `import CompleteReducibility` imports everything.
- **Status:** the library builds with no errors and no `sorry`. The theorems listed under
  "Main results" depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
- **Not done:** the library does not yet suffice to state the main theorems of the papers it is
  aimed at. See "Limitations".

The code was written by AI agents (Claude and Gemini) under the direction of Alastair Litterick. Every
statement is checked by Lean; the proofs have not all been read by a human.

## Building

```bash
lake exe cache get   # fetch Mathlib's compiled files
lake build           # both libraries
```

To use the library:

```lean
import AlgGroups              -- or import CompleteReducibility, or individual modules

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj   -- needed for the group structure on points
```

## Layout and rules

The library is organised in layers. A module may import only from its own layer or lower ones
(`python3 scripts/check_layers.py` checks this):

| Layer | Contents |
|---|---|
| `AlgGroups.Foundations` | group schemes over a base, base change, closed subgroup schemes, actions, `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, diagonalisable groups, comodules, the tangent group, identity component, dimension, `IsReductive`, `GL_n` reductive |
| `AlgGroups.RootData` | Dynkin types and prime tables, root subsets of a root datum, classification of finite Cartan matrices (imports Mathlib only) |
| `AlgGroups.Structure` | everything else of the general theory; `Structure.Dynamic` holds the dynamic subgroups `P_λ`, `L_λ`, `U_λ`, R-parabolic and R-Levi subgroups |
| `CompleteReducibility` | `G`-complete reducibility, relative and scheme-theoretic versions, comparisons with Mathlib |

Further rules:
- Declarations live in the namespace `AlgebraicGeometry.GroupScheme` whatever the module, so
  moving a file between layers never renames a theorem.
- Results quoted from the literature are **never** introduced with `axiom`. State them as named
  propositions (in `CompleteReducibility.Cited` or next to their use) and take them as hypotheses,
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
| `Linear` | `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, upper unitriangular matrices, as Hopf algebras and group schemes over any commutative ring. |
| `Diagonalizable` | Characters, cocharacters, `End(𝔾ₘ) ≃ ℤ`, split tori. |
| `Representations` | Comodules, weight-space decomposition for `𝔾ₘ`, Jordan–Chevalley decomposition of automorphisms of a vector space over a perfect field. |
| `LieAlgebra` | Dual numbers, the tangent group `ker(G(R[ε]) → G(R))` and point derivations (group structure only; no bracket). |
| `IdentityComponent`, `Dimension` | Nullstellensatz for points, closures, the identity component; dimension, closed images, fibre dimension. |
| `ReductiveGroup` | `IsUnipotent` and `IsReductive` for group schemes over a field. |
| `GLReductive/` | `GL_n` is reductive over every field. |

### `AlgGroups.RootData`

| Module | Contents |
|---|---|
| `PrimeTables` | `SimpleDynkinType`; tables of bad, good, very good and torsion primes (by cases); parabolic, Levi and unipotent root subsets of a `RootDatum` for a cocharacter. |
| `DynkinClassification` | Classification of indecomposable finite Cartan matrices into canonical Dynkin types `A_n`–`G_2`, determinants, and highest root/coroot coefficients. |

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
| `BMRLemma62` | Statements of Lemma 6.2(ii), (iii) of Bate–Martin–Röhrle and of conjugacy of maximal tori in `P_λ` (proved in `Lemma62`, `Lemma62ii`). |
| `JordanKolchin` | Jordan decomposition in `G(k)`, Kolchin's theorem, the unipotent radical. |
| `ToriRigidity` | Tori and diagonalisable groups; centralisers, normalisers, the centre; rigidity of tori. |
| `ChevalleyQuotient` | Subgroups as stabilisers of lines; affine quotients by normal subgroups. |
| `BorelFixedPoint`, `SolvableTori` | The Borel fixed point theorem, Lie–Kolchin, maximal tori of connected solvable groups. |
| `BorelConjugacy` | Borel subgroups; conjugacy of Borel subgroups and of maximal tori; semisimple elements lie in maximal tori. |
| `Luna`, `Radical` | Centralisers of maximal tori, the centre, and the radical. |
| `TorusCent`, `Regular` | Centralisers of tori are reductive; the Borel subgroups containing `T` are the `P_G(λ)` for regular `λ`. |
| `LeviTorus`, `Roots`, `RankOne`, `Reflections` | The Weyl group, `X(T)` and `Y(T)`, the roots, one-dimensional root spaces, and the reflection attached to each root. |
| `ReflectionParabolic`, `LeviWeyl`, `LeviParabolic` | Levi subgroups containing `T` and parabolic subgroups of the Weyl group. |
| `LeviNormalizer` | Normalisers of Levi subgroups: `N_G(L) = L·(N_G(L) ∩ N_G(T))`, `N_G(L)/L ≅ N_W(W_L)/W_L`, `N_G(L)° = L`, and inclusions of normalisers in terms of `W`. |
| `VeryGoodCentralizers` | Very good primes and `p`-local subgroups: `p` does not divide the order of `Ω/X` for `G` or `[G,G]`, `Φ_E = Φ ∩ ℚΦ_E`, `C_G(E)` is a Levi subgroup for a finite `p`-subgroup `E ≤ T`, and `N_G(E) ≤ N_G(C_G(E))`. |
| `LeviCentre` | Centres of Levi subgroups: `Z(L) = ⋂_{α∈Φ_L} ker α` with character group `X/ℤΦ_L`, the order of `Z(L)_p`, and `C_G(Z(L)_p) = L` for very good `p`. |
| `CentreQuotient`, `CentreQuotientWeyl` | The quotient `G → G/Z(G)`: it is reductive; maximal tori, Levi subgroups and their normalisers correspond; the Weyl groups agree; very good primes for `G` are very good for `G/Z(G)`. |
| `NilpotentH1`, `TwistedCover`, `SemisimpleAut`, `FixedRadical`, `InvariantEigenReps`, `CentralizerE` | Fixed points of automorphisms of order prime to the characteristic, and centralisers of finite abelian subgroups. |
| `LeviConjugacy` | Conjugacy of R-Levi subgroups. |
| `Lemma62`, `Lemma62ii` | Lemma 6.2 of Bate–Martin–Röhrle. |
| `UnipotentRadicalParabolic`, `UnipotentRadicalRelative` | The unipotent radical of a closed subgroup of `G(k)`; the unipotent radicals of `P_λ`, of `P_λ(K)` and of `P_λ ∩ P_μ`. |
| `RootDatumBridge` | Mathlib `RootDatum` attached to a connected reductive group with maximal torus `T`; irreducible component decomposition and Cartan determinant bounds. |
| `Herpel` | Borel–de Siebenthal theory for closed subsystems and Herpel's lemma on `p`-torsion of `X/ℤΨ` and `Y/ℤΨ^∨`. |
| `CenterDerived` | The derived subgroup `[H, H]` of a connected reductive group and divisibility `|Z([H, H])| ∣ |X/ℤΦ|`. |
| `AffineWeyl` | The extended affine Weyl group, alcoves, Steinberg's stabiliser theorem, and torsion-prime witnesses. |
| `SteinbergTorsion` | Component-group injection for single-element semisimple centralisers and Steinberg's theorem on torsion primes. |

### `CompleteReducibility`

| Module | Contents |
|---|---|
| `GCR` | `G`-complete reducibility and `G`-irreducibility for subgroups of `G(R)`; for `GL_n` over a field, equivalence with complete reducibility of the natural module. |
| `RelativeCR` | Relative `G`-complete reducibility and irreducibility with respect to a closed subgroup scheme `K`, for subgroups of `G(R)`. |
| `SchemeCR` | The same four notions for closed subgroup schemes `H`, with comparison theorems to the versions on points. |
| `LeviConjugacyCR`, `UnipotentRadicalCR` | Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle, with `U_λ ∩ K` and with `R_u(P_λ(K))`. |
| `MathlibBridge` | Agreement of library notions with Mathlib's (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation). |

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
  of `R_u(P_λ(K))` this holds for every closed subgroup scheme `K` (`lemma26iiStatement`,
  `isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive`).
- **Lemma 6.2 of Bate–Martin–Röhrle**, over an algebraically closed field: part (i) when `λ(k*)` and
  `μ(k*)` commute (`BMR.exists_lemma62i`); part (ii), that the R-parabolic subgroups contained in
  `P_λ` are the groups `P_μ(L_λ) ⋉ U_λ` (`BMR.lemma62ii`, `G` reductive); part (iii), the
  factorisation of `P ∩ Q` (`BMR.lemma62iii`, any affine algebraic group) and of `R_u(P ∩ Q)`
  (`lemma62iii_unipotentRadical`, `G` reductive).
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
  finite indecomposable Cartan matrices are classified, there are still no root subgroups for the
  roots of a general reductive group, no Bruhat decomposition, and no existence/isomorphism
  theorems for reductive groups from root data.
  The roots of `Structure/Roots` are weights on the Lie algebra; the roots of `MaximalTorus` are
  defined by existence of a root subgroup, and the two notions are not compared. `GL_n` is the only
  group for which `IsReductive` is verified directly.
- **No geometric invariant theory.** The Hilbert–Mumford theorem, closed-orbit criteria and
  Kempf–Rousseau optimal cocharacters are absent, so the geometric characterisations of complete
  reducibility cannot be stated.
- **No Lang–Steinberg theorem.** The lemmas in `Frobenius` take surjectivity of the Lang map as a
  hypothesis, and the Frobenius endomorphism is built only over bases with `r^p = r`.
- **No Lie algebra.** `TangentGroup` has no bracket and no module structure.
- **The prime tables in `AlgGroups.RootData.PrimeTables` are definitions by cases**, not derived from root systems, and
  give literal entries for degenerate ranks such as `B_1`.
- **One global instance** is added in `DynamicScheme`: `convGroupGen`, a low-priority copy of
  Mathlib's convolution group on `A →ₐ[R] T` for an arbitrary commutative `R`-algebra `T`
  (Mathlib's instance asks for a bialgebra structure on `T` that its proof does not use).

## Licence

Released under the Apache License 2.0 (see `LICENSE`), the licence used by Lean and Mathlib.
