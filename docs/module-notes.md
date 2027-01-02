# Notes on modules

Longer, hand-written descriptions of the modules, moved here from the README. The complete list, generated
from the files, is [modules.md](modules.md).


## `AlgGroups.Foundations`

| Module | Contents |
|---|---|
| `Basic` | Functor of points, rational points, basic properties of group schemes. |
| `BaseChange` | Base change of group schemes and of points; the geometric fibre `geom K G`. |
| `Subgroup` | `ClosedSubgroupScheme`, subgroup schemes from Hopf ideals (`ofHopfIdeal`), kernels, intersections, centralisers of points. |
| `SubgroupOrder` | Containment `H ≤ H'` of closed subgroup schemes; `ofHopfIdeal I ≤ ofHopfIdeal J ↔ J ≤ I`; over an algebraically closed field, containment of a reduced subgroup scheme of finite type is detected on rational points. |
| `HopfPoints` | The points of `Spec A` as algebra maps: `GPoints`, `KillsIdeal`, `killSubgroup`, `pointsPullHom` and `kPointsPullHom`. |
| `Action` | Actions of group schemes, conjugation, fixed points. |
| `FixedScheme` | The fixed-point scheme `X^J` of a set `J` of rational points (`Action.fixedBy`), a closed subscheme representing `T ↦ X(T)^J` for `X` separated. |
| `Quotient` | `IsQuotient H π`: `π : G ⟶ X` is an fppf cover whose fibres on `T`-points are the cosets of `H`. Universal property, uniqueness, the action of `G`, `X` separated, `H` the stabiliser of the base point, change of base point; if `V × H ⟶ G` is an open immersion, so is `V ⟶ G/H`. |
| `QuotientAtlas` | Gluing a quotient from open pieces `W_i` of `G` with sections (used for `G/P` with translates of the opposite cell). |
| `EpiGeneric` | An injective epimorphism of finite type of domains is an isomorphism after inverting one element; an epimorphism of domains of equal dimension is injective. |
| `AffineFixedPoint` | Group theory: if `J = Z · ⁅J, J⁆` with `Z` commutative and `p`-divisible and `⁅J, J⁆` perfect (`Subgroup.IsDivisibleAbelianMulPerfect`), every action of `J` on a field of characteristic `p` by affine maps has a fixed point. |
| `Linear` | `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`, upper unitriangular matrices, as Hopf algebras and group schemes over any commutative ring. |
| `Diagonalisable` | Characters, cocharacters, `End(𝔾ₘ) ≃ ℤ`, split tori. |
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

## `AlgGroups.RootData`

| Module | Contents |
|---|---|
| `PrimeTables` | `SimpleDynkinType`; tables of bad, good, very good and torsion primes (by cases); parabolic, Levi and unipotent root subsets of a `RootDatum` for a cocharacter. |
| `DynkinFamilies`, `DynkinTheorem`, `DynkinUniqueness`, `DynkinClassification` | The standard families `A_n`–`G_2`; every indecomposable finite Cartan matrix is one of them; the type is unique; determinants, highest root and coroot coefficients, and the bound `6` on the former. |
| `LatticeRootDatum`, `Bases`, `HighestRoots`, `ConnectionIndex`, `DatumPrimes` | Root data from lattices with reflections, bases and their Cartan matrices, highest roots, components and Cartan determinants, bad and torsion primes. |
| `ClosedSubsystems`, `BorelDeSiebenthal`, `MaximalSubsystems`, `ExtendedDynkin`, `HerpelLemma` | Closed subsystems, Borel–de Siebenthal theory, extended Dynkin diagrams, and Herpel's lemma on `p`-torsion of `X/ℤΨ` and `Y/ℤΨ^∨`. |
| `AffineWeylGroup`, `AffineWeyl` | The extended affine Weyl group, alcoves, Steinberg's stabiliser theorem, and torsion-prime witnesses. |
| `Components` | The non-orthogonality relation on the roots of a root datum vanishing on a covector `c` and its equivalence classes (irreducible components of the root system of the Levi subgroup `L_c`). |
| `InvariantForm` | Gram matrix of a Cartan matrix, symmetrisers and the Gram matrix of the fundamental coweights; for a positive definite form with `B(v, α_i^∨) = (B(α_i^∨, α_i^∨)/2) α_i(v)`, `2/B(α_i^∨, α_i^∨)` is a symmetriser and `B(ω_i, ω_j)` is the coweight Gram matrix; orthogonality for reflection-invariant forms and the Kempf-type inequality `(ℓt)²/‖γ‖² ≤ ℓ²/‖ω‖²` for `γ = tω + γ'` with `γ' ⊥ ω` (Kempf, Ann. of Math. 1978). |
| `ExceptionalCartanData` | Explicit Cartan matrices, highest-root coefficients, normalised symmetrisers and inverse coweight Gram matrices for `G₂, F₄, E₆, E₇, E₈`. |

## `AlgGroups.Structure.Dynamic`

| Module | Contents |
|---|---|
| `Dynamic` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as subgroups of `G(R)`; limit map; `P = L ⋉ U`; `P_λ ∩ P_{-λ} = L_λ`; description of `P` and `L` for `GL_n`. |
| `RParabolic` | R-parabolic and R-Levi subgroups of `G(R)`; cocharacters of a closed subgroup scheme; the statement `LeviConjugacy`. |
| `DynamicScheme` | `P_G(λ)`, `L_G(λ)`, `U_G(λ)` as closed subgroup schemes, cut out by explicit Hopf ideals; their `R`-points are the subgroups of `Dynamic`. |
| `SchemeContainment` | `L_λ, U_λ ≤ P_λ` as schemes; containment of a reduced subgroup locally of finite type in `P_λ`, `L_λ`, `U_λ` detected on points over an algebraically closed field, `DynamicParabolicsReduced`. |
| `DynamicSmooth`, `DynamicCell` | For a reduced affine algebraic group over an algebraically closed field, smoothness of `P_G(λ)`, `L_G(λ)`, `U_G(λ)` and torus centralisers. Connectedness for connected `G`. The open cell and the positive weight spaces in `Lie U_λ`. |
| `ParabolicsReduced` | The schemes `P_G(λ)` are reduced for `G = Spec A` with A reduced of finite type over an algebraically closed field. |
| `CommutingCocharacters` | Lemma 6.2(i) of Bate–Martin–Röhrle for two cocharacters of a commutative closed subgroup scheme. |

## `AlgGroups.Structure` (over an algebraically closed field unless stated)

| Module | Contents |
|---|---|
| `FixedPoints/Frobenius` | Frobenius of a Hopf algebra over a base with `r^p = r`; abstract lemmas on fixed points assuming surjectivity of the Lang map. |
| `Tori/MaximalTorus` | Split-torus and maximal-torus subgroup schemes; root subgroups and roots relative to a torus; the diagonal torus of `GL_m` and its elementary root subgroups. |
| `Dynamic/ParabolicLeviStatements` | Statements of Lemma 6.2(ii), (iii) of Bate–Martin–Röhrle and of conjugacy of maximal tori in `P_λ` (proved in `Dynamic/ParabolicIntersection`, `Dynamic/ParabolicsInParabolic`). |
| `Lie/Weights` | `Ad(L_λ(k))` preserves the λ-weight spaces of `Lie G`; `Lie G = Lie Q_{-λ} ⊕ Lie L_λ ⊕ Lie Q_λ`, compatibly with `lieFixed J` for `J ≤ L_λ(k)` (any field). |
| `Lie/Fixed` | `Lie C_G(J) = Lie(G)^J` for the scheme-theoretic centraliser of a group `J` of `k`-points; `Lie(C_G(J)_red) ≤ Lie(G)^J`; `IsSeparablePts J` and its dimension criterion. |
| `Lie/LeviSeparable` | `dim C_G(J) = dim Q_{-λ}^J + dim C_L(J) + dim Q_λ^J` for `J ≤ L_λ(k)`; separability of `J` in `G` reduces to the Levi part when the `Q_{±λ}` terms agree. |
| `Lie/SubgroupSeparable` | Separability in a closed subgroup `K` in terms of `G`: `X` is separable in `K` iff `dim (Lie(G)^X ∩ Lie K) = dim (K ∩ C_G(X))`; separability in `G` and in a Levi subgroup are equivalent when the `Q_{±λ}` terms agree (`isSeparablePts_levi_iff`). |
| `Lie/FixedUnipotent` | `dim Q_λ^J = dim Lie(C_G(J))_{>0}`, and `= dim Lie(Q_λ)^J` when `J` is separable; `dim Lie(G)^J` splits over `Q_{-λ}`, `L_λ`, `Q_λ`. |
| `Borel/JordanKolchin` | Jordan decomposition in `G(k)`, Kolchin's theorem, the unipotent radical. |
| `Tori/ToriRigidity` | Tori and diagonalisable groups; centralisers, normalisers, the centre; rigidity of tori. |
| `Borel/ChevalleyQuotient` | Subgroups as stabilisers of lines; affine quotients by normal subgroups. |
| `Borel/ValuationsAtInfinity`, `Borel/FixedPointDimOne`, `Borel/BorelFixedPoint` | The Borel fixed point theorem (first for a group of dimension one) and Lie–Kolchin. |
| `Tori/SolvableUnipotentPart`, `Tori/SolvableCentralisers`, `Tori/SolvablePullbacks`, `Tori/SolvableMaximalTori`, `Tori/SolvableConjugacy` | Connected solvable groups: the unipotent part, centralisers of diagonalisable subgroups, existence and conjugacy of maximal tori. |
| `Borel/CompleteFlags`, `Borel/BorelSubgroups`, `Borel/ProjectiveQuotient`, `Borel/ConjugateUnion`, `Borel/CoveringTheorem` | The flag variety; Borel subgroups and their conjugacy, conjugacy of maximal tori; `G/B` is projective; the conjugates of a Borel subgroup cover `G`; semisimple elements lie in maximal tori. |
| `GIT/BorelCentralisers`, `GIT/KostantRosenlicht`, `GIT/LunaChevalley`, `GIT/Luna`, `Radical/Basic` | Centralisers of maximal tori, closed orbits of unipotent groups, Chevalley's theorem on the intersection of the Borel subgroups containing a torus, the centre, and the radical. |
| `Tori/TorusCent`, `Borel/Regular` | Centralisers of tori are reductive; the Borel subgroups containing `T` are the `P_G(λ)` for regular `λ`. |
| `Levi/LeviTorus`, `RootDatum/Roots`, `Weyl/RankOne`, `Weyl/Reflections` | The Weyl group, `X(T)` and `Y(T)`, the roots, one-dimensional root spaces, and the reflection attached to each root. |
| `Lie/Cochar` | The differential `dγ(1)` of a cocharacter and `⁅dγ(1), X⁆ = ⟨β, γ⟩ X` on the `β`-weight space. |
| `Lie/SubgroupRoots` | For a closed subgroup `K = Spec(A/J)`: the injection `Lie K → Lie G`; `Lie U_K(λ) = Lie K ∩ Lie U_G(λ)`; `Ad` transport; the root decomposition of `Lie U_K(λ)` with one-dimensional root spaces, inside `Lie G`. |
| `Lie/FormComplement` | Given an `Ad`-invariant bilinear form on `Lie G` pairing `Lie U_β` and `Lie U_{-β}` nontrivially for every root `β` of a connected reductive subgroup `K`, `Lie U_K(λ)` has a complement in `Lie U_G(λ)` stable under `N_G(K) ∩ L_λ`. |
| `Transporter/Graded` | Graded commutative algebra: graded Nakayama modulo a homogeneous ideal; a weighted-homogeneous polynomial map with surjective linear part is onto on points; a quotient of `k[X_1, …, X_d]` of dimension `d` is the polynomial ring. |
| `Transporter/Basic` | The transporter `Z = {u ∈ Q : u⁻¹ (j u j⁻¹) ∈ R for all j ∈ J}` as a closed subscheme: its points, its tangent space at `1` (`(Ad j − 1)x ∈ Lie R`), and λ-homogeneity of its ideal. |
| `Transporter/Mult`, `Transporter/Main` | For `J ≤ L_λ ∩ H`, a `J`-stable complement of `Lie U_H(λ)` in `Lie U_G(λ)` and `dim Q^J = dim Lie(Q)^J`: every point of `Z` is `g r` with `g ∈ C_Q(J)`, `r ∈ U_H(λ)` (proved without the quotient `Q/R` by a graded argument). |
| `Transporter/Cell` | The opposite cell: for `J ≤ L_λ` the `J`-fixed locus of the cell `Q_λ` is the scheme `C_{Q_λ}(J)`, which is reduced iff `dim Q_λ^J = dim Lie(Q_λ)^J`, and then is an affine space. |
| `Subgroups/GammaPoints` | `G(T) = G(Γ(T))` for `G` affine and any `k`-scheme `T`; membership in a closed subgroup scheme is Zariski-local on `T`. |
| `Dynamic/OpenCell` | **The open cell**: `U_{-λ} × P_λ ⟶ G` is an open immersion for `G` reduced, possibly disconnected, over `k = k̄` (`isOpenImmersion_cellMul`), and its `G(k)`-translates cover `G`. |
| `FlagVariety/Exists` | **`G/P_λ` exists as a scheme** (`exists_isQuotient_dynamicParabolicScheme`), and `U_{-λ} ⟶ G/P_λ` is an open immersion. |
| `FlagVariety/BasePoint`, `FlagVariety/LocalRing`, `FlagVariety/Local` | For `J ≤ L_λ(k)`, `C_{U_{-λ}}(J)` is an open subscheme of `(G/P_λ)^J`; dimensions of the tangent space and of the local ring at a point with such a chart. |
| `Lie/Curve`, `Transporter/Exp`, `Transporter/Lift`, `Transporter/LiftTorus` | Lifting fixed tangent vectors: the left-invariant derivation `D_v`, curves `A → k[X]` whose specialisations are `J`-fixed have tangent vector in `Lie(C_G(J)_red)`; in characteristic 0 the exponential `Σ ε(D_vⁿ a)Xⁿ/n!` puts every `v ∈ Lie(Q_λ)^J` in `Lie(C_G(J)_red)`; in characteristic `p`, a `J`-fixed `v` of `λ`-weight `s` in `Lie U_H(λ)` lies in `Lie(C_G(J)_red)` if `Lie H` has no `λ`-weight `js` with `j ≥ p` (graded coordinates, truncated exponential). The same holds if `Lie H` has no `λ`-weight `js` with `j > p`, the weight `ps` has multiplicity `≤ 1`, and `J.IsDivisibleAbelianMulPerfect p` (`mem_lieCentraliserRed_of_top_weight`; the top coefficient of the curve is a fixed point of an affine action of `J`). `Transporter/LiftTorus` applies the lifting lemma in the Levi subgroup of a cocharacter with gap hypotheses phrased through the weights of a torus `S` (`mem_lieCentraliserRed_of_subtorus_weight_gap`). |
| `Radical/ReductiveDecomposition` | Structure of a connected reductive group on `k`-points (Borel, *Linear Algebraic Groups*, Prop. 14.2; Springer, *Linear Algebraic Groups*, 8.1.5–8.1.6): `G(k) = R(G)(k) · ⁅G(k), G(k)⁆` with `R(G) = Z(G)°`, `R(G)(k)` commutative with `n`-th roots, and `⁅D, D⁆ = D` for `D = ⁅G(k), G(k)⁆` (`reductive_points_structure`); root elements are commutators with coroot values. |
| `Transporter/LiftReductive` | A closed connected reductive subgroup `J` satisfies `J.IsDivisibleAbelianMulPerfect p` (`isDivisibleAbelianMulPerfect_of_isReductive`), so the top-weight lifting lemma holds for connected reductive `J` (`mem_lieCentraliserRed_of_top_weight_of_isReductive`). |
| `Kempf/MinWeight` | The least weight `m(v, γ)` of a cocharacter `γ` on `v ∈ Lie G` (`minWeight`); `m(Ad g v, gγg⁻¹) = m(v, γ)` and `m(cv, γ) = m(v, γ)` for `c ≠ 0`; weight projections are `Ad`-equivariant under conjugation of the cocharacter. |
| `Kempf/SelfNormalising` | Parabolic subgroups are self-normalising: for `G` connected reductive, `N_G(P_λ)(k) = P_λ(k)` (Borel, *Linear Algebraic Groups*, Theorem 11.16); in particular `P_{gλg⁻¹} = P_λ` implies `g ∈ P_λ`. |
| `Kempf/Optimal` | Conjugation-invariant lengths on cocharacters, the Kempf ratio `m(v, γ)/‖γ‖`, optimal cocharacters, and Kempf's optimality theorem (Kempf, Ann. of Math. 1978, Lemma 3.2(c) and Theorem 3.4, for `G` acting on `Lie G`) as the proposition `KempfOptimal`, proved for lengths of invariant forms in `Kempf/KempfTheorem`. |
| `Kempf/CentraliserTorus` | A cocharacter centralising `X` and a maximal torus `S` of `C_G(X)°` factors through `S`. |
| `Weyl/WeylLength` | A Weyl-invariant, positive definite, even quadratic form on `Y(T)` and the induced conjugation-invariant length on `Y(G)` (`weylLength`); `G`-conjugate cocharacters of `T` are `W`-conjugate. |
| `RootDatum/SimplyConnected`, `Cited/RestrictedNullcone` | `IsSimplyConnected` and `IsOfDynkinType` for a connected reductive group and a maximal torus; the statement `SimplyConnectedCoversOfLeviComponents` (simple factors of Levi subgroups have simply connected covers; Springer, *Linear Algebraic Groups*, 8.1.13 and 9.6.5; proved in `ReductiveReps.Isomorphism.LeviComponentCovers`); the statement `RestrictedNullconeInWeightGeTwo` that a cocharacter has weight at least two on every nonzero `p`-nilpotent vector of `Lie` of a group. |
| `Kempf/CentraliserMaxTorus`, `Lie/SubtorusWeights`, `Lie/WeightSpaceMap` | A maximal torus `S` of `C_G(J)°` containing the image of `λ`: `J` centralises `S`, `C_G(S)` is a Levi subgroup, `S` is maximal among tori centralising `J`; weight spaces of a subtorus as sums of root spaces; the `p`-map multiplies weights by `p`. |
| `RootDatum/CartanSubmatrix`, `RootDatum/DominantBase`, `RootDatum/LeviCover` | Root-datum lemmas: principal submatrices of the Cartan matrix of a base are nonsingular; covectors vanishing on prescribed vectors, dominant bases, roots in the zero set of a dominant covector; the base, Dynkin type and highest-root-coefficient bound of a simply connected cover of a Levi component (`LeviCover`). |
| `Weyl/WeylForm` | The bilinear form of `weylLength` (`weylInvariantForm`), its invariance under coreflections, the symmetriser `weylSymmetriser` of the Cartan matrix, and its Gram values on the fundamental coweights, matching `AlgGroups.RootData.InvariantForm`. |
| `GIT/Tuples`, `GIT/ZariskiPoints`, `GIT/Invariants` | `G^n` as `Spec` of the tensor power `A^{⊗n}`, whose `k`-points are tuples in `G(k)^n`, with `H^n ⊆ G^n` for a Hopf ideal and simultaneous conjugation; Zariski-closed sets of `k`-points, closures and closed orbits; invariant subalgebras, the points of the quotient map `G^n → G^n//G`, and the restriction `k[G^n]^G → k[H^n]^H`. |
| `SimpleFactors/Components`, `SimpleFactors/Generation` | Components of a root datum (`RootComponent`, `rootComp`; base-free, equal to `compOfRoot` classes for any base) and of `Φ(H, T)` (`GroupRootComponent`); roots in different components are orthogonal and their root subgroups commute; `H(k)` is generated by `T(k)` and the `U_α(k)`, and `[H, H](k)` by the `U_α(k)` (`derivedPoints_eq_rootElements`). |
| `SimpleFactors/Factors`, `SimpleFactors/Classification` | Simple factors `H_C = ⟨U_α : α ∈ C⟩` (`simpleFactorPoints`, `simpleFactorIdeal`) and complements `M_C = ⟨Z°, U_β : β ∉ C⟩`: connected, normal, pairwise commuting, `H_C ∩ M_C` finite and central, `[H, H] = ∏ H_C`; the `H_C` are exactly the minimal nontrivial connected closed normal subgroups of `[H, H]` (`isSimpleFactor_iff`, proved), hence independent of `T`; `H_C` is reductive (`isReductive_simpleFactor`); its type `simpleFactorType b C` (Dynkin type of `C` for a base `b`). |
| `SimpleFactors/TupleHopf`, `SimpleFactors/CentralProduct`, `SimpleFactors/Isogeny` | The Hopf algebra of `G^ι` (`instHopfAlgebraTupleRing`, points `ι → G(k)`); the product `H~ = Z° × ∏_C H_C` (`CentralProductRing`) with the multiplication map `φ = centralProductMul` and projections `p_C = centralProductProjFactor`; `φ` is surjective on `k`-points with finite central kernel (the central product isogeny). |
| `SimpleFactors/Projection` | Connected projections `π_C(K) = (p_C(φ⁻¹K))°` (`connectedProjection`, and `connectedProjectionInFactor` inside `H_C(k)`; BMR 2008 Def. 4.1): `π_C(K) = (H_C ∩ K M_C)°` (`connectedProjection_eq`), the image is closed for closed `K`; for commuting `X, Y`, `π_C(X)` and `π_C(Y)` commute and `π_C(XY) = π_C(X)π_C(Y)` (closed `X, Y`). |
| `RootSubgroups/*` | Root subgroups: `k[U_G(λ)]` is a polynomial ring; `x_α : 𝔾ₐ ≅ U_α` with `t x_α(a) t⁻¹ = x_α(α(t)a)`; the two notions of root agree; `∏ U_α ≅ U_G(λ)` in any order; the qualitative commutator formula; Weyl elements `n_α`; the rank-one Bruhat decomposition on points; the Steinberg relations; the `𝔰𝔩₂`-triple of a root; the homomorphism `φ_α : SL₂ → G` (`SL2Chart`, `SL2Hom`, `SL2Bialg`, `SL2Diff`). |
| `Weyl/ReflectionParabolic`, `Levi/LeviWeyl`, `Levi/LeviParabolic` | Levi subgroups containing `T` and parabolic subgroups of the Weyl group. |
| `Levi/LeviNormaliser` | Normalisers of Levi subgroups: `N_G(L) = L·(N_G(L) ∩ N_G(T))`, `N_G(L)/L ≅ N_W(W_L)/W_L`, `N_G(L)° = L`, and inclusions of normalisers in terms of `W`. |
| `FixedPoints/VeryGoodCentralisers` | Very good primes and `p`-local subgroups: `p` does not divide the order of `Ω/X` for `G` or `[G,G]`, `Φ_E = Φ ∩ ℚΦ_E`, `C_G(E)` is a Levi subgroup for a finite `p`-subgroup `E ≤ T`, and `N_G(E) ≤ N_G(C_G(E))`. |
| `Levi/LeviCentre` | Centres of Levi subgroups: `Z(L) = ⋂_{α∈Φ_L} ker α` with character group `X/ℤΦ_L`, the order of `Z(L)_p`, and `C_G(Z(L)_p) = L` for very good `p`. |
| `CentreQuotient/Basic`, `CentreQuotient/Weyl` | The quotient `G → G/Z(G)`: it is reductive; maximal tori, Levi subgroups and their normalisers correspond; the Weyl groups agree; very good primes for `G` are very good for `G/Z(G)`. |
| `Borel/NilpotentH1`, `FixedPoints/TwistedCover`, `FixedPoints/SemisimpleAut`, `FixedPoints/FixedRadical`, `FixedPoints/InvariantEigenReps`, `FixedPoints/CentraliserE` | Fixed points of automorphisms of order prime to the characteristic, and centralisers of finite abelian subgroups. |
| `FixedPoints/CentraliserContraction` | If the image of `λ` centralises `S ⊆ G(k)`, then `U_λ(k) ∩ C_G(S)(k) ⊆ C_G(S)°(k)`: an element contracted to `1` inside `C_G(S)` lies in its identity component (`killsIdeal_centraliserIdentityIdeal_of_mem_uniSubgroup`). |
| `Cited/CitedMalleTesterman` | Named propositions, proved in `BorelCover` and `CompleteReducibility/BorelTits`, from Malle–Testerman, *Linear algebraic groups and finite groups of Lie type* (2011): `MalleTestermanBorelCover` (Thm. 6.10: a connected `G` is the union of the conjugates of a Borel subgroup) and `MalleTestermanBorelTits` (Thm. 17.10, Borel–Tits: a closed unipotent subgroup `U` of a Borel subgroup of connected reductive `G` has `U ≤ U_λ` and `N_G(U) ≤ P_λ` for some `λ`; parabolics rendered as `P_λ`, Springer 8.4.5–8.4.6). |
| `Levi/LeviConjugacy` | Conjugacy of R-Levi subgroups. |
| `Tori/CocharImage` | The image `λ(𝔾ₘ)` of a cocharacter is a connected closed subgroup (a torus when `G` is connected), and lies in `C_G(X)` when `λ` centralises `X`; every cocharacter of a connected closed subgroup `K` is `K(k)`-conjugate into any given maximal torus of `K`; `U_{gλg⁻¹} = g U_λ g⁻¹` (likewise `L`, `P`) for any `G`, and `Lie(gHg⁻¹) = Ad g (Lie H)`. |
| `Dynamic/ParabolicIntersection`, `Dynamic/ParabolicsInParabolic` | Lemma 6.2 of Bate–Martin–Röhrle. |
| `Radical/UnipotentRadicalParabolic`, `Radical/UnipotentRadicalRelative` | The unipotent radical of a closed subgroup of `G(k)`; the unipotent radicals of `P_λ`, of `P_λ(K)` and of `P_λ ∩ P_μ`. |
| `Subgroups/SubgroupClass` | Classes of subgroups of `G(k)` closed under conjugation (`IsConjInvariant`): Zariski closed, closed connected (`IsConnectedClosedPoints`) and finite subgroups; the vanishing ideal of a conjugate and of the image of `X ≤ H(k)` in `G(k)`; each class holds for `X` in `H(k)` iff for its image in `G(k)`. |
| `RootDatum/RootDatumBridge` | Mathlib `RootDatum` attached to a connected reductive group with maximal torus `T`. |
| `FixedPoints/Herpel` | Herpel's lemma for a reductive group. |
| `Radical/CentreDerived` | The derived subgroup `[H, H]` of a connected reductive group and divisibility `|Z([H, H])| ∣ |X/ℤΦ|`. |
| `FixedPoints/SteinbergTorsion` | Component-group injection for single-element semisimple centralisers and Steinberg's theorem on torsion primes. |
| `FixedPoints/LinearlyReductive` | Comodules (`RationalModule.IsCoaction`, `IsSubcomodule`) and linearly reductive Hopf algebras (`IsLinearlyReductive`); actions `S × G → G` by automorphisms checked on points (`IsActionByAutomorphisms`), the fixed points `C_{G(k)}(S)` (`fixedPtsAction`) and the ideal of `C_G(S)°` (`centraliserActionIdentityIdeal`). |

## `ReductiveReps.HighestWeight`

| Module | Contents |
|---|---|
| `Basic` | Dominant and restricted weights for a base of the roots, `IsHighest`; a simple module has a highest weight, which is dominant and determines the module. |
| `Restricted` | The algebra `infAlg` generated by the conjugates of the first-order root operators. For a simple `V` with restricted highest weight it is `End V`; a highest weight vector generates `V` over it. |
| `Twist` | Frobenius twists: weights are multiplied by `p^r`, and the first-order root operators are zero. |
| `Steinberg` | Tensor products of simple modules, one restricted and one on which the first-order root operators are zero, are simple; Steinberg's theorem. No Lie algebra or Frobenius kernel is used. |
| `Normal` | A smooth domain over a field is integrally closed; so is the coordinate ring of a connected group. |
| `Primitive` | A vector of weight `λ` fixed by the positive root subgroups gives a simple module of highest weight `λ`; these weights form a submonoid; every character of `T` is a weight of a module. |
| `Multiples` | A positive multiple of each dominant weight is a highest weight, from the lines in Chevalley's theorem stabilised by the maximal parabolic subgroups, and determinants. |
| `Divide` | If `nλ` is a highest weight with `n ≥ 1` then so is `λ`: an `n`-th root of the matrix coefficient is regular as `k[G]` is integrally closed. |
| `Existence` | The highest weights are the dominant weights; Steinberg's theorem with the modules supplied. |

## `CompleteReducibility`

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
| `Tuples` | For a reductive pair `(G, H)` with `G·x` closed and the statement `UnipotentFixedDimEqLieFixed`, `G·x ∩ H^n` is a finite union of closed `H`-orbits (`exists_finite_closedOrbits_eq_preimage_orbit`, `exists_finite_closedOrbits_eq_orbit_inter_zeroLocus`); the cited inputs (Martin's finiteness theorem `TupleQuotientMapFinite`, separation of closed orbits by invariants `ClosedOrbitsSeparatedByInvariants`) are named hypotheses. |
| `AdjoinCentralisingTorus` | If `X` is `G`-cr and a torus `S` centralises `X`, then `⟨X, S⟩` is `G`-cr (`isGCompletelyReducible_closure_union_of_isTorus_commute`). |
| `CitedResults` | Named propositions, all proved in later files, from Bate–Martin–Röhrle (Invent. Math. 161 (2005); J. reine angew. Math. 621 (2008)): `NormalSubgroupGCROfGCR` (closed normal subgroups of `G`-cr subgroups are `G`-cr; 2005 Thm. 3.10 = 2008 Thm. 1.1), `GCRIffNormalSubgroupCR` (`G`-cr iff `N`-cr for `K ≤ N ⊴ G`; 2008 Prop. 2.8), `CentraliserGCROfGCR` (2005 Cor. 3.17), `IdentityComponentReductiveOfGCR` (2005 §2.4), `GCROfNormalGCRFiniteQuotient` (2008 Cor. 3.7(ii), finite quotients of order prime to `p`), `GCRIffFiniteIndexSubgroupCR` (2008 Prop. 2.12). |
| `NormalSubgroupCR` | `G`-cr passes to and from Zariski closures (`isGCompletelyReducible_map_iff_closure`); removing a centralising torus preserves `G`-cr, modulo `NormalSubgroupGCROfGCR` (`isGCompletelyReducible_of_closure_union_of_isTorus_commute`); `G`-cr iff `N`-cr for abstract subgroups of a closed normal `N`, and for `N = [G, G]`, modulo `GCRIffNormalSubgroupCR` (`isGCompletelyReducible_map_pull_iff_of_normal`, `isGCompletelyReducible_map_pull_derivedIdeal_iff`). |
| `ReductiveCentraliser` | `C_G(J)°` reductive for `G`-cr `J` and `G` connected reductive (`isReductive_centraliserIdentity_of_isGCompletelyReducible`; closed form `isReductive_centraliserIdentity`), derived from `CentraliserGCROfGCR` and `IdentityComponentReductiveOfGCR`, and `Lie(C_G(J)_red) = Lie(C_G(J)°)`. |
| `NormaliserProduct` | For `G` reductive, `X` `G`-cr and `M` reductive with `C_G(X)° ≤ M ≤ N_G(X)`, an `M`-cr `Y ≤ M(k)` gives `XY` `G`-cr (`isGCompletelyReducible_sup_of_normaliser`); if `M ≤ C_G(X)`, `XY` `G`-cr gives `Y` `M`-cr (`isGCompletelyReducible_of_sup_of_le_centraliser`); compare Bate–Martin–Röhrle 2008, Prop. 3.9, and Bate–Martin–Röhrle–Tange 2010, Prop. 6.1. |
| `CitedLinearlyReductive` | Results of Bate–Martin–Röhrle 2005 (Cor. 3.21, 3.22, Ex. 3.23–3.24) as named propositions, proved in later files: `CentraliserLinearlyReductiveCR` (for `S` linearly reductive acting on connected reductive `G`, `C_G(S)°` is reductive and a closed subgroup of it is `C_G(S)°`-cr iff `G`-cr), `LeviSubgroupCR` (the same for Levi subgroups), `FixedPointsFiniteOrderCR` (the same for `C_G(σ)°`, `σ` of finite order prime to `p`); hence these subgroups are `G`-hereditary (`isGHereditary_centraliserActionIdentity`, `isGHereditary_dynamicLevi`, `isGHereditary_fixedIdentity`). |
| `Hereditary` | `G`-hereditary closed subgroups (`IsGHereditaryHom`, `IsGHereditary`): reductive, and a closed connected subgroup is `K`-cr iff `G`-cr; the derived subgroup of a connected `G`-hereditary subgroup is `G`-hereditary, modulo `GCRIffNormalSubgroupCR` (`isGHereditaryHom_derived`). |
| `DoubleCentraliser` | `C_G(S)` is closed with `[C_G(S) : C_G(S)°]` finite; the double centraliser `D = C_G(C_G(H))` of a `G`-cr `H` is `G`-cr and lies in every `P_λ ⊇ H` (`isGCompletelyReducible_doubleCentraliser`, `doubleCentraliser_le_parSubgroup`), `[C_G(S) : C_G(S)°]` as the index of the identity component of `A ⧸ I(C_G(S))` (`relIndex_centraliserIdentity_eq_index`); `G°`-cr iff `G`-cr modulo `GCRIffFiniteIndexSubgroupCR` (`isGCompletelyReducible_map_pull_identityComponentIdeal_iff`). |
| `UnipotentCentraliser` | Unipotent elements of `C_G(H)` (`unipotent_mem_centraliserIdentity_and_not_dvd_relIndex`) modulo `MalleTestermanBorelCover`, `MalleTestermanBorelTits`: for `H` `G`-cr, unipotent elements of `C_G(H)` lie in `C_G(H)°` (`killsIdeal_centraliserIdentityIdeal_of_isUnipotentPoint`) and `p ∤ [C_G(H) : C_G(H)°]` (`not_dvd_relIndex_centraliserIdentity`); generally, if the unipotent points of `G` lie in `G°` then `p ∤ [G : G°]` (`not_dvd_index_identityComponent`, via: a semisimple `s` with `s^p ∈ G°` lies in `G°`); `p ∤ [D : D°]` for `D = C_G(C_G(H))` (`not_dvd_relIndex_doubleCentraliser`). |
| `CommutingProducts` | The property `(∗)` that products of commuting closed `G`-cr subgroups are `G`-cr (`CommutingProductGCR`, connected form `CommutingConnectedProductGCR`); `(∗)` for connected subgroups implies `(∗)` (`commutingProductGCR_of_connected`, modulo `NormalSubgroupGCROfGCR`, `CentraliserGCROfGCR`, `GCROfNormalGCRFiniteQuotient` and Malle–Testerman 6.10, 17.10 via Lemma 6.1); a reduced closed subgroup with reductive identity component is reductive (`isReductive_quotient_of_isReductive_identityComponent`), so `C_G(X)` is reductive for `G`-cr `X` (`isReductive_quotient_vanishingIdeal_centraliser`); `C_G(X)`-cr implies `G`-cr (Bate–Martin–Röhrle 2008, Cor. 3.10, `isGCompletelyReducible_map_pull_of_centraliser`) and, under `(∗)`, the converse (`isGCompletelyReducible_quotient_of_commutingProductGCR`). |
| `CitedProducts` | The statement `ProductCRViaIsogeny`, proved in `ProductCR` (Bate–Martin–Röhrle 2008, Def. 4.1 and Lemma 4.2, second assertion): a connected reductive `X ≤ G` is `G`-cr iff every connected projection `π_C(X)` is `H_C`-cr. |
| `CommutingReductive` | The product of two commuting connected closed subgroups is connected and closed (`isDomain_vanishingIdeal_sup`), and reductive if both are (`isReductive_vanishingIdeal_sup_of_commute`; via `commute_of_isReductive_of_isUnipotent` and `isSemisimplePoint_of_central`: central points of a connected reductive group are semisimple). |
| `SurjectiveCR` | A surjective homomorphism `π` of connected groups maps `U_λ` onto `U_{π∘λ}` (`exists_uniSubgroup_kPointsPullHom_eq`). If `π(X)` is `G'`-cr and `ker π` is finite then `X` is `G`-cr (`isGCompletelyReducible_of_map_of_finite_ker`), with no citation; compare Bate–Martin–Röhrle 2008, Lemma 2.7(ii). |
| `SimpleFactorCR` | Complete reducibility and simple factors: `π_C(X)` as a connected closed subgroup of `H_C` (`exists_ideal_connectedProjectionInFactor`); a non-`G`-cr connected reductive `X` has a non-`H_C`-cr projection (`exists_not_isGCompletelyReducible_connectedProjection`); reduced reductive normal subgroups are `G`-hereditary (`isGHereditary_of_normal`); `(∗)` passes to connected `G`-hereditary subgroups (`commutingConnectedProductGCR_of_isGHereditary`), and holds for `G` iff for every `H_C` (`commutingConnectedProductGCR_iff_simpleFactors`). |
| `MathlibBridge` | Agreement of library notions with Mathlib's (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation). |

## Further modules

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
| `LeviSubdiagrams` | Components of Dynkin subdiagrams, exceptional Cartan submatrices and calculations in `F₄`. |
| `LeviSubsystems` | Levi types of nonempty `E₈` node subsets with each factor of rank at least three, checked over all 256 subsets. |
| `RootLength` | Root lengths and Weyl-group transitivity on roots of a given length. |

**`AlgGroups/Structure`**

| Module | Contents |
|---|---|
| `RootDatum/BialgEquivTransport` | Transport of structure along a bialgebra isomorphism between different rings. |
| `Cited/CitedGaribaldi` | Cited result: the invariant bilinear form on `Lie G` (Garibaldi). |
| `Cited/CitedIsogeny` | A central isogeny from a simply connected group (statement; proved in `ReductiveReps.Isomorphism.SimplyConnectedCover`). |
| `Cited/CitedIsomorphism` | The isomorphism theorem for simply connected groups (statement; proved in `ReductiveReps.Isomorphism.SimplyConnected`). |
| `Radical/DerivedGroupType` | The derived group of a group of Dynkin type `t` is semisimple of type `t`. |
| `Radical/DerivedSemisimple` | The derived group of a connected reductive group is semisimple. |
| `RootDatum/DimRootBound` | Dimension bounds from the root system. |
| `RootDatum/E8Form` | The Weyl-invariant form of a simply connected group of type `E₈`. |
| `RootDatum/G2RootData` | `G₂` root data of groups. |
| `Radical/ImageReductive` | Homomorphic images of connected reductive groups are reductive. |
| `Levi/LeviComponentType` | Levi subgroups whose derived group has a prescribed type inside one simple factor. |
| `Levi/LeviRootDatum` | Sub-bases of root data cut out by a sub-diagram. |
| `Subgroups/RankTwoSubgroup` | Reductive subgroups of rank two of the groups of type `A₂` and `B₂`. |
| `Levi/ReductiveInParabolic` | Reductive subgroups of parabolic subgroups. |
| `RootDatum/SimplyConnectedDetOne` | Semisimple groups with unimodular Cartan matrix are simply connected. |
| `Subgroups/SubgroupClassSurjective` | Closed connected subgroups and surjective bialgebra maps. |
| `Subgroups/SubgroupCorootLength` | Coroot lengths of a simple subgroup measured by the Weyl-invariant form of `G`. |
| `Subgroups/SubgroupCorootRatio` | No coroot length ratio `3` in a simple subgroup of rank at least `3`. |
| `Subgroups/SubgroupRankBound` | Rank bounds for closed subgroups. |
| `Tori/SubtorusForm` | The Weyl-invariant form on the cocharacters of a subtorus. |
| `Tori/TorusIndependence` | Independence of the maximal torus: transport of the root set along conjugation. |
| `Tori/TorusIndependenceSemisimple` | Independence of the maximal torus for semisimple groups. |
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
| `SimpleFactors/ProjectionCentraliser` | Projections to a simple factor preserve centralising a torus. |
| `SimpleFactors/ProjectionFixed` | Fixed points and parabolics under the projection to a simple factor. |
| `SimpleFactors/ProjectionReductive` | Connected projections of reductive subgroups are reductive. |
| `Transporter/LeadingTerm` | Leading terms of the fixed points of `R_u(P_λ)`. |
| `Transporter/LiftNoMultiple` | Lifting fixed vectors of a weight without large multiples. |

**`CompleteReducibility`**

| Module | Contents |
|---|---|
| `BialgEquivTransportCR` | Transport of complete reducibility along a bialgebra isomorphism. |
| `BlockReductivePair` | `(Sp_{2(a+b)}°, (Sp_{2a} × Sp_{2b})°)` is a reductive pair (given Lemma 3.9, proved in `ReductivePairClosedSubsystem`). |
| `BlockReductivePairB` | `(SO_{2(a+b)+1}, (SO_{2a} × SO_{2b+1})°)` is a reductive pair (given Lemma 3.9, proved in `ReductivePairClosedSubsystem`). |
| `BlockReductivePairSO` | `(SO_{2(a+b)}, (SO_{2a} × SO_{2b})°)` is a reductive pair (given Lemma 3.9, proved in `ReductivePairClosedSubsystem`). |
| `CitedClassical` | Complete reducibility in `Sp(V)` and `SO(V)`: named propositions, proved in `ClassicalFormsCR`. |
| `CitedCommuting` | Commuting complete reducibility subgroups (cited). |
| `CitedEpiCR` | `G`-complete reducibility under an isogeny (statement; proved in `EpimorphismCR`). |
| `CitedExistence` | Existence of simply connected groups, and `F₄` by folding `E₆` (statements; proved in `FoldedTypes`). |
| `CitedIrreducible` | `G`-complete reducibility and irreducibility in `C_G(S)` (statement; proved in `IrreducibleCentraliser`). |
| `CitedIsogenyCR` | `G`-complete reducibility under a central isogeny (statement; proved in `EpimorphismCR`). |
| `CitedSeparability` | Separability and reductive pairs (statements; Lemma 3.9 and the `S₃` in `G₂` are proved in later files). |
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
