# Main results

Choose an [import by subject](subjects.md) or [search the declarations](declarations.md).
The linked names below lead to the precise Lean statements, including hypotheses.

## Structure theory

Here `k` is an algebraically closed field and `G = Spec A` is a connected reduced affine algebraic group
over `k`, that is, `A` is a commutative Hopf algebra of finite type over `k` and a domain. Closed
subgroups are given by Hopf ideals of `A`.

- **Maximal tori are conjugate** under `G(k)` ([`maximalTori_conjugate`](../AlgGroups/Structure/Borel/BorelSubgroups.lean#L1419),
  [`maximalTori_conjugate_closedSubgroupScheme`](../AlgGroups/Structure/Borel/CoveringTheorem.lean#L1984)).
- **Every semisimple element of `G(k)` lies in a maximal torus**
  ([`exists_maximalTorus_mem_of_isSemisimple`](../AlgGroups/Structure/Borel/CoveringTheorem.lean#L1821)).
- **Maximal tori are self-centralising in reductive groups**
  ([`centraliserIdeal_maximalTorus_eq_self`](../AlgGroups/Structure/GIT/Luna.lean#L60)): `C_G(T) = T` as subgroup schemes.
- **Centralisers of finite abelian subgroups**
  ([`isReductive_centraliser_identityComponent_of_finite`](../AlgGroups/Structure/FixedPoints/CentraliserE.lean#L719),
  [`isReductive_centraliser_of_elementaryAbelian`](../AlgGroups/Structure/FixedPoints/CentraliserE.lean#L749)): if `G` is reductive and `E` is a finite abelian
  subgroup of `G(k)` of order prime to `char k`, then `C_G(E)°` is reductive. `E` is not assumed to
  lie in a torus. More generally `(G^Γ)°` is reductive for a finite abelian group `Γ` of order
  prime to `char k` acting on `G` ([`isReductive_fixedPoints_action`](../AlgGroups/Structure/FixedPoints/CentraliserE.lean#L529)).
- **The centre and maximal tori:** an element of `G(k)` in every maximal torus is central
  ([`mem_centre_of_forall_maximalTorus_mem`](../AlgGroups/Structure/GIT/Luna.lean#L329)). For `G` reductive the centre is contained in every
  maximal torus as a subgroup scheme ([`centreScheme_le_maximalTorus`](../AlgGroups/Structure/GIT/Luna.lean#L317)), and an element of `G(k)` is
  central if and only if it lies in every maximal torus ([`centre_kPoints_eq_iInter_maximalTori`](../AlgGroups/Structure/GIT/Luna.lean#L414)).
- **Levi subgroups and the Weyl group** ([`leviParabolicOrderIso`](../AlgGroups/Structure/Levi/LeviParabolic.lean#L137)): for `G` reductive with maximal
  torus `T` and `W = N_G(T)/T`, the map `L ↦ N_L(T)/T` is an isomorphism of ordered sets from the
  Levi subgroups containing `T` to the parabolic subgroups of `W`. Two such Levi subgroups are
  conjugate in `G` if and only if their images are conjugate in `W`
  ([`isLeviIdeal_conj_iff_leviWeyl_conj`](../AlgGroups/Structure/Levi/LeviParabolic.lean#L217)).
- **The radical of a reductive group** is the reduced identity component of its centre, and is a
  torus ([`radicalIdeal_eq_identityComponent_centre`](../AlgGroups/Structure/Radical/Basic.lean#L517), [`radical_isTorus_and_le_centreScheme`](../AlgGroups/Structure/Radical/Basic.lean#L472)).
- **Roots.** For `G` reductive, root spaces are one-dimensional ([`finrank_pdWeightSpace_eq_one_of_mem_rootSet`](../AlgGroups/Structure/Weyl/RankOne.lean#L1108)), the
  only roots proportional to `α` are `±α` ([`eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq'`](../AlgGroups/Structure/Weyl/Reflections.lean#L396)), and every
  root has a reflection in `W` ([`hasReflections`](../AlgGroups/Structure/Weyl/Reflections.lean#L509)).
- **Root subgroups** (`Structure/RootSubgroups`): for every cocharacter `λ`, `k[U_G(λ)]` is a
  polynomial ring in generators of positive `λ`-degree ([`exists_algEquiv_mvPolynomial_dynamicUnipotent`](../AlgGroups/Structure/RootSubgroups/Polynomial.lean#L208),
  any characteristic). For a root `α` of a connected reductive `G`, choose `λ ∈ Y(T)`
  with `⟨α,λ⟩ > 0`. Then `U_α := C_α ∩ U_G(λ)` satisfies
  `Lie U_α = 𝔤_α` ([`pointDerivationKill_rootSubgroupIdeal`](../AlgGroups/Structure/RootSubgroups/Basic.lean#L427)), there is a Hopf isomorphism
  `x_α : 𝔾ₐ ≅ U_α` ([`rootSubgroupBialgEquiv`](../AlgGroups/Structure/RootSubgroups/Coordinate.lean#L126)) with `t x_α(a) t⁻¹ = x_α(α(t) a)`
  ([`torusPt_mul_rootPt_mul_inv`](../AlgGroups/Structure/RootSubgroups/Coordinate.lean#L424)), and the roots defined by root subgroups in [`MaximalTorus`](../AlgGroups/Structure/Tori/MaximalTorus.lean) are exactly
  the weight roots ([`roots_eq_image_rootSet`](../AlgGroups/Structure/RootSubgroups/Comparison.lean#L522)). Multiplication `∏_{⟨α,λ⟩>0} U_α → U_G(λ)` is an
  isomorphism for any order of the factors ([`prodComorph_bijective`](../AlgGroups/Structure/RootSubgroups/ProductIso.lean#L519), [`existsUnique_prodPt_eq`](../AlgGroups/Structure/RootSubgroups/ProductIso.lean#L561)), and
  for roots `β ≠ ±α`, `[x_α(a), x_β(b)] = ∏ x_γ(f_γ(a,b))` where every monomial `a^i b^j` of `f_γ` has
  `i, j > 0` and `iα + jβ = γ` ([`commutator_rootPt`](../AlgGroups/Structure/RootSubgroups/Commutator.lean#L427)).
- **The homomorphism `φ_α : SL₂ → G`** ([`exists_sl2Hom`](../AlgGroups/Structure/RootSubgroups/SL2Diff.lean#L220), `Structure/RootSubgroups/SL2Diff`): for reductive `G`, a
  root `α` and a cocharacter `γ` realising `α^∨`, there are `c ≠ 0` and a Hopf algebra map
  `φ^* : k[G] → k[SL₂]` with `φ(x(a)) = x_α(a)`, `φ(y(b)) = x_{-α}(cb)`, `φ(diag(t,t⁻¹)) = γ(t)`, and
  `dφ` sends `E, F, H` to `e_α`, `c·e_{-α}`, `dγ(1)`. The proof uses the rank-one Bruhat
  decomposition on `k`-points ([`rankOne_bruhat`](../AlgGroups/Structure/RootSubgroups/Bruhat.lean#L316)) and the differential of `Ad` ([`AdR_toDualAlgHom`](../AlgGroups/Foundations/Lie/AdDiff.lean#L158)).
  Write `y(b) = x_{-α}(cb)` with the normalisation for which
  `x_α(1) y(-1) x_α(1)` represents the reflection. For `1+ab ≠ 0` the Steinberg relation is
  `x_α(a) y(b) = y(b/(1+ab)) α^∨(1+ab) x_α(a/(1+ab))` ([`rootPt_mul_steinY`](../AlgGroups/Structure/RootSubgroups/Steinberg.lean#L508)).
- **The types of the classical groups** (`Structure/Classical/Types`), over an algebraically closed field of
  any characteristic, for every maximal torus. `GL_{n+1}` and `SL_{n+1}` have type `A_n`
  ([`isOfDynkinType_gl_of_isMaxTorus`](../AlgGroups/Structure/Classical/Types.lean#L116), [`isOfDynkinType_sl_of_isMaxTorus`](../AlgGroups/Structure/Classical/Types.lean#L122)). For every nondegenerate
  alternating form `ω` on `k^{2m}`, `m ≥ 1`, `Sp(ω)` is connected reductive and simply connected of type
  `C_m` ([`isDomain_sp`](../AlgGroups/Structure/Classical/Types.lean#L214), [`isReductive_sp`](../AlgGroups/Structure/Classical/Types.lean#L220), [`isOfDynkinType_sp_of_card`](../AlgGroups/Structure/Classical/Types.lean#L239), [`isSimplyConnected_sp_of_card`](../AlgGroups/Structure/Classical/Types.lean#L247)). For
  every nonsingular quadratic form `q`, `SO(q)` is reductive ([`isReductive_so`](../AlgGroups/Structure/Classical/Types.lean#L309)), of type `D_m` in dimension
  `2m ≥ 4` and `B_m` in dimension `2m + 1 ≥ 3` ([`isOfDynkinType_so_even`](../AlgGroups/Structure/Classical/Types.lean#L336), [`isOfDynkinType_so_odd`](../AlgGroups/Structure/Classical/Types.lean#L343); here
  `D_2` means `A_1 × A_1`). In low rank, `Sp_2` and `SO_3` have type `A_1`, `Sp_4` type `B_2`, `SO_6` type
  `A_3`, and `SO_2` has no roots.
- **Dynkin classification of finite Cartan matrices**
  ([`Matrix.IsFiniteCartan.existsUnique_canonical_type`](../AlgGroups/RootData/DynkinUniqueness.lean#L246), [`rootPairing_existsUnique_canonical_type`](../AlgGroups/RootData/DynkinClassification.lean#L34)):
  every indecomposable finite Cartan matrix is permutation-equivalent to a unique canonical Dynkin
  type (`A_n` with `n ≥ 1`, `B_n` with `n ≥ 2`, `C_n` with `n ≥ 3`, `D_n` with `n ≥ 4`, `G_2`,
  `F_4`, `E_6`, `E_7`, `E_8`), with explicit determinants ([`SimpleDynkinType.det_cartanMatrix`](../AlgGroups/RootData/DynkinFamilies.lean#L1060)) and
  characterisations of bad, torsion, and very good primes via highest root/coroot coefficients
  ([`isBadPrime_iff_exists_dvd_highestRootCoeff`](../AlgGroups/RootData/DynkinClassification.lean#L89),
  [`isTorsionPrime_iff_exists_dvd_highestCorootCoeff`](../AlgGroups/RootData/DynkinClassification.lean#L203),
  [`isVeryGoodChar_iff_isGoodChar_and_not_dvd_det`](../AlgGroups/RootData/DynkinClassification.lean#L263)).
- **Root datum of a reductive group** ([`reductiveRootDatum`](../AlgGroups/Structure/RootDatum/RootDatumBridge.lean#L82)): every connected reductive group `G`
  with maximal torus `T` carries a reduced Mathlib `RootDatum` on `(X(T), Y(T))`.
- **Borel–de Siebenthal and Herpel's lemma** ([`herpel_lemma_rootDatum`](../AlgGroups/RootData/HerpelLemma.lean#L309),
  [`herpel_lemma_coroot_rootDatum`](../AlgGroups/RootData/HerpelLemma.lean#L334), [`herpel_lemma`](../AlgGroups/Structure/FixedPoints/Herpel.lean#L37), [`herpel_lemma_coroot`](../AlgGroups/Structure/FixedPoints/Herpel.lean#L51)): for any connected
  reductive group `G` (or finite reduced `RootDatum` with finitely generated `X`) and any prime `p` that is very good for `G`,
  neither `X(T)/ℤΨ` nor `Y(T)/ℤΨ^∨` has `p`-torsion for any closed subsystem `Ψ ⊆ Φ`. More
  precisely, `p` is not a torsion prime of `G` if and only if `Y(T)/ℤΨ^∨` has no `p`-torsion for
  every closed subsystem `Ψ ⊆ Φ` ([`not_isTorsionPrimeRootDatum_iff_no_closed_coroot_p_torsion`](../AlgGroups/RootData/HerpelLemma.lean#L364)).
- **Centre of the derived subgroup** ([`derived_centre_divisibility`](../AlgGroups/Structure/Radical/CentreDerived.lean#L3057),
  [`card_centreDerived_dvd_rootQuot_of_finite`](../AlgGroups/Structure/Radical/CentreDerived.lean#L3106), [`card_centreDerived_dvd_det`](../AlgGroups/Structure/Radical/CentreDerived.lean#L3151),
  [`not_dvd_centreDerived_of_isVeryGood`](../AlgGroups/Structure/Radical/CentreDerived.lean#L3168)): for a connected reductive group `H` with maximal torus
  `T`, take a maximal torus `T′ ≤ T` of the connected semisimple group `[H, H]` and write
  `Φ′` for its roots. The point group `Z([H, H])(k)` is finite. Its order divides
  `|X(T′)/ℤΦ′|`, which equals the dimension of the coordinate algebra of the scheme centre
  of `[H, H]` and divides `|det C|`. If `X(T)/ℤΦ` is finite, its order is also a multiple
  of both the point count and the coordinate algebra dimension.
- **Steinberg's theorem on torsion primes** ([`steinberg_torsion_primes_tfae`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L2871),
  [`centraliser_component_injects_corootQuot`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L2054), [`centraliser_connected_of_no_p_torsion`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L2448),
  [`finiteAbelianPSubgroup_contained_in_maxTorus_of_not_isTorsionPrime`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L3526),
  [`finiteAbelianPSubgroup_connected_centraliser_of_not_isTorsionPrime`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L3545),
  [`exists_finiteAbelianPSubgroup_not_in_maxTorus_of_isTorsionPrime`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L3564)): for a connected reductive
  group `G` over an algebraically closed field `k` and a prime `p ≠ char k`, the following are
  equivalent: (1) `p` is not a torsion prime of `G`; (2) `Y(T)/ℤΨ^∨` has no `p`-torsion for every
  closed subsystem `Ψ ⊆ Φ`; (3) every finite abelian `p`-subgroup of `G(k)` is contained in a
  maximal torus; (4) every finite abelian `p`-subgroup of `G(k)` has connected centraliser. Also
  instantiated for very good primes ([`finiteAbelianPSubgroup_contained_in_maxTorus_of_isVeryGood`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L3587),
  [`finiteAbelianPSubgroup_connected_centraliser_of_isVeryGood`](../AlgGroups/Structure/FixedPoints/SteinbergTorsion.lean#L3605)).
- **Normalisers of Levi subgroups** ([`exists_eq_mul_of_mem_leviNormaliser`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L206),
  [`mem_leviNormaliser_iff_mem_normaliser`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L236), [`leviNormaliserQuotEquiv`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L356),
  [`le_of_forall_mem_leviNormaliser`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L435), [`leviNormaliser_le_iff`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L456), [`exists_leviNormaliser_le_conj_iff`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L507),
  [`exists_conj_isLeviIdeal_le`](../AlgGroups/Structure/Levi/LeviNormaliser.lean#L542)): for a connected reductive group `G` with maximal torus `T` and a
  Levi subgroup `L ⊇ T`, `N_G(L) = L·(N_G(L) ∩ N_G(T))`; an element of `N_G(T)` normalises `L` iff
  its image in `W` normalises `W_L`; `N_G(L)(k)/L(k) ≅ N_W(W_L)/W_L` (so it is finite); every
  connected reduced closed subgroup normalising `L` lies in `L` (`N_G(L)° = L`); for Levi subgroups
  `L₁, L₂ ⊇ T`, `N_G(L₁) ≤ N_G(L₂)` iff `W_{L₁} ≤ W_{L₂}` and `N_W(W_{L₁}) ≤ N_W(W_{L₂})`, and
  `N_G(L₁)` lies in a conjugate of `N_G(L₂)` iff both Weyl inclusions hold
  with `W_{L₂}` replaced by the same `W`-conjugate. Every Levi subgroup is conjugate to one containing `T`.
- **Centralisers of `p`-subgroups for very good `p`** ([`finite_fundamentalGroup_and_card_dvd_det`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L219),
  [`not_dvd_fundamentalGroup_derived_of_isVeryGood`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L692), [`rootsTrivialOnClosed_of_isVeryGood`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L460),
  [`isLeviIdeal_centraliserIdentityIdeal`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L585), [`mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L187),
  [`centraliser_isLevi_and_normaliser_le_of_isVeryGood`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L625)): for a finite reduced root datum,
  `Ω/im(X → Ω)` is finite of order
  dividing the Cartan determinant ([`RootDatumFundamentalGroup`](../AlgGroups/Structure/FixedPoints/VeryGoodCentralisers.lean#L216)); if `p` is very good for a connected
  reductive group `G` then `p ∤ |Ω'/X(T')|` for a maximal torus `T'` of `[G,G]`. If `E ≤ T(k)` is finite of order
  invertible in `k` and the roots trivial on `E` satisfy `Φ_E = Φ ∩ ℚΦ_E`, then `C_G(E)°` is a Levi subgroup `C_G(λ)`. For a very
  good prime `p ≠ char k` and a finite `p`-subgroup `E ≤ T(k)`, `L = C_G(E)°` is a Levi
  containing `T` with `L(k) = C_{G(k)}(E)`. It is proper iff `E` is non-central and
  `N_{G(k)}(E)` normalises `L`.
- **Centres of Levi subgroups** ([`subgroupCentre_killSubgroup_eq_torusKernel`](../AlgGroups/Structure/Levi/LeviCentre.lean#L728), [`torusKernelEquivHom`](../AlgGroups/Structure/Levi/LeviCentre.lean#L417),
  [`natCard_centrePTorsion_eq_pow_finrank`](../AlgGroups/Structure/Levi/LeviCentre.lean#L878), [`eq_of_centrePTorsion_le_subgroupCentre`](../AlgGroups/Structure/Levi/LeviCentre.lean#L1032),
  [`centraliser_centrePTorsion_eq_killSubgroup_of_isVeryGood`](../AlgGroups/Structure/Levi/LeviCentre.lean#L1123)): for a Levi subgroup `L ⊇ T` of a connected
  reductive group `G`, `Z(L(k)) = ⋂_{α∈Φ_L} ker α ≤ T(k)` is isomorphic to `Hom(X/ℤΦ_L, kˣ)`.
  For a prime `p ≠ char k`, `Z(L(k))[p]` has `|Hom(X/ℤΦ_L, ℤ/p)|` elements, hence `p^r`
  with `r` the rank of `X/ℤΦ_L` when this quotient has no `p`-torsion. If in addition
  `p` is very good and `L ≠ G`, then `Z(L(k))[p] ≠ 1` and `C_{G(k)}(Z(L(k))[p]) = L(k)`.
- **The quotient by the centre** ([`exists_isCentreQuotient`](../AlgGroups/Structure/CentreQuotient/Basic.lean#L692), `IsCentreQuotient.isReductive`,
  [`IsCentreQuotient.isMaxTorusIdeal_pushIdeal`](../AlgGroups/Structure/CentreQuotient/Basic.lean#L859), [`IsCentreQuotient.leviIdealEquiv`](../AlgGroups/Structure/CentreQuotient/Basic.lean#L1065),
  [`IsCentreQuotient.map_leviNormaliser_pushIdeal`](../AlgGroups/Structure/CentreQuotient/Basic.lean#L1114), `IsCentreQuotient.weylEquiv`,
  [`IsCentreQuotient.isVeryGoodCharGroup`](../AlgGroups/Structure/CentreQuotient/Weyl.lean#L1227)): there is a
  homomorphism `π : G → G′` with injective comorphism, surjective on `k`-points with
  kernel `Z(G(k))` there. For reductive `G`, any such `G′` is connected reductive.
  The map takes maximal tori to maximal tori and induces a bijection of Levi subgroups.
  On points, `π⁻¹(π(L(k))) = L(k)` and `π(N_G(L)(k)) = N_{G′}(π(L))(k)`.
  It also induces an isomorphism of Weyl groups. Roots of `G'` pull back to positive multiples of roots of `G` (only point-level data is used,
  so `B_n` and `C_n` may be exchanged in characteristic 2), and a prime very good for `G` is very good for `G'`.
- **Borel subgroups** ([`malleTestermanBorelCover`](../AlgGroups/Structure/Borel/BorelCover.lean#L27), [`exists_bruhat`](../AlgGroups/Structure/Kempf/BruhatDecomposition.lean#L184)): `G(k)` is covered by the conjugates of `B(k)` for a Borel subgroup `B`, and
  `G(k) = B N_G(T) B` for `G` reductive and `B = P_λ`, `λ` a regular cocharacter of `T`.
- **Kempf's optimality theorem** ([`kempfOptimal_of_form`](../AlgGroups/Structure/Kempf/KempfTheorem.lean#L152), [`kempfOptimal_weylLength`](../AlgGroups/Structure/Kempf/KempfTheorem.lean#L186)), for `G` connected reductive acting on `Lie G` and the length
  given by an invariant form.
- **The isomorphism theorem** ([`isomorphismTheoremSC`](../ReductiveReps/Isomorphism/SimplyConnected.lean#L185)): two simply connected groups of the same simple Dynkin type are isomorphic, by an isomorphism which
  matches given maximal tori. The proof follows Steinberg (J. Algebra 216 (1999)).
- **Simply connected covers** ([`centralIsogenyFromSimplyConnected`](../ReductiveReps/Isomorphism/SimplyConnectedCover.lean#L222), [`simplyConnectedCoversOfLeviComponents`](../ReductiveReps/Isomorphism/LeviComponentCovers.lean#L345)): every semisimple group is the image of a
  simply connected group under a central isogeny.
- **The existence theorem** for simply connected simple groups ([`simplyConnectedGroupExists`](../CompleteReducibility/FoldedTypes.lean#L157)), over every algebraically closed field: type `E₈` from its
  Lie algebra ([`exists_group_E8`](../ReductiveReps/Existence/E8.lean#L90)), `E₇` and `E₆` via derived groups of Levi subgroups of `E₈`
  and simply connected covers, `F₄` and `G₂` by folding ([`exists_folding`](../CompleteReducibility/FoldedTypes.lean#L34)), the others from the classical groups.
- **The Hilbert–Mumford theorem** ([`exists_cochar_of_place`](../ReductiveReps/GIT/HilbertMumford.lean#L471), [`exists_cochar_of_algHom`](../ReductiveReps/GIT/OrbitLimit.lean#L39)).
  For connected reductive `G` and two finite-dimensional rational modules the place
  or orbit-algebra hypotheses give a cocharacter with weights at least zero on
  the first vector and at least one on the second.

## Affine actions, centralisers and flags

- [`AffineDynamics.AlgebraAction.equiv`](../AlgGroups/Foundations/AffineActions/AlgebraAction.lean)
  identifies actions of an affine group scheme on an affine scheme with natural actions on
  algebra-valued points over a commutative ring.
- [`centraliserIdeal_closure`](../AlgGroups/Structure/Centralizers/CentralizerClosure.lean)
  identifies the scheme centraliser of a subgroup of rational points with that of its
  Zariski closure over any field.
- [`Submodule.exists_pair_adapted_basis`](../AlgGroups/LinearAlgebra/Flags/PairedBases.lean)
  gives a single basis adapted to two finite flags over a division ring.
- For a finite chain of submodules preserved by a family of endomorphisms, fix one
  invariant splitting. [`Submodule.splittingCoordinates`](../AlgGroups/LinearAlgebra/Splittings/ChainCoordinates.lean)
  parametrises all invariant splittings by strictly lowering maps commuting with the family.
  In finite dimension over a field of order `q`, their number is `q^d` for the dimension
  `d` of this space of maps
  ([`Submodule.card_invariantSplittings`](../AlgGroups/LinearAlgebra/Splittings/ChainLoweringSpace.lean)).

## The integral model of split G2

Import `AlgGroups.Structure.G2.Integral` and use the namespace `SplitG2`.
The model is the simultaneous stabiliser of a [quadratic form and an alternating
trilinear form](../AlgGroups/Structure/G2/Forms/Basic.lean) in dimension seven.

- [`integralGroup`](../AlgGroups/Structure/G2/Integral/Equations.lean) gives the closed subgroup
  of GL₇ defined by 63 equations. Its coordinate algebra commutes with arbitrary base change
  ([`integralEquiv`](../AlgGroups/Structure/G2/Integral/BaseChange.lean)).
- Over a local ring the elementary root transformations generate the whole group of simultaneous
  isometries ([`local_generation`](../AlgGroups/Structure/G2/Integral/LocalGeneration.lean)).
  Lifting these transformations gives [smoothness](../AlgGroups/Structure/G2/Integral/Smooth.lean)
  over any commutative base ring ([`integral_smooth_scheme`](../AlgGroups/Structure/G2/Integral/Smooth.lean#L66)).
- [`exists_bigCellIso`](../AlgGroups/Structure/G2/Integral/BigCellIso.lean) describes the
  principal open where the first two leading principal minors are units. Its coordinates
  are twelve affine and two invertible parameters.
- For a finite local ring with maximal ideal `𝔪` and residue field of order `q`, the
  number of points is `|𝔪|^14 q^6 (q^6 − 1)(q^2 − 1)`
  ([`card_schemePoints`](../AlgGroups/Structure/G2/Integral/Points.lean)).

## Simple modules of reductive groups

Here `G` is connected reductive over an algebraically closed field `k`, `T` is a maximal torus and
`b` is a base of the roots. Modules are finite-dimensional and rational.

- **Classification by highest weights** ([`hasSimple_iff_dominant`](../ReductiveReps/HighestWeight/Existence.lean#L34), [`exists_equiv_of_isHighest`](../ReductiveReps/HighestWeight/Basic.lean#L311)): a
  character of `T` is the highest weight of a simple module if and only if it is dominant, and the
  module is then unique up to isomorphism.
- **Curtis's theorem** ([`infAlg_eq_top`](../ReductiveReps/HighestWeight/Restricted.lean#L275)): for `char k = p`, if `V` is simple with restricted highest
  weight, then the conjugates of the first-order root operators generate the algebra `End V`.
- **Steinberg's tensor product theorem** ([`steinberg_tensor_product`](../ReductiveReps/HighestWeight/Steinberg.lean#L164), [`exists_steinberg`](../ReductiveReps/HighestWeight/Existence.lean#L40)): if
  `char k = p`, `λ₀` is restricted, `λ₁` is dominant and `r ≥ 1`, then
  `L(λ₀ + p^r λ₁) ≅ L(λ₀) ⊗ L(λ₁)^[r]`.
- **Modules of small dimension are semisimple** ([`allSS_two_mul`](../ReductiveReps/SmallModules/Main.lean#L73), in `ReductiveReps/SmallModules`): let `G` be a simply connected group of simple type and rank at least two over an
  algebraically closed field of characteristic `p ≠ 2`. Then every rational module of dimension less than `2p` is semisimple.
  - This is weaker than a theorem of McNinch, *Dimensional criteria for semisimplicity of representations* (Proc. London Math. Soc. (3) 76, 1998), Corollary 1.1.1: modules of
    dimension at most `rp` are semisimple, where `r` is the rank. For modules of dimension at most `p`, and all connected reductive groups, see Jantzen, *Low dimensional
    representations of reductive groups are semisimple* (in: Algebraic Groups and Lie Groups, Cambridge University Press, 1997), Proposition 3.2.
  - The proof uses the Casimir operator, linkage for the classical types and `G₂`, and lower bounds for the number of weights of a module.
- **Small modules for `SL₂` with a form** ([`SL2Form.isSemisimple_of_form`](../ReductiveReps/SL2/SmallForm.lean#L93)): a rational `SL₂`-module of dimension less than `2p` with a nondegenerate reflexive invariant form is
  semisimple.

## Complete reducibility and dynamic subgroups

- **`GL_n` is reductive** ([`isReductive_GLScheme`](../AlgGroups/Foundations/GLReductive/Main.lean#L212)): over any field, `GL_n` is affine, smooth, and
  every smooth normal unipotent closed subgroup scheme of its geometric fibre is trivial.
- **Dynamic subgroup schemes** ([`dynamicParabolicScheme_pointsSubgroup`](../AlgGroups/Structure/Dynamic/DynamicScheme.lean#L648),
  [`dynamicLeviScheme_pointsSubgroup`](../AlgGroups/Structure/Dynamic/DynamicScheme.lean#L656), [`dynamicUnipotentScheme_pointsSubgroup`](../AlgGroups/Structure/Dynamic/DynamicScheme.lean#L664)): over any
  commutative ring `R`, the `R`-points of the schemes `P_λ`, `L_λ`, `U_λ` are the subgroups
  defined by limits.
- **Lemma 6.2(i) of Bate–Martin–Röhrle** ([`exists_nat_forall_lemma_6_2_i`](../AlgGroups/Structure/Dynamic/CommutingCocharacters.lean#L1364)): for cocharacters `λ`,
  `μ` of a commutative closed subgroup scheme of an affine group scheme of finite type over any
  commutative ring `R`, for all large `m` one has on `R`-points
  `P_{mλ+μ} = P_μ(L_λ) ⋉ U_λ`, `L_{mλ+μ} = L_λ ∩ L_μ`,
  `P_{mλ+μ} ⊆ P_λ` and `U_λ ⊆ U_{mλ+μ}`. The Levi statement and the inclusions also hold for the
  subgroup schemes. The proof is by weights on the coordinate ring.
- **The diagonal torus of `GL_m`** is a split torus over any commutative ring
  ([`isSplitTorus_diagTorus`](../AlgGroups/Structure/Tori/MaximalTorus.lean#L517)), a maximal split torus over an algebraically closed field
  ([`isMaximalSplitTorus_diagTorus`](../AlgGroups/Structure/Tori/MaximalTorus.lean#L881)), and `ε_i − ε_j` (`i ≠ j`) are roots, with the elementary
  subgroups as root subgroups ([`isRoot_diagTorus`](../AlgGroups/Structure/Tori/MaximalTorus.lean#L785)).
- **Rational points detect containment** over an algebraically closed field when the source
  subgroup scheme `H` is reduced and locally of finite type and the target is cut out by
  a Hopf ideal ([`ClosedSubgroupScheme.le_ofHopfIdeal_iff_pointsSubgroup_le`](../AlgGroups/Foundations/SubgroupOrder.lean#L351)).
- **Scheme and point versions agree** ([`ClosedSubgroupScheme.isRelativelyGCompletelyReducible_iff_pointsSubgroup`](../CompleteReducibility/SchemeCR.lean#L156)
  and three analogues) over an algebraically closed field with `G` of finite type and `H`
  reduced and locally of finite type. The two irreducibility comparisons assume `G` reduced.
  The two complete-reducibility comparisons assume [`DynamicParabolicsReduced`](../AlgGroups/Structure/Dynamic/SchemeContainment.lean#L85), which holds
  for `G` reduced of finite type ([`dynamicParabolicsReduced_of_isReduced`](../AlgGroups/Structure/Dynamic/ParabolicsReduced.lean#L27)).
- **Relative complete reducibility with respect to `G` is `G`-complete reducibility**
  ([`isRelativelyGCompletelyReducible_top_iff`](../CompleteReducibility/RelativeCR.lean#L164)), and relative complete reducibility is invariant
  under conjugation by points of `K` ([`isRelativelyGCompletelyReducible_conj_iff`](../CompleteReducibility/RelativeCR.lean#L292)).
- **Conjugacy of R-Levi subgroups** ([`leviConjugacy_of_isReductive`](../AlgGroups/Structure/Levi/LeviConjugacy.lean#L711)): let `G` be reductive, not
  necessarily connected, over an algebraically closed field, and `K` a closed subgroup scheme. If
  `λ, μ ∈ Y(K)` and `P_λ = P_μ`, then `L_{u·λ} = L_μ` for some `u ∈ U_λ ∩ K`. For `K = G`, any two
  R-Levi subgroups of an R-parabolic subgroup are conjugate under `U_λ`
  ([`exists_dynamicUnipotent_dynamicLevi_conj_eq`](../AlgGroups/Structure/Levi/LeviConjugacy.lean#L743)). `K` is not assumed to be reductive.
- **Unipotent radicals** ([`unipotentRadicalOfPoints_dynamicParabolic`](../AlgGroups/Structure/Radical/UnipotentRadicalParabolic.lean#L883),
  [`dynamicUnipotent_inf_pointsSubgroup_eq_unipotentRadicalOfPoints`](../AlgGroups/Structure/Radical/UnipotentRadicalRelative.lean#L717)): over an algebraically closed
  field, `R_u(P_λ) = U_λ` for `G` reductive, not necessarily connected. If `K` is a reductive closed
  subgroup of an affine algebraic group `G` and `λ ∈ Y(K)`, then `R_u(P_λ(K)) = U_λ ∩ K`.
- **Lemma 2.6(ii) of the relative complete reducibility paper**
  ([`isRelativelyGCompletelyReducible_iff_exists_mem_unipotentRadical`](../CompleteReducibility/UnipotentRadicalCR.lean#L39)): over an algebraically closed
  field `k`, for `G` and `K` reductive and `H ≤ G(k)`,
  `H` is relatively `G`-completely reducible with respect to `K` if and only if, for every
  `λ ∈ Y(K)` with `H ≤ P_λ`, there is `u ∈ R_u(P_λ(K))` with `H ≤ L_{u·λ}`. With `U_λ ∩ K` in place
  of `R_u(P_λ(K))` this holds for every closed subgroup scheme `K` ([`LeviConjugacyImpliesUnipotentConjCondition`](../CompleteReducibility/RelativeCR.lean#L230),
  [`isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive`](../CompleteReducibility/LeviConjugacyCR.lean#L35)).
- **Lemma 6.2 of Bate–Martin–Röhrle**, over an algebraically closed field: part (i) when `λ(k*)` and
  `μ(k*)` commute ([`BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute`](../AlgGroups/Structure/Dynamic/ParabolicIntersection.lean#L863)); part (ii), that the R-parabolic subgroups contained in
  `P_λ` are the groups `P_μ(L_λ) ⋉ U_λ` ([`BMR.parabolicsInParabolic_description`](../AlgGroups/Structure/Dynamic/ParabolicsInParabolic.lean#L458), `G` reductive); part (iii),
  when `L_λ` and `L_μ` contain a common maximal torus, the factorisation on `k`-points
  of `P_λ ∩ P_μ` ([`BMR.parabolicIntersection_decomposition`](../AlgGroups/Structure/Dynamic/ParabolicIntersection.lean#L326), any affine algebraic group) and of `R_u(P_λ ∩ P_μ)`
  ([`unipotentRadical_parabolicIntersection_decomposition`](../AlgGroups/Structure/Radical/UnipotentRadicalRelative.lean#L629), `G` reductive).
- **`GL_n`-complete reducibility of `H ≤ GL_n(k)` is semisimplicity** of `kⁿ` as an `H`-module
  ([`GL.isGCompletelyReducible_iff_isSemisimpleRepresentation`](../CompleteReducibility/MathlibBridge.lean#L120)), over any field, with cocharacters
  defined over that field.

### On relative complete reducibility

The [paper index](on-relative-complete-reducibility.md) links the numbered statements
to their Lean proofs, including the closed-orbit, maximal parabolic, flag and
ground-field criteria. Use `import Papers.OnRelativeCompleteReducibility`.

### Relative complete reducibility and normalised subgroups

For reductive `G` and `K` over algebraically closed `k`, take the reduced
normaliser `N` of `K°`. Supply a morphism to a reduced affine algebraic
group that is surjective on `k`-points with kernel `C_G(K°)(k)`.
For a closed subgroup `H` of `N`, [`NormalisedSubgroups.theorem_1`](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Main.lean#L96)
identifies relative complete reducibility of `H(k)` with complete
reducibility of its image. [`NormalisedSubgroups.comparison_points`](../Papers/RelativeCompleteReducibilityAndNormalisedSubgroups/Normaliser/Main.lean#L32)
applies to arbitrary subgroups of `N(k)`.
The [paper index](relative-complete-reducibility-and-normalised-subgroups.md)
also covers the orbit comparisons, separability, Lie algebras, rationality,
the [qualifications](normalised/discrepancies.md) and the
[exceptional-factor hypotheses](relative-complete-reducibility-and-normalised-subgroups.md#exceptional-factor-inputs).
Use `import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups`.

### Relative complete reducibility in split G₂

In Theorem A.1 of *On relative complete reducibility*, for two singular lines or two
singular planes `U, W`, the condition `U ∩ W⊥ = 0` already implies the corresponding
direct sums. For lines this includes the direct sums involving their associated
three-spaces. See [`SplitG2.sums_line` and `SplitG2.sums_plane`](../CompleteReducibility/Relative/G2Sums.lean).

### Theorems of Bate, Martin, Röhrle, Serre and Borel–Tits

Here `k` is algebraically closed. Unless stated, `G` is reductive and may be disconnected.

- **Normal subgroups, centralisers and normalisers.** For a `G`-completely
  reducible subgroup of `G(k)` these are all `G`-completely reducible
  ([`isGCompletelyReducible_of_normalises`](../CompleteReducibility/DisconnectedKempf.lean#L476), [`isGCompletelyReducible_centraliser`](../CompleteReducibility/DisconnectedKempf.lean#L784),
  [`isGCompletelyReducible_normaliser`](../CompleteReducibility/DisconnectedKempf.lean#L749)). The identity component of the Zariski
  closure of any such subgroup is reductive
  ([`isReductive_closureIdentity_of_isGCompletelyReducible`](../CompleteReducibility/DisconnectedKempf.lean#L562)).
- **Changing the ambient group.** For `X ≤ N(k)`, `G`-cr is equivalent to `N`-cr
  when `N` is reduced closed and normal or has finite index on points
  ([`isGCompletelyReducible_map_pull_iff_of_normal`](../CompleteReducibility/NormalSubgroupRelative.lean#L145),
  [`isGCompletelyReducible_map_pull_iff_of_index_ne_zero`](../CompleteReducibility/FiniteIndexCR.lean#L38)). This also holds for
  R-Levi subgroups of possibly disconnected `G` ([`isGCompletelyReducible_levi_iff_disc`](../CompleteReducibility/DisconnectedKempf.lean#L214)).
- **Linearly reductive actions.** For a reduced linearly reductive affine group
  acting by automorphisms on connected `G`, the fixed identity component is
  reductive. For closed point subgroups in that component one can test complete
  reducibility there or in `G` ([`centraliserLinearlyReductiveCR`](../CompleteReducibility/FixedPointsCR.lean#L165)).
  The cyclic case ([`fixedPointsFiniteOrderCR`](../CompleteReducibility/FiniteOrderCR.lean#L201)) uses finite order invertible in `k`.
- **Isogenies.** Compare point images and preimages for connected reductive groups
  using [`gcrUnderNonDegenerateEpi`](../CompleteReducibility/EpimorphismCR.lean#L146) and [`gcrUnderCentralIsogeny`](../CompleteReducibility/EpimorphismCR.lean#L154).
- **Classical groups.** In characteristic different from two, test the points of
  a closed subgroup of `Sp(V)` or `SO(V)` in the classical group or in `GL(V)`
  ([`FormsCR.spGCRIffGLGCR`](../CompleteReducibility/ClassicalFormsCR.lean#L1096), [`FormsCR.soGCRIffGLGCR`](../CompleteReducibility/ClassicalFormsCR.lean#L1100)). The alternating form or
  the polar form of the quadratic form must be nondegenerate.
- **Closed orbits** ([`gcrIffClosedOrbitTuples`](../CompleteReducibility/ClosedOrbits.lean#L272)): a tuple in `G^n` generates a `G`-completely reducible subgroup if and only if its orbit under
  simultaneous conjugation is closed.
- **Simple factors.** For connected `G` and a connected reduced closed subgroup `X`,
  pull `X(k)` back along the multiplication isogeny and project to each simple
  factor. Then `X(k)` is `G`-cr iff the identity components of these projections
  are completely reducible in their factors
  ([`isGCompletelyReducible_iff_forall_connectedProjection`](../CompleteReducibility/ProductCR.lean#L563)).
  The formulation [`productCRViaIsogeny`](../CompleteReducibility/ProductCR.lean#L575) additionally assumes `X` reductive.
- **Commuting subgroups of classical groups** ([`classicalFactorCommutingGCR`](../CompleteReducibility/ClassicalCommutingCR.lean#L268)): the product of two commuting connected completely reducible subgroups of a
  simple group of classical type is completely reducible, in good characteristic or if `p > 3`.
- **Characteristic zero** ([`serreCharZeroCR`](../CompleteReducibility/CharZeroCR.lean#L62)): a connected closed subgroup of a connected reductive `G` is `G`-completely reducible if and only if it is reductive.
- **The Borel–Tits theorem.** For connected `G` and a reduced closed unipotent
  `U` in a Borel, [`malleTestermanBorelTits`](../CompleteReducibility/BorelTits.lean#L245) gives `λ` with `U(k) ≤ U_λ(k)`
  and `N_{G(k)}(U(k)) ≤ P_λ(k)`.
- **Parabolic subgroups over a subfield** come from cocharacters over it ([`parabolicOverSubfieldIsDynamic`](../CompleteReducibility/ParabolicOverSubfield.lean#L55)), for `G` connected.

### Connected reductive subgroups of classical groups

The modules are in `CompleteReducibility/SerreRankBound/Classical`.

- **Characteristic larger than the rank** ([`SerreRankBound.isGCompletelyReducible_of_isClassical_of_rank_lt`](../CompleteReducibility/SerreRankBound/Classical/Main.lean#L183)): let `G` be a connected reductive group of type `A_r`, `B_r`, `C_r` or
  `D_r` over an algebraically closed field of characteristic `p > r`. The ranks
  start at 1, 2, 3 and 4 respectively. Then every connected reductive subgroup of `G` is `G`-completely reducible.
  - This is the case of connected subgroups of classical groups in Serre, *Complète réductibilité* (Astérisque 299, 2005), Théorème 4.4. Serre attributes it to Jantzen for type `A`, and to
    McNinch for the types `B`, `C` and `D`, where it is a statement on self-dual modules of dimension less than `2p`.
  - `G` need not be simply connected. [`SerreRankBound.reductiveSubgroupsGCR_of_simpleFactorType`](../CompleteReducibility/SerreRankBound/Classical/Main.lean#L167) is the version for several simple factors.
  - The proof uses semisimplicity for rational modules of connected reductive groups
    of dimension less than `2p` carrying a nondegenerate invariant reflexive bilinear
    form in **odd** characteristic `p`
    ([`Comodule.isSemisimpleRepresentation_of_form`](../CompleteReducibility/SerreRankBound/Classical/SmallModules.lean#L180)), and that the assertion is invariant under isogenies ([`ReductiveSubgroupsGCR.of_isogeny`](../CompleteReducibility/SerreRankBound/Classical/Isogeny.lean#L134)).
- **Rational modules of dimension at most `p`** of connected reductive groups
  are semisimple, including when `p = 2` ([`Comodule.isSemisimpleRepresentation_of_finrank_le`](../CompleteReducibility/SerreRankBound/Classical/SmallModules.lean#L175); Jantzen 1997, Proposition 3.2).

### Images of `SL₂` in exceptional groups

The modules are in `CompleteReducibility/SerreRankBound`.

- **Characteristic larger than the rank** ([`SerreRankBound.isGCompletelyReducible_range_of_rank_lt`](../CompleteReducibility/SerreRankBound/Main.lean#L90)): let `G` be a simply connected group of type `F₄`, `E₆`, `E₇` or `E₈` over an
  algebraically closed field of characteristic `p`, where `p` is larger than the rank of `G`. Then the image of every homomorphism from `SL₂` to `G` is `G`-completely reducible.
  - This is the case of images of `SL₂` in Serre, *Complète réductibilité* (Astérisque 299, 2005), Théorème 4.4, which for exceptional groups is due to Liebeck and Seitz
    (Mem. Amer. Math. Soc. 580, 1996, Theorem 1).
  - The proof is different and uses no classification of subgroups. Other connected reductive subgroups of exceptional groups, and type `G₂`, are not treated.
- **A bound in terms of heights of roots** ([`SerreRankBound.SerreA1.gcr_of_heights`](../CompleteReducibility/SerreRankBound/Char/Height.lean#L435)): the criterion which is used for all but finitely many `p`.
- **First cohomology of `SL₂`** for finite-dimensional rational modules
  over an algebraically closed field of odd characteristic ([`SL2Ext.exists_fixed_or_section`](../ReductiveReps/SL2/ExtSimple.lean#L968)): if an extension of the trivial module by `W` does not split, then `W` has a composition factor
  `(L(p - 2) ⊗ L(1)^[1])^[i]`.
- **Complete reducibility from cohomology** ([`SerreRankBound.LevelCohomology.gcr_of_levelSplits`](../CompleteReducibility/SerreRankBound/Support/Levels.lean#L309)): let
  `φ : Y → G` with `Y` connected reduced affine and `G` connected reductive.
  Choose `P_c` minimal among parabolics containing the image on points.
  If rational `H¹(Y, 𝔤ₙ)` vanishes for every positive level `n`, with action
  through the Levi projection of `φ`, then the image on `k`-points is `G`-cr.
  The Lean hypothesis `LevelSplits` uses splitting of extensions.
