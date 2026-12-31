# Main results


## Structure theory

Here `k` is an algebraically closed field and `G = Spec A` is a connected affine algebraic group
over `k`, that is, `A` is a commutative Hopf algebra of finite type over `k` and a domain. Closed
subgroups are given by Hopf ideals of `A`.

- **Maximal tori are conjugate** under `G(k)` (`maximalTori_conjugate`,
  `maximalTori_conjugate_closedSubgroupScheme`).
- **Every semisimple element of `G(k)` lies in a maximal torus**
  (`exists_maximalTorus_mem_of_isSemisimple`).
- **Maximal tori are self-centralising in reductive groups**
  (`centraliserIdeal_maximalTorus_eq_self`): `C_G(T) = T` as subgroup schemes.
- **Centralisers of finite abelian subgroups**
  (`isReductive_centraliser_identityComponent_of_finite`,
  `isReductive_centraliser_of_elementaryAbelian`): if `G` is reductive and `E` is a finite abelian
  subgroup of `G(k)` of order prime to `char k`, then `C_G(E)°` is reductive. `E` is not assumed to
  lie in a torus. More generally `(G^Γ)°` is reductive for a finite abelian group `Γ` of order
  prime to `char k` acting on `G` (`isReductive_fixedPoints_action`).
- **The centre and maximal tori:** an element of `G(k)` in every maximal torus is central
  (`mem_centre_of_forall_maximalTorus_mem`). For `G` reductive the centre is contained in every
  maximal torus as a subgroup scheme (`centreScheme_le_maximalTorus`), and an element of `G(k)` is
  central if and only if it lies in every maximal torus (`centre_kPoints_eq_iInter_maximalTori`).
- **Levi subgroups and the Weyl group** (`leviParabolicOrderIso`): for `G` reductive with maximal
  torus `T` and `W = N_G(T)/T`, the map `L ↦ N_L(T)/T` is an isomorphism of ordered sets from the
  Levi subgroups containing `T` to the parabolic subgroups of `W`. Two such Levi subgroups are
  conjugate in `G` if and only if their images are conjugate in `W`
  (`isLeviIdeal_conj_iff_leviWeyl_conj`).
- **The radical of a reductive group** is the reduced identity component of its centre, and is a
  torus (`radicalIdeal_eq_identityComponent_centre`, `radical_isTorus_and_le_centreScheme`).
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
- **Centre of the derived subgroup** (`derived_centre_divisibility`,
  `card_centreDerived_dvd_rootQuot_of_finite`, `card_centreDerived_dvd_det`,
  `not_dvd_centreDerived_of_isVeryGood`): for a connected reductive group `H` with maximal torus
  `T`, the derived subgroup `[H, H]` is connected semisimple, its centre `Z([H, H])(k)` is finite,
  and `|Z([H, H])(k)|` divides the order of the torsion subgroup of `X(T)/ℤΦ` (hence divides
  `|X(T)/ℤΦ|` when finite, and divides `|det C|`).
- **Steinberg's theorem on torsion primes** (`steinberg_torsion_primes_tfae`,
  `centraliser_component_injects_corootQuot`, `centraliser_connected_of_no_p_torsion`,
  `finiteAbelianPSubgroup_contained_in_maxTorus_of_not_isTorsionPrime`,
  `finiteAbelianPSubgroup_connected_centraliser_of_not_isTorsionPrime`,
  `exists_finiteAbelianPSubgroup_not_in_maxTorus_of_isTorsionPrime`): for a connected reductive
  group `G` over an algebraically closed field `k` and a prime `p ≠ char k`, the following are
  equivalent: (1) `p` is not a torsion prime of `G`; (2) `Y(T)/ℤΨ^∨` has no `p`-torsion for every
  closed subsystem `Ψ ⊆ Φ`; (3) every finite abelian `p`-subgroup of `G(k)` is contained in a
  maximal torus; (4) every finite abelian `p`-subgroup of `G(k)` has connected centraliser. Also
  instantiated for very good primes (`finiteAbelianPSubgroup_contained_in_maxTorus_of_isVeryGood`,
  `finiteAbelianPSubgroup_connected_centraliser_of_isVeryGood`).
- **Normalisers of Levi subgroups** (`exists_eq_mul_of_mem_leviNormaliser`,
  `mem_leviNormaliser_iff_mem_normaliser`, `leviNormaliserQuotEquiv`,
  `le_of_forall_mem_leviNormaliser`, `leviNormaliser_le_iff`, `exists_leviNormaliser_le_conj_iff`,
  `exists_conj_isLeviIdeal_le`): for a connected reductive group `G` with maximal torus `T` and a
  Levi subgroup `L ⊇ T`, `N_G(L) = L·(N_G(L) ∩ N_G(T))`; an element of `N_G(T)` normalises `L` iff
  its image in `W` normalises `W_L`; `N_G(L)(k)/L(k) ≅ N_W(W_L)/W_L` (so it is finite); every
  connected closed subgroup normalising `L` lies in `L` (`N_G(L)° = L`); for Levi subgroups
  `L₁, L₂ ⊇ T`, `N_G(L₁) ≤ N_G(L₂)` iff `W_{L₁} ≤ W_{L₂}` and `N_W(W_{L₁}) ≤ N_W(W_{L₂})`, and
  `N_G(L₁)` lies in a conjugate of `N_G(L₂)` iff the same holds for `W_{L₁}` and some `W`-conjugate
  of `W_{L₂}`. Every Levi subgroup is conjugate to one containing `T`.
- **Centralisers of `p`-subgroups for very good `p`** (`finite_fundamentalGroup_and_card_dvd_det`,
  `not_dvd_fundamentalGroup_derived_of_isVeryGood`, `rootsTrivialOnClosed_of_isVeryGood`,
  `isLeviIdeal_centraliserIdentityIdeal`, `mem_leviNormaliser_centraliserIdentityIdeal_of_mem_normaliser`,
  `centraliser_isLevi_and_normaliser_le_of_isVeryGood`): for a root datum, `Ω/X` is finite of order
  dividing the Cartan determinant (`RootDatumFundamentalGroup`); if `p` is very good for a connected
  reductive group `G` then `p ∤ |Ω'/X(T')|` for a maximal torus `T'` of `[G,G]`. If `E ≤ T(k)` and the
  roots trivial on `E` satisfy `Φ_E = Φ ∩ ℚΦ_E`, then `C_G(E)°` is a Levi subgroup `C_G(λ)`. For `p`
  very good and `E ≤ T(k)` a finite `p`-subgroup, `C_G(E)` is a Levi subgroup containing `T`, it is
  proper iff `E` is non-central, and `N_G(E) ≤ N_G(C_G(E))`.
- **Centres of Levi subgroups** (`subgroupCentre_killSubgroup_eq_torusKernel`, `torusKernelEquivHom`,
  `natCard_centrePTorsion_eq_pow_finrank`, `eq_of_centrePTorsion_le_subgroupCentre`,
  `centraliser_centrePTorsion_eq_killSubgroup_of_isVeryGood`): for a Levi subgroup `L ⊇ T` of a connected
  reductive group `G`, `Z(L) = ⋂_{α∈Φ_L} ker α ≤ T`, whose group of points is `Hom(X/ℤΦ_L, kˣ)`; for a prime
  `p ≠ char k`, `Z(L)_p` has `|Hom(X/ℤΦ_L, ℤ/p)|` elements, i.e. `p^r` with `r` the rank of `X/ℤΦ_L` when
  `X/ℤΦ_L` has no `p`-torsion. If `p` is very good and `L ≠ G`, then `Z(L)_p ≠ 1` and `C_G(Z(L)_p) = L`.
- **The quotient by the centre** (`exists_isCentreQuotient`, `IsCentreQuotient.isReductive`,
  `IsCentreQuotient.isMaxTorusIdeal_pushIdeal`, `IsCentreQuotient.leviIdealEquiv`,
  `IsCentreQuotient.map_leviNormaliser_pushIdeal`, `IsCentreQuotient.weylEquiv`,
  `IsCentreQuotient.isVeryGoodCharGroup`): there is a surjective homomorphism `π : G → G'` with kernel `Z(G)`
  on `k`-points, and any such `G'` is connected reductive; `π` maps maximal tori to maximal tori, gives a
  bijection between Levi subgroups with `π⁻¹(π(L)) = L` and `π(N_G(L)) = N_{G'}(π(L))`, and an isomorphism of
  Weyl groups. Roots of `G'` pull back to positive multiples of roots of `G` (only point-level data is used,
  so `B_n` and `C_n` may be exchanged in characteristic 2), and a prime very good for `G` is very good for `G'`.
- **Borel subgroups** (`malleTestermanBorelCover`, `exists_bruhat`): `G` is the union of the conjugates of a Borel subgroup, and
  `G(k) = B N_G(T) B` for `G` reductive and `B = P_λ`, `λ` a regular cocharacter of `T`.
- **Kempf's optimality theorem** (`kempfOptimal_of_form`, `kempfOptimal_weylLength`), for `G` connected reductive acting on `Lie G` and the length
  given by an invariant form.
- **The isomorphism theorem** (`isomorphismTheoremSC`): two simply connected groups of the same Dynkin type are isomorphic, by an isomorphism which
  matches given maximal tori. The proof follows Steinberg (J. Algebra 216 (1999)).
- **Simply connected covers** (`centralIsogenyFromSimplyConnected`, `simplyConnectedCoversOfLeviComponents`): every semisimple group is the image of a
  simply connected group under a central isogeny.
- **The existence theorem** for simply connected simple groups (`simplyConnectedGroupExists`), over every algebraically closed field: type `E₈` from its
  Lie algebra (`exists_group_E8`), `E₇` and `E₆` as Levi subgroups, `F₄` and `G₂` by folding (`exists_folding`), the others from the classical groups.
- **The Hilbert–Mumford theorem** (`exists_cochar_of_place`, `exists_cochar_of_algHom`), for `G` connected reductive.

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
  over any commutative base ring (`integral_smooth_scheme`).
- [`exists_bigCellIso`](../AlgGroups/Structure/G2/Integral/BigCellIso.lean) describes the
  principal open where the first two leading principal minors are units. Its coordinates
  are twelve affine and two invertible parameters.
- For a finite local ring with maximal ideal `𝔪` and residue field of order `q`, the
  number of points is `|𝔪|^14 q^6 (q^6 − 1)(q^2 − 1)`
  ([`card_schemePoints`](../AlgGroups/Structure/G2/Integral/Points.lean)).

## Simple modules of reductive groups

Here `G` is connected reductive over an algebraically closed field `k`, `T` is a maximal torus and
`b` is a base of the roots. Modules are finite-dimensional and rational.

- **Classification by highest weights** (`hasSimple_iff_dominant`, `exists_equiv_of_isHighest`): a
  character of `T` is the highest weight of a simple module if and only if it is dominant, and the
  module is then unique up to isomorphism.
- **Curtis's theorem** (`infAlg_eq_top`): for `char k = p`, if `V` is simple with restricted highest
  weight, then the conjugates of the first-order root operators generate the algebra `End V`.
- **Steinberg's tensor product theorem** (`steinberg_tensor_product`, `exists_steinberg`): if
  `char k = p`, `λ₀` is restricted, `λ₁` is dominant and `r ≥ 1`, then
  `L(λ₀ + p^r λ₁) ≅ L(λ₀) ⊗ L(λ₁)^[r]`.
- **Modules of small dimension are semisimple** (`allSS_two_mul`, in `ReductiveReps/SmallModules`): let `G` be a simply connected group of simple type and rank at least two over an
  algebraically closed field of characteristic `p ≠ 2`. Then every rational module of dimension less than `2p` is semisimple.
  - This is weaker than a theorem of McNinch, *Dimensional criteria for semisimplicity of representations* (Proc. London Math. Soc. (3) 76, 1998), Corollary 1.1.1: modules of
    dimension at most `rp` are semisimple, where `r` is the rank. For modules of dimension at most `p`, and all connected reductive groups, see Jantzen, *Low dimensional
    representations of reductive groups are semisimple* (in: Algebraic Groups and Lie Groups, Cambridge University Press, 1997), Proposition 3.2.
  - The proof uses the Casimir operator, linkage for the classical types and `G₂`, and lower bounds for the number of weights of a module.
- **Small modules for `SL₂` with a form** (`SL2Form.isSemisimple_of_form`): a rational `SL₂`-module of dimension less than `2p` with a nondegenerate reflexive invariant form is
  semisimple.

## Complete reducibility and dynamic subgroups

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

### On relative complete reducibility

The [paper index](on-relative-complete-reducibility.md) links the numbered statements
to their Lean proofs, including the closed-orbit, maximal parabolic, flag and
ground-field criteria. Use `import Papers.OnRelativeCompleteReducibility`.

### Relative complete reducibility and normalised subgroups

For H in the normaliser of K°, `NormalisedSubgroups.theorem_1` identifies
relative complete reducibility with complete reducibility in the quotient
by the centraliser of K°. The [paper index](relative-complete-reducibility-and-normalised-subgroups.md)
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

- **Normal subgroups, centralisers, normalisers** of `G`-completely reducible subgroups are `G`-completely reducible, and their identity components are
  reductive (`normalSubgroupGCROfGCR`, `isGCompletelyReducible_centraliser`, `isGCompletelyReducible_normaliser`,
  `identityComponentReductiveOfGCR`).
- **Subgroups in between:** `G`-cr if and only if `N`-cr for subgroups of a normal subgroup `N` (`gcrIffNormalSubgroupCR`), of a subgroup of finite index
  (`gcrIffFiniteIndexSubgroupCR`), and of a Levi subgroup (`leviSubgroupCR`, `G` connected).
- **Linearly reductive groups of automorphisms** (`centraliserLinearlyReductiveCR`, `fixedPointsFiniteOrderCR`), for `G` connected.
- **Isogenies** (`gcrUnderNonDegenerateEpi`, `gcrUnderCentralIsogeny`), for connected groups.
- **Classical groups** (`FormsCR.spGCRIffGLGCR`, `FormsCR.soGCRIffGLGCR`): in characteristic not `2`, completely reducible in `Sp(V)` or `SO(V)` if and only if in `GL(V)`.
- **Closed orbits** (`gcrIffClosedOrbitTuples`): a tuple in `G^n` generates a `G`-completely reducible subgroup if and only if its orbit under
  simultaneous conjugation is closed.
- **Simple factors** (`productCRViaIsogeny`): for `G` connected, a connected subgroup is `G`-completely reducible if and only if its projections to the
  simple factors are.
- **Commuting subgroups of classical groups** (`classicalFactorCommutingGCR`): the product of two commuting connected completely reducible subgroups of a
  simple group of classical type is completely reducible, in good characteristic or if `p > 3`.
- **Characteristic zero** (`serreCharZeroCR`): a connected closed subgroup of a connected reductive `G` is `G`-completely reducible if and only if it is reductive.
- **The Borel–Tits theorem** (`malleTestermanBorelTits`), for `G` connected.
- **Parabolic subgroups over a subfield** come from cocharacters over it (`parabolicOverSubfieldIsDynamic`), for `G` connected.

### Connected reductive subgroups of classical groups

The modules are in `CompleteReducibility/SerreRankBound/Classical`.

- **Characteristic larger than the rank** (`SerreRankBound.isGCompletelyReducible_of_isClassical_of_rank_lt`): let `G` be a connected reductive group of type `A_r`, `B_r`, `C_r` or
  `D_r` over an algebraically closed field of characteristic `p > r`. Then every connected reductive subgroup of `G` is `G`-completely reducible.
  - This is the case of connected subgroups of classical groups in Serre, *Complète réductibilité* (Astérisque 299, 2005), Théorème 4.4. Serre attributes it to Jantzen for type `A`, and to
    McNinch for the types `B`, `C` and `D`, where it is a statement on self-dual modules of dimension less than `2p`.
  - `G` need not be simply connected. `SerreRankBound.reductiveSubgroupsGCR_of_simpleFactorType` is the version for several simple factors.
  - The proof uses that modules of dimension less than `2p` with a nondegenerate symmetric or alternating form are semisimple for connected reductive groups
    (`Comodule.isSemisimpleRepresentation_of_form`), and that the assertion is invariant under isogenies (`ReductiveSubgroupsGCR.of_isogeny`).
- **Modules of dimension at most `p`** of connected reductive groups are semisimple (`Comodule.isSemisimpleRepresentation_of_finrank_le`; Jantzen 1997, Proposition 3.2).

### Images of `SL₂` in exceptional groups

The modules are in `CompleteReducibility/SerreRankBound`.

- **Characteristic larger than the rank** (`SerreRankBound.isGCompletelyReducible_range_of_rank_lt`): let `G` be a simply connected group of type `F₄`, `E₆`, `E₇` or `E₈` over an
  algebraically closed field of characteristic `p`, where `p` is larger than the rank of `G`. Then the image of every homomorphism from `SL₂` to `G` is `G`-completely reducible.
  - This is the case of images of `SL₂` in Serre, *Complète réductibilité* (Astérisque 299, 2005), Théorème 4.4, which for exceptional groups is due to Liebeck and Seitz
    (Mem. Amer. Math. Soc. 580, 1996, Theorem 1).
  - The proof is different and uses no classification of subgroups. Other connected reductive subgroups of exceptional groups, and type `G₂`, are not treated.
- **A bound in terms of heights of roots** (`SerreRankBound.SerreA1.gcr_of_heights`): the criterion which is used for all but finitely many `p`.
- **First cohomology of `SL₂`** in odd characteristic (`SL2Ext.exists_fixed_or_section`): if an extension of the trivial module by `W` does not split, then `W` has a composition factor
  `(L(p - 2) ⊗ L(1)^[1])^[i]`.
- **Complete reducibility from cohomology** (`SerreRankBound.LevelCohomology.gcr_of_levelSplits`): a homomorphism to a minimal parabolic subgroup has completely reducible image if the first
  cohomology of all levels of the unipotent radical vanishes.
