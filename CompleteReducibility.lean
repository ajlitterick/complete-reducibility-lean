import CompleteReducibility.Basic
import CompleteReducibility.BaseChange
import CompleteReducibility.Subgroup
import CompleteReducibility.Action
import CompleteReducibility.Linear
import CompleteReducibility.Diagonalizable
import CompleteReducibility.Representations
import CompleteReducibility.LieAlgebra
import CompleteReducibility.Dynamic
import CompleteReducibility.Reductive
import CompleteReducibility.GCR
import CompleteReducibility.Frobenius
import CompleteReducibility.ReductiveGroup
import CompleteReducibility.RelativeCR
import CompleteReducibility.MathlibBridge
import CompleteReducibility.GLReductive.Main
import CompleteReducibility.DynamicScheme
import CompleteReducibility.SubgroupOrder
import CompleteReducibility.SchemeCR
import CompleteReducibility.CommutingCocharacters
import CompleteReducibility.MaximalTorus
import CompleteReducibility.BMRLemma62
import CompleteReducibility.IdentityComponent
import CompleteReducibility.Dimension
import CompleteReducibility.JordanKolchin
import CompleteReducibility.ToriRigidity
import CompleteReducibility.DynamicSmooth
import CompleteReducibility.DynamicCell
import CompleteReducibility.ChevalleyQuotient
import CompleteReducibility.BorelFixedPoint
import CompleteReducibility.SolvableTori
import CompleteReducibility.BorelConjugacy
import CompleteReducibility.Structure.Luna
import CompleteReducibility.Structure.Radical
import CompleteReducibility.Structure.LeviTorus
import CompleteReducibility.Structure.Roots
import CompleteReducibility.Structure.TorusCent
import CompleteReducibility.Structure.Regular
import CompleteReducibility.Structure.RankOne
import CompleteReducibility.Structure.ReflectionParabolic
import CompleteReducibility.Structure.LeviWeyl
import CompleteReducibility.Structure.Reflections
import CompleteReducibility.Structure.LeviParabolic
import CompleteReducibility.Structure.NilpotentH1
import CompleteReducibility.Structure.TwistedCover
import CompleteReducibility.Structure.SemisimpleAut
import CompleteReducibility.Structure.FixedRadical
import CompleteReducibility.Structure.InvariantEigenReps
import CompleteReducibility.Structure.CentralizerE
import CompleteReducibility.Structure.ParabolicsReduced
import CompleteReducibility.Structure.LeviConjugacy
import CompleteReducibility.Structure.Lemma62
import CompleteReducibility.Structure.Lemma62ii
import CompleteReducibility.Structure.UnipotentRadicalParabolic
import CompleteReducibility.Structure.UnipotentRadicalRelative
import CompleteReducibility.Structure.DynkinClassification
import CompleteReducibility.Structure.RootDatumBridge
import CompleteReducibility.Structure.Herpel
import CompleteReducibility.Structure.CenterDerived
import CompleteReducibility.Structure.AffineWeyl
import CompleteReducibility.Structure.SteinbergTorsion
import CompleteReducibility.Structure.LeviNormalizer
import CompleteReducibility.Structure.VeryGoodCentralizers
import CompleteReducibility.Structure.LeviCentre
import CompleteReducibility.Structure.CentreQuotient
import CompleteReducibility.Structure.CentreQuotientWeyl

/-!
# Group schemes and `G`-complete reducibility (`CompleteReducibility`)

Barrel import for the library. It develops group schemes over arbitrary base schemes and
commutative rings, the standard linear groups with their functors of points, characters and
cocharacters, a functor-of-points tangent group, the dynamic subgroups `P_G(c)`, `L_G(c)`, `U_G(c)`,
and definitions of `G`-complete reducibility, with a proof that for `GL_n` over a field it agrees with
linear complete reducibility. Several files contain definitions or abstract-group-theory lemmas that
are only loosely related to their names or to the theorems they are modelled on; the descriptions
below say what each file actually contains.

## Module Overview
* `CompleteReducibility.Basic`: group schemes over a base `S`, the group of `T`-points,
  `IsLinearAlgebraicGroup` and `IsAlgebraicGroup`, separatedness of group schemes over a field,
  smoothness of geometrically reduced group schemes over a field (from Mathlib), and the group
  structure on closed points over an algebraically closed field.
* `CompleteReducibility.BaseChange`: base change of group schemes and of their points,
  stability of some morphism properties under base change, the affine base change isomorphism
  `Spec A ×_R S ≅ Spec (S ⊗[R] A)`, and the definitions of the generic and special fibres over a
  domain or local ring together with the corresponding maps on rational points.
* `CompleteReducibility.Subgroup`: closed subgroup schemes, Hopf-ideal quotients, kernels,
  intersections, normality, and scheme-theoretic centralisers of rational points and tuples of
  rational points (with their functor-of-points descriptions).
* `CompleteReducibility.Action`: group-scheme actions, conjugation and simultaneous
  conjugation actions, orbit maps, fixed-point and stabiliser subschemes, and the construction
  (as iterated pullbacks) of representation schemes `Hom(Γ, G)` and triangle-group representation
  schemes, shown to be closed subschemes of `G^n` for separated `G`.
* `CompleteReducibility.Linear`: Hopf-algebra constructions of `𝔾ₐ`, `𝔾ₘ`, `GL_n`,
  `SL_n`, the diagonal torus, upper triangular Borel subgroup and strictly upper triangular
  unipotent subgroup of `GL_n`, over an arbitrary commutative ring `R`, with functor-of-points
  isomorphisms for `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`.
* `CompleteReducibility.Diagonalizable`: characters and cocharacters, `End(𝔾ₘ) ≃+ ℤ`, the
  character–cocharacter pairing, diagonalisable group schemes `D_R(M)` with `X*(D_R(M)) ≃ M` over a
  domain, the definitions of split tori and (over a field) tori, base change of characters and
  cocharacters, and the diagonal cocharacters of `GL_n`.
* `CompleteReducibility.Representations`: comodules and subcomodules, the weight-space
  decomposition of comodules for diagonalisable groups, complete reducibility of representations of
  diagonalisable groups over a field (any characteristic), and the multiplicative Jordan–Chevalley
  decomposition of automorphisms of a finite-dimensional vector space over a perfect field.
* `CompleteReducibility.LieAlgebra`: dual numbers and the tangent group
  `TangentGroup R G = ker (G(R[ε]) → G(R))` of a group scheme, with the differential of a
  homomorphism, the conjugation action of `G(R)`, the identification with point derivations for affine
  `G`, and the explicit groups for `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`. No Lie bracket is defined, so this is
  not shown to be a Lie algebra (the module name is historical).
* `CompleteReducibility.Dynamic`: the dynamic definition of `P_G(c)`, `L_G(c)`, `U_G(c)` as
  subgroups of `G(R)` for a cocharacter `c`, the limit retraction `P_G(c) → L_G(c)`, the factorisation
  `P_G(c) = L_G(c) ⋉ U_G(c)` of abstract groups, `P_G(c) ∩ P_G(-c) = L_G(c)`, conjugation
  equivariance, and the explicit description of `P` and `L` in `GL_n` (not `U`).
* `CompleteReducibility.Reductive`: tables of bad/good/very good/torsion primes by Dynkin
  type (definitions by cases, with only finite case checks as results), parabolic/Levi/unipotent
  subsets of the roots of a Mathlib `RootDatum` determined by a cocharacter (combinatorial,
  unrelated to group schemes), and the definitions of R-parabolic and R-Levi subgroups of `G(R)`
  (via the dynamic subgroups) with conjugation invariance.
* `CompleteReducibility.GCR`: the definition of `G`-complete reducibility (Serre, in the
  R-parabolic formulation of Bate–Martin–Röhrle), `G`-irreducibility, and a variant of the definition
  of relative `G`-complete reducibility (`UnipotentConjCondition`); a rewriting of `L_G(u · c)`-membership
  in terms of the limit map; for `GL_n` over a field, diagonalisability of cocharacters and the
  equivalence of `GL_n`-complete reducibility with complete reducibility of `K^n`.
* `CompleteReducibility.ReductiveGroup`: unipotent and (possibly non-connected) reductive
  group schemes over a field, via Mathlib's `Smooth` and `GeometricallyConnected`.
* `CompleteReducibility.RelativeCR`: relative complete reducibility with respect to a closed
  subgroup scheme `K` (Definition 2.1 of Attenborough–Bate–Gruchot–Litterick–Röhrle), the case
  `K = G`, their Lemma 2.6(ii) (one direction unconditionally, the other assuming conjugacy of
  R-Levi subgroups), and invariance under conjugation by `K`.
* `CompleteReducibility.MathlibBridge`: agreement of library-local notions with Mathlib's
  (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation, `eqLocus`), and the
  `GL_n` equivalence restated in Mathlib's vocabulary.
* `CompleteReducibility.GLReductive.Main`: `GL_n` is reductive over any field
  (`isReductive_GLScheme`), with supporting files in `CompleteReducibility/GLReductive/`.
* `CompleteReducibility.DynamicScheme`: `P_G(c)`, `L_G(c)`, `U_G(c)` as closed subgroup
  schemes of `G = Spec A`, cut out by explicit Hopf ideals, with `R`-points equal to the subgroups
  of `Dynamic`.
* `CompleteReducibility.SubgroupOrder`: containment of closed subgroup schemes; over an
  algebraically closed field, containment of a reduced subgroup scheme of finite type is detected
  on rational points.
* `CompleteReducibility.SchemeCR`: (relative) `G`-complete reducibility and
  `G`-irreducibility for closed subgroup schemes, and comparison with the definitions on points
  over an algebraically closed field.
* `CompleteReducibility.CommutingCocharacters`: Lemma 6.2(i) of Bate–Martin–Röhrle for
  two cocharacters of a commutative closed subgroup scheme: for large `m`,
  `P_{mλ+μ} = P_μ(L_λ) ⋉ U_λ` and `L_{mλ+μ} = L_λ ∩ L_μ`.
* `CompleteReducibility.MaximalTorus`: split-torus and maximal-torus subgroup schemes,
  root subgroups and roots with respect to a torus; the diagonal torus of `GL_m` is a maximal
  split torus over an algebraically closed field, with the elementary root subgroups.
* `CompleteReducibility.BMRLemma62`: statements of Lemma 6.2(ii), (iii) of
  Bate–Martin–Röhrle and of conjugacy of maximal tori, as propositions (proved in
  `CompleteReducibility.Structure.Lemma62` and `CompleteReducibility.Structure.Lemma62ii`).
* `CompleteReducibility.Frobenius`: the Frobenius endomorphism `a ↦ a^p` of a Hopf algebra
  (only over a base ring with `r^p = r` for all `r`, e.g. `𝔽_p`), the entrywise Frobenius of
  `GL_n`, `SL_n`; and abstract group-theory lemmas about the fixed subgroup `G^σ`, the Lang map and
  twisted conjugacy classes, in which surjectivity of the Lang map is a hypothesis. The Lang–Steinberg
  theorem itself is not proved.
* `CompleteReducibility.IdentityComponent`: linearisation, the Nullstellensatz for `k`-points, Zariski closure and the identity
  component, over an algebraically closed field (as are all modules below).
* `CompleteReducibility.Dimension`: dimension, constructibility of images, closed images and fibre dimension.
* `CompleteReducibility.JordanKolchin`: Jordan decomposition in `G(k)`, Kolchin's theorem and the unipotent radical.
* `CompleteReducibility.ToriRigidity`: tori and diagonalisable groups, centralisers, normalisers, the centre, and
  rigidity of tori.
* `CompleteReducibility.DynamicSmooth`: smoothness of reduced groups, of `P_G(c)`, `L_G(c)`, `U_G(c)` and of
  centralisers of diagonalisable subgroups.
* `CompleteReducibility.DynamicCell`: the open cell; connectedness of `P_G(c)`, `L_G(c)`, `U_G(c)` and of
  centralisers of tori.
* `CompleteReducibility.ChevalleyQuotient`: subgroups as line stabilisers, affine quotients by normal subgroups.
* `CompleteReducibility.BorelFixedPoint`: the Borel fixed point theorem and the Lie–Kolchin theorem.
* `CompleteReducibility.SolvableTori`: maximal tori of connected solvable groups.
* `CompleteReducibility.BorelConjugacy`: Borel subgroups; conjugacy of Borel subgroups and of maximal tori; every
  semisimple element lies in a maximal torus.
* `CompleteReducibility.Structure.Luna`: for `G` connected reductive, `C_G(T) = T` and `Z(G) ⊆ T`; a point in every maximal
  torus of a connected group is central.
* `CompleteReducibility.Structure.Radical`: the radical; for `G` reductive it is the identity component of the centre, a torus.
* `CompleteReducibility.Structure.LeviTorus`: maximal tori of Levi subgroups, the Weyl group, `X(T)` and `Y(T)`.
* `CompleteReducibility.Structure.Roots`: weights of a torus on the Lie algebra; the roots.
* `CompleteReducibility.Structure.TorusCent`: centralisers of tori and Levi subgroups are connected reductive.
* `CompleteReducibility.Structure.Regular`: the Borel subgroups containing `T` are the `P_G(c)` for regular `c`.
* `CompleteReducibility.Structure.RankOne`: root spaces are one-dimensional.
* `CompleteReducibility.Structure.ReflectionParabolic`: parabolic subgroups of a reflection group acting on a lattice.
* `CompleteReducibility.Structure.LeviWeyl`: Levi subgroups and Weyl groups, given the reflection formula.
* `CompleteReducibility.Structure.Reflections`: the reflection formula for every root.
* `CompleteReducibility.Structure.LeviParabolic`: the order isomorphism from Levi subgroups containing `T` to parabolic
  subgroups of the Weyl group.
* `CompleteReducibility.Structure.NilpotentH1`: vanishing of `H¹` of a cyclic group in a uniquely `n`-divisible nilpotent group.
* `CompleteReducibility.Structure.TwistedCover`: a twisted covering theorem (a case of Steinberg 1968, 7.2).
* `CompleteReducibility.Structure.SemisimpleAut`: stable Borel subgroups and tori for automorphisms of order prime to `char k`.
* `CompleteReducibility.Structure.FixedRadical`: the unipotent radical of `(G^σ)°` and stable Borel subgroups.
* `CompleteReducibility.Structure.InvariantEigenReps`: `(G^σ)°` is reductive.
* `CompleteReducibility.Structure.CentralizerE`: `C_G(E)°` is reductive for `E` finite abelian of order prime to `char k`.
* `CompleteReducibility.Structure.ParabolicsReduced`: the schemes `P_G(c)` are reduced.
* `CompleteReducibility.Structure.LeviConjugacy`: conjugacy of R-Levi subgroups of a reductive group, possibly
  non-connected, and Lemma 2.6(ii) of Attenborough–Bate–Gruchot–Litterick–Röhrle.
* `CompleteReducibility.Structure.Lemma62`, `CompleteReducibility.Structure.Lemma62ii`: Lemma 6.2 of Bate–Martin–Röhrle.
* `CompleteReducibility.Structure.UnipotentRadicalParabolic`: the unipotent radical of a closed subgroup of `G(k)`;
  `R_u(P_G(c)) = U_G(c)` for `G` reductive, possibly non-connected.
* `CompleteReducibility.Structure.UnipotentRadicalRelative`: `R_u(P_c(K)) = U_c ∩ K` for `K` reductive, and the
  unipotent radical of `P ∩ Q` (last clause of Lemma 6.2(iii)).
* `CompleteReducibility.Structure.DynkinClassification`: classification of indecomposable finite
  Cartan matrices into canonical types `A_n, B_n, C_n, D_n, G_2, F_4, E_6, E_7, E_8`, determinants,
  highest root/coroot coefficients, and equivalence with the prime tables in `Reductive`.
* `CompleteReducibility.Structure.RootDatumBridge`: Mathlib `RootDatum` attached to a connected
  reductive group with maximal torus `T`, irreducible component decomposition, and Cartan
  determinant bounds on `X(T)/ℤΦ` and `Y(T)/ℤΦ^∨`.
* `CompleteReducibility.Structure.Herpel`: Borel–de Siebenthal theory for closed subsystems and
  Herpel's lemma (if `p` is very good, `X/ℤΨ` and `Y/ℤΨ^∨` have no `p`-torsion for any closed
  subsystem `Ψ`), plus the torsion-prime characterisation on closed subsystems.
* `CompleteReducibility.Structure.CenterDerived`: the derived subgroup `[H, H]` of a connected
  reductive group is connected semisimple with the same root system, and `|Z([H, H])|` divides
  `|X/ℤΦ|` (and `|det C|`).
* `CompleteReducibility.Structure.AffineWeyl`: the extended affine Weyl group, alcoves, Steinberg's
  stabiliser theorem (`W_f` generated by reflections in `Φ_f`), and torsion-prime witnesses in `Y/ℤΦ^∨`.
* `CompleteReducibility.Structure.SteinbergTorsion`: Steinberg's component-group injection for
  semisimple centralisers and Steinberg's theorem on torsion primes (TFAE for connected reductive
  groups over an algebraically closed field).
-/
