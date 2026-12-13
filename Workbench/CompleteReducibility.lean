import Workbench.CompleteReducibility.Basic
import Workbench.CompleteReducibility.BaseChange
import Workbench.CompleteReducibility.Subgroup
import Workbench.CompleteReducibility.Action
import Workbench.CompleteReducibility.Linear
import Workbench.CompleteReducibility.Diagonalizable
import Workbench.CompleteReducibility.Representations
import Workbench.CompleteReducibility.LieAlgebra
import Workbench.CompleteReducibility.Dynamic
import Workbench.CompleteReducibility.Reductive
import Workbench.CompleteReducibility.GCR
import Workbench.CompleteReducibility.Frobenius
import Workbench.CompleteReducibility.ReductiveGroup
import Workbench.CompleteReducibility.RelativeCR
import Workbench.CompleteReducibility.MathlibBridge
import Workbench.CompleteReducibility.GLReductive.Main
import Workbench.CompleteReducibility.DynamicScheme
import Workbench.CompleteReducibility.SubgroupOrder
import Workbench.CompleteReducibility.SchemeCR

/-!
# Group schemes and `G`-complete reducibility (`Workbench.CompleteReducibility`)

Barrel import for the library. It develops group schemes over arbitrary base schemes and
commutative rings, the standard linear groups with their functors of points, characters and
cocharacters, a functor-of-points tangent group, the dynamic subgroups `P_G(c)`, `L_G(c)`, `U_G(c)`,
and definitions of `G`-complete reducibility, with a proof that for `GL_n` over a field it agrees with
linear complete reducibility. Several files contain definitions or abstract-group-theory lemmas that
are only loosely related to their names or to the theorems they are modelled on; the descriptions
below say what each file actually contains.

## Module Overview
* `Workbench.CompleteReducibility.Basic`: group schemes over a base `S`, the group of `T`-points,
  `IsLinearAlgebraicGroup` and `IsAlgebraicGroup`, separatedness of group schemes over a field,
  smoothness of geometrically reduced group schemes over a field (from Mathlib), and the group
  structure on closed points over an algebraically closed field.
* `Workbench.CompleteReducibility.BaseChange`: base change of group schemes and of their points,
  stability of some morphism properties under base change, the affine base change isomorphism
  `Spec A ×_R S ≅ Spec (S ⊗[R] A)`, and the definitions of the generic and special fibres over a
  domain or local ring together with the corresponding maps on rational points.
* `Workbench.CompleteReducibility.Subgroup`: closed subgroup schemes, Hopf-ideal quotients, kernels,
  intersections, normality, and scheme-theoretic centralisers of rational points and tuples of
  rational points (with their functor-of-points descriptions).
* `Workbench.CompleteReducibility.Action`: group-scheme actions, conjugation and simultaneous
  conjugation actions, orbit maps, fixed-point and stabiliser subschemes, and the construction
  (as iterated pullbacks) of representation schemes `Hom(Γ, G)` and triangle-group representation
  schemes, shown to be closed subschemes of `G^n` for separated `G`.
* `Workbench.CompleteReducibility.Linear`: Hopf-algebra constructions of `𝔾ₐ`, `𝔾ₘ`, `GL_n`,
  `SL_n`, the diagonal torus, upper triangular Borel subgroup and strictly upper triangular
  unipotent subgroup of `GL_n`, over an arbitrary commutative ring `R`, with functor-of-points
  isomorphisms for `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`.
* `Workbench.CompleteReducibility.Diagonalizable`: characters and cocharacters, `End(𝔾ₘ) ≃+ ℤ`, the
  character–cocharacter pairing, diagonalisable group schemes `D_R(M)` with `X*(D_R(M)) ≃ M` over a
  domain, the definitions of split tori and (over a field) tori, base change of characters and
  cocharacters, and the diagonal cocharacters of `GL_n`.
* `Workbench.CompleteReducibility.Representations`: comodules and subcomodules, the weight-space
  decomposition of comodules for diagonalisable groups, complete reducibility of representations of
  diagonalisable groups over a field (any characteristic), and the multiplicative Jordan–Chevalley
  decomposition of automorphisms of a finite-dimensional vector space over a perfect field.
* `Workbench.CompleteReducibility.LieAlgebra`: dual numbers and the tangent group
  `TangentGroup R G = ker (G(R[ε]) → G(R))` of a group scheme, with the differential of a
  homomorphism, the conjugation action of `G(R)`, the identification with point derivations for affine
  `G`, and the explicit groups for `𝔾ₐ`, `𝔾ₘ`, `GL_n`, `SL_n`. No Lie bracket is defined, so this is
  not shown to be a Lie algebra (the module name is historical).
* `Workbench.CompleteReducibility.Dynamic`: the dynamic definition of `P_G(c)`, `L_G(c)`, `U_G(c)` as
  subgroups of `G(R)` for a cocharacter `c`, the limit retraction `P_G(c) → L_G(c)`, the factorisation
  `P_G(c) = L_G(c) ⋉ U_G(c)` of abstract groups, `P_G(c) ∩ P_G(-c) = L_G(c)`, conjugation
  equivariance, and the explicit description of `P` and `L` in `GL_n` (not `U`).
* `Workbench.CompleteReducibility.Reductive`: tables of bad/good/very good/torsion primes by Dynkin
  type (definitions by cases, with only finite case checks as results), parabolic/Levi/unipotent
  subsets of the roots of a Mathlib `RootDatum` determined by a cocharacter (combinatorial,
  unrelated to group schemes), and the definitions of R-parabolic and R-Levi subgroups of `G(R)`
  (via the dynamic subgroups) with conjugation invariance.
* `Workbench.CompleteReducibility.GCR`: the definition of `G`-complete reducibility (Serre, in the
  R-parabolic formulation of Bate–Martin–Röhrle), `G`-irreducibility, and a variant of the definition
  of relative `G`-complete reducibility (`UnipotentConjCondition`); a rewriting of `L_G(u · c)`-membership
  in terms of the limit map; for `GL_n` over a field, diagonalisability of cocharacters and the
  equivalence of `GL_n`-complete reducibility with complete reducibility of `K^n`.
* `Workbench.CompleteReducibility.ReductiveGroup`: unipotent and (possibly non-connected) reductive
  group schemes over a field, via Mathlib's `Smooth` and `GeometricallyConnected`.
* `Workbench.CompleteReducibility.RelativeCR`: relative complete reducibility with respect to a closed
  subgroup scheme `K` (Definition 2.1 of Attenborough–Bate–Gruchot–Litterick–Röhrle), the case
  `K = G`, their Lemma 2.6(ii) (one direction unconditionally, the other assuming conjugacy of
  R-Levi subgroups), and invariance under conjugation by `K`.
* `Workbench.CompleteReducibility.MathlibBridge`: agreement of library-local notions with Mathlib's
  (`IsSemisimpleRepresentation`, `IsSemisimpleModule`, pointwise conjugation, `eqLocus`), and the
  `GL_n` equivalence restated in Mathlib's vocabulary.
* `Workbench.CompleteReducibility.GLReductive.Main`: `GL_n` is reductive over any field
  (`isReductive_GLScheme`), with supporting files in `Workbench/CompleteReducibility/GLReductive/`.
* `Workbench.CompleteReducibility.DynamicScheme`: `P_G(c)`, `L_G(c)`, `U_G(c)` as closed subgroup
  schemes of `G = Spec A`, cut out by explicit Hopf ideals, with `R`-points equal to the subgroups
  of `Dynamic`.
* `Workbench.CompleteReducibility.SubgroupOrder`: containment of closed subgroup schemes; over an
  algebraically closed field, containment of a reduced subgroup scheme of finite type is detected
  on rational points.
* `Workbench.CompleteReducibility.SchemeCR`: (relative) `G`-complete reducibility and
  `G`-irreducibility for closed subgroup schemes, and comparison with the definitions on points
  over an algebraically closed field.
* `Workbench.CompleteReducibility.Frobenius`: the Frobenius endomorphism `a ↦ a^p` of a Hopf algebra
  (only over a base ring with `r^p = r` for all `r`, e.g. `𝔽_p`), the entrywise Frobenius of
  `GL_n`, `SL_n`; and abstract group-theory lemmas about the fixed subgroup `G^σ`, the Lang map and
  twisted conjugacy classes, in which surjectivity of the Lang map is a hypothesis. The Lang–Steinberg
  theorem itself is not proved.
-/
