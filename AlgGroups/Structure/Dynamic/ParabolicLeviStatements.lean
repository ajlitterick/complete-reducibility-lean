/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.CommutingCocharacters
import AlgGroups.Structure.Tori.MaximalTorus
import AlgGroups.Structure.Dynamic.SchemeContainment

/-!
# Lemma 6.2 of Bate–Martin–Röhrle

M. Bate, B. Martin, G. Röhrle, *A geometric approach to complete reducibility*, Invent. Math. 161
(2005), Lemma 6.2, for a (possibly non-connected) reductive group `G` over an algebraically closed
field `k`:

> (i) Let `λ, μ ∈ Y(G)` such that `λ(k*)` and `μ(k*)` commute. Then for all sufficiently large
> `m ∈ ℕ`, we have `P_{mλ+μ} = P_μ(L_λ) ⋉ R_u(P_λ)` and `L_{mλ+μ} = L_μ(L_λ)`. In particular,
> `P_{mλ+μ} ⊆ P_λ`.
>
> (ii) If `P` is an R-parabolic subgroup of `G` and `L` is an R-Levi subgroup of `P`, then the
> R-parabolic subgroups of `G` contained in `P` are precisely the subgroups of the form
> `P' ⋉ R_u(P)` with `P'` an R-parabolic subgroup of `L`.
>
> (iii) If `P` and `Q` are R-parabolic subgroups of `G` with R-Levi subgroups `L` and `M`
> respectively, such that `L ∩ M` contains a maximal torus `T` of `G`, then
> `P ∩ Q = (L ∩ M)(L ∩ R_u(Q))(R_u(P) ∩ M)(R_u(P) ∩ R_u(Q))`,
> and `R_u(P ∩ Q)` is the product of the last three factors.

## What is proved

**Part (i) is proved**, in `AlgGroups.Structure.Dynamic.CommutingCocharacters`, for any affine
group scheme of finite type over any commutative ring (no reductivity, no field). "`λ` and `μ`
commute" is expressed by taking both to be cocharacters of a commutative closed subgroup scheme.
The proof is by weights on the coordinate ring, not by roots.

**Parts (ii) and (iii) are stated here as propositions.** They are proved, over an algebraically
closed field, in later files:

* (ii) for `G` reductive: `BMR.parabolicsInParabolic_description` in `AlgGroups.Structure.Dynamic.ParabolicsInParabolic`;
* (iii), equation (6.3), for `G` of finite type: `BMR.parabolicIntersection_decomposition` in `AlgGroups.Structure.Dynamic.ParabolicIntersection`;
* (iii) with its last clause, about `R_u(P ∩ Q)`, for `G` reductive: `unipotentRadical_parabolicIntersection_decomposition` in
  `AlgGroups.Structure.Radical.UnipotentRadicalRelative`;
* conjugacy of maximal tori in `P_λ`: `BMR.maximalToriConjugateInParabolics` in
  `AlgGroups.Structure.Dynamic.ParabolicIntersection`, which also has (i) under the hypothesis that `λ(k*)` and `μ(k*)`
  commute (`BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute`).

The subgroup `R_u(P_λ)` is written as the dynamic subgroup `U_λ`; for `G` reductive they are equal
(`unipotentRadicalOfPoints_dynamicParabolic` in `AlgGroups.Structure.Radical.UnipotentRadicalParabolic`).
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace BMR

variable (k : Type u) [Field k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- **Conjugacy of maximal tori in R-parabolic subgroups** (see `maximalToriConjugateInParabolics`): any two
maximal split tori of `G` contained in `P_λ` are conjugate by an element of `P_λ(k)`.

For connected `P_λ` over an algebraically closed field this is Borel, *Linear algebraic groups*,
Corollary 11.3; Bate–Martin–Röhrle use it for R-parabolic subgroups of non-connected reductive
groups ("maximal tori of `P` are `P`-conjugate"). Conjugacy is expressed on `k`-points, which
determine a split torus over an algebraically closed field. -/
def MaximalToriConjugateInParabolics : Prop :=
  ∀ (c : Cocharacter k (Spec[k] A))
    (T T' : ClosedSubgroupScheme (Spec[k] A)),
    T.IsMaximalSplitTorus k → T'.IsMaximalSplitTorus k →
    T ≤ dynamicParabolicScheme k A c → T' ≤ dynamicParabolicScheme k A c →
    ∃ p ∈ dynamicParabolic k A c,
      conjSubgroup p (T.pointsSubgroup (baseSpec k)) = T'.pointsSubgroup (baseSpec k)

/-- **Lemma 6.2(ii)** of Bate–Martin–Röhrle, as a proposition (proved as `parabolicsInParabolic_description`): for
`λ ∈ Y(G)`, a subgroup `Q ≤ G(k)` is an R-parabolic subgroup contained in `P_λ` if and only if
`Q = P_μ(L_λ) ⋉ R_u(P_λ)` for some cocharacter `μ` of `L_λ`.

Here `μ` ranges over the cocharacters of the subgroup scheme `L_λ`, the group `P_μ(L_λ)` is
`P_μ ∩ L_λ`, and `R_u(P_λ)` is the dynamic subgroup `U_λ`. -/
def ParabolicsInParabolicDescription : Prop :=
  ∀ (c : Cocharacter k (Spec[k] A))
    (Q : Subgroup (Points (Spec[k] A) (baseSpec k))),
    (IsRParabolic k A Q ∧ Q ≤ dynamicParabolic k A c) ↔
      ∃ d : Cocharacter k (dynamicLeviScheme k A c).carrier,
        Q = (dynamicParabolic k A ((dynamicLeviScheme k A c).cocharacter k d) ⊓
              dynamicLevi k A c) ⊔ dynamicUnipotent k A c

/-- **Lemma 6.2(iii)** of Bate–Martin–Röhrle, equation (6.3), as a proposition (proved as
`parabolicIntersection_decomposition`): if the R-Levi subgroups `L_λ` and `L_μ` both contain a maximal torus `T` of `G`,
then every element of `P_λ ∩ P_μ` is a product of elements of
`L_λ ∩ L_μ`, `L_λ ∩ R_u(P_μ)`, `R_u(P_λ) ∩ L_μ` and `R_u(P_λ) ∩ R_u(P_μ)`, in that order.
(The reverse inclusion is clear.) -/
def ParabolicIntersectionDecomposition : Prop :=
  ∀ (c d : Cocharacter k (Spec[k] A))
    (T : ClosedSubgroupScheme (Spec[k] A)),
    T.IsMaximalSplitTorus k → T ≤ dynamicLeviScheme k A c → T ≤ dynamicLeviScheme k A d →
    ∀ g ∈ dynamicParabolic k A c ⊓ dynamicParabolic k A d,
      ∃ l ∈ dynamicLevi k A c ⊓ dynamicLevi k A d,
      ∃ a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d,
      ∃ b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d,
      ∃ v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d,
        g = l * a * b * v

variable {k A}

/-- The inclusion in equation (6.3) that needs no hypotheses: products of elements of the four
subgroups lie in `P_λ ∩ P_μ`. -/
theorem mul_mem_parabolic_inf_parabolic
    {c d : Cocharacter k (Spec[k] A)}
    {l a b v : Points (Spec[k] A) (baseSpec k)}
    (hl : l ∈ dynamicLevi k A c ⊓ dynamicLevi k A d)
    (ha : a ∈ dynamicLevi k A c ⊓ dynamicUnipotent k A d)
    (hb : b ∈ dynamicUnipotent k A c ⊓ dynamicLevi k A d)
    (hv : v ∈ dynamicUnipotent k A c ⊓ dynamicUnipotent k A d) :
    l * a * b * v ∈ dynamicParabolic k A c ⊓ dynamicParabolic k A d := by
  have hLP := dynamicLevi_le_dynamicParabolic k A
  have hUP := dynamicUnipotent_le_dynamicParabolic k A
  refine ⟨?_, ?_⟩
  · exact mul_mem (mul_mem (mul_mem (hLP c hl.1) (hLP c ha.1)) (hUP c hb.1)) (hUP c hv.1)
  · exact mul_mem (mul_mem (mul_mem (hLP d hl.2) (hUP d ha.2)) (hLP d hb.2)) (hUP d hv.2)

end BMR

end GroupScheme

end AlgebraicGeometry
