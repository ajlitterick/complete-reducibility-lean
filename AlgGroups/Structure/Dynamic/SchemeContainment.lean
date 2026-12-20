import AlgGroups.Structure.Dynamic.DynamicScheme
import AlgGroups.Foundations.SubgroupOrder
import AlgGroups.Structure.Dynamic.RParabolic

/-!
# Containment of closed subgroup schemes in `P_λ`, `L_λ`, `U_λ`

`L_λ ≤ P_λ` and `U_λ ≤ P_λ` as schemes; over an algebraically closed field, containment of a
reduced subgroup scheme of finite type in `P_λ`, `L_λ`, `U_λ` is detected on rational points;
the class `DynamicParabolicsReduced` and its consequences.

(Split on 2026-12-20 from the former `SchemeCR.lean`; no content changed.)
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry

namespace GroupScheme

namespace ClosedSubgroupScheme

section Definitions

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]

/-- `L_λ ≤ P_λ` as closed subgroup schemes. -/
lemma dynamicLeviScheme_le_dynamicParabolicScheme
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicLeviScheme R A c ≤ dynamicParabolicScheme R A c :=
  (ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr (dynamicParabolicIdeal_le_dynamicLeviIdeal R A c)

/-- `U_λ ≤ P_λ` as closed subgroup schemes. -/
lemma dynamicUnipotentScheme_le_dynamicParabolicScheme
    (c : Cocharacter R ((Spec ↧A).asOver (Spec ↧R))) :
    dynamicUnipotentScheme R A c ≤ dynamicParabolicScheme R A c :=
  (ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr (dynamicParabolicIdeal_le_dynamicUnipotentIdeal R A c)

end Definitions

section AlgClosed

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section Containment

variable (H : ClosedSubgroupScheme ((Spec ↧A).asOver (Spec ↧k)))
  [IsReduced H.carrier.left] [LocallyOfFiniteType H.carrier.hom]
  (c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)))

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ P_λ` as schemes if
and only if `H(k) ≤ P_λ(k)`. -/
theorem le_dynamicParabolicScheme_iff :
    H ≤ dynamicParabolicScheme k A c ↔ H.pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c := by
  rw [← dynamicParabolicScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ L_λ` as schemes if
and only if `H(k) ≤ L_λ(k)`. -/
theorem le_dynamicLeviScheme_iff :
    H ≤ dynamicLeviScheme k A c ↔ H.pointsSubgroup (baseSpec k) ≤ dynamicLevi k A c := by
  rw [← dynamicLeviScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

/-- For reduced `H` of finite type over an algebraically closed field, `H ≤ U_λ` as schemes if
and only if `H(k) ≤ U_λ(k)`. -/
theorem le_dynamicUnipotentScheme_iff :
    H ≤ dynamicUnipotentScheme k A c ↔
      H.pointsSubgroup (baseSpec k) ≤ dynamicUnipotent k A c := by
  rw [← dynamicUnipotentScheme_pointsSubgroup]
  exact le_ofHopfIdeal_iff_pointsSubgroup_le H _

end Containment

variable (k A) in
/-- The hypothesis that every dynamic parabolic subgroup scheme `P_λ` of `G = Spec A` is reduced.
For smooth `G` this holds, since `P_λ` is then smooth (Conrad–Gabber–Prasad, *Pseudo-reductive
groups*, Proposition 2.1.8); over an algebraically closed field this is the instance
`dynamicParabolicsReduced_of_isReduced` of `AlgGroups.Structure.Dynamic.ParabolicsReduced`. -/
class DynamicParabolicsReduced : Prop where
  isReduced : ∀ c : Cocharacter k ((Spec ↧A).asOver (Spec ↧k)),
    IsReduced (dynamicParabolicScheme k A c).carrier.left

attribute [instance] DynamicParabolicsReduced.isReduced

/-- If the schemes `P_λ` are reduced, `P_λ ≤ P_ν` as schemes if and only if `P_λ(k) ≤ P_ν(k)`. -/
theorem dynamicParabolicScheme_le_iff [Algebra.FiniteType k A] [DynamicParabolicsReduced k A]
    (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    dynamicParabolicScheme k A c ≤ dynamicParabolicScheme k A ν ↔
      dynamicParabolic k A c ≤ dynamicParabolic k A ν := by
  rw [le_dynamicParabolicScheme_iff, dynamicParabolicScheme_pointsSubgroup]

/-- If the schemes `P_λ` are reduced, `P_λ = P_ν` as schemes (containment both ways) if and only
if `P_λ(k) = P_ν(k)`. -/
theorem dynamicParabolicScheme_le_and_le_iff [Algebra.FiniteType k A]
    [DynamicParabolicsReduced k A] (c ν : Cocharacter k ((Spec ↧A).asOver (Spec ↧k))) :
    (dynamicParabolicScheme k A c ≤ dynamicParabolicScheme k A ν ∧
      dynamicParabolicScheme k A ν ≤ dynamicParabolicScheme k A c) ↔
      dynamicParabolic k A c = dynamicParabolic k A ν := by
  rw [dynamicParabolicScheme_le_iff, dynamicParabolicScheme_le_iff, le_antisymm_iff]

end AlgClosed

end ClosedSubgroupScheme

end GroupScheme

end AlgebraicGeometry
