import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImage
import AlgGroups.Structure.Isogeny.Cocharacters
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # Restricting the limit map to H and its kernel -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Ring

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- The retraction restricted to a subgroup of its domain. -/
noncomputable def limitOn (c : Cocharacter R (Spec[R] A)) (hh : H ≤ dynamicParabolic R A c) :
    H →* Points (Spec[R] A) (baseSpec R) :=
  (limitMap R A c).comp (Subgroup.inclusion hh)

theorem limitOn_range (hh : H ≤ dynamicParabolic R A c) :
    (limitOn c hh).range = leviImage c H := by
  rw [limitOn, MonoidHom.range_comp, Subgroup.inclusion_range]
  rfl

theorem limitOn_ker (hh : H ≤ dynamicParabolic R A c) :
    (limitOn c hh).ker = (H ⊓ dynamicUnipotent R A c).subgroupOf H := by
  ext x
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subgroup.mem_inf, mem_dynamicUnipotent_iff]
  exact ⟨fun h => ⟨x.property, hh x.property, h⟩, fun h => h.2.choose_spec⟩

theorem limitOn_ker_normal (hh : H ≤ dynamicParabolic R A c) :
    ((H ⊓ dynamicUnipotent R A c).subgroupOf H).Normal := by
  rw [← limitOn_ker hh]
  infer_instance

noncomputable def limitOn_quotient (hh : H ≤ dynamicParabolic R A c)
    (he : Q = H ⊓ dynamicUnipotent R A c) [(Q.subgroupOf H).Normal] :
    H ⧸ Q.subgroupOf H ≃* leviImage c H :=
  let h : Q.subgroupOf H = (limitOn c hh).ker := by rw [he, limitOn_ker]
  (QuotientGroup.quotientMulEquivOfEq h).trans
    ((QuotientGroup.quotientKerEquivRange (limitOn c hh)).trans
      (MulEquiv.subgroupCongr (limitOn_range hh)))

end Ring

section Field

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

theorem conjSubgroup_dynamicUnipotent (g : Points (Spec[k] A) (baseSpec k))
    (c : Cocharacter k (Spec[k] A)) :
    conjSubgroup g (dynamicUnipotent k A c) =
      dynamicUnipotent k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  ext x
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  obtain ⟨v, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [mem_conjSubgroup_iff, ← map_inv, ← map_mul, ← map_mul,
    mem_dynamicUnipotent_mapMulEquiv_iff, mem_dynamicUnipotent_mapMulEquiv_iff]
  exact (mem_uniSubgroup_conj_iff u v c).symm

end Field

end AlgebraicGeometry.GroupScheme
