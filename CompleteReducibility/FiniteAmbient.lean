import AlgGroups.Structure.Dynamic.FiniteImage
import CompleteReducibility.GCR

/-! # Irreducibility in a finite ambient group -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
variable [Finite (WithConv (A →ₐ[k] k))]

theorem irreducible_of_finite_ambient (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    IsGIrreducible k A H := by
  intro c _
  apply top_unique
  intro y _
  obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective y
  exact (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mpr ((par_top_of_finite c).ge (mem_top _))

end AlgebraicGeometry.GroupScheme
