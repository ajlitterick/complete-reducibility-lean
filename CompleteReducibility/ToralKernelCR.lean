import AlgGroups.Structure.Subgroups.ToralKernel
import CompleteReducibility.SurjectiveCR

/-! # Reflection of complete reducibility through a nondegenerate representation -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "pts" D:max => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := D) (T := k))

/-- Pull complete reducibility back along an epimorphism whose kernel
has toral identity component. -/
theorem cr_reflect_torus_kernel [IsDomain A] [IsDomain B]
    (q : B →ₐc[k] A) (hi : Function.Injective q)
    (hB : IsReductive k (Spec[k] B))
    (hT : IsTorusIdeal k A (closureIdentityIdeal (pull q).ker))
    (H : Subgroup (Pt A))
    (hcr : IsGCompletelyReducible k B ((H.map (pull q)).map (pts B))) :
    IsGCompletelyReducible k A (H.map (pts A)) :=
  isGCompletelyReducible_of_forall_conj fun c hc =>
    exists_conj_le_leviSubgroup_of_map hB q hi c
      (fun _ hu hk => uni_kernel hT c hu (MonoidHom.mem_ker.mpr hk)) hc hcr

end AlgebraicGeometry.GroupScheme
