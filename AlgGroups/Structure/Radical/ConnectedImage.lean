import AlgGroups.Structure.Morphisms.ReducedImage
import AlgGroups.Structure.Radical.ImageReductive

/-! # Reduced image of a connected reductive group -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (Bialgebra.Quotient.mkBialgHom (R := k) I)

/-- A morphism from a connected reductive group factors through its
connected reductive image. The projection is surjective on geometric
points and injective on coordinate rings. -/
theorem connected_reductive_projection (hA : IsReductive k (Spec[k] A)) (f : B →ₐc[k] A) :
    let J := vanishingIdeal k B (pull f).range
    IsDomain (B ⧸ J) ∧ IsReductive k (Spec[k] (B ⧸ J)) ∧
    ∃ q : (B ⧸ J) →ₐc[k] A, Function.Injective q ∧ Function.Surjective (pull q) ∧
      (inc J).comp (pull q) = pull f := by
  intro J
  obtain ⟨q,hs,hq⟩ := image_projection f
  have hi : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    obtain ⟨z,rfl⟩ := hs y
    change z.ofConv (q x) = 0
    rw [hx,map_zero]
  have : IsDomain (B ⧸ J) := Function.Injective.isDomain q.toAlgHom.toRingHom hi
  exact ⟨this,isReductive_of_surjective_kPointsPullHom hA q hs,q,hi,hs,hq⟩

/-- A subgroup given as such an image is closed, connected and reductive. -/
theorem connected_reductive_image (hA : IsReductive k (Spec[k] A)) (f : B →ₐc[k] A)
    {H : Subgroup (Pt B)} (hf : H = (pull f).range) :
    IsDomain (B ⧸ vanishingIdeal k B H) ∧ IsReductive k (Spec[k] (B ⧸ vanishingIdeal k B H)) ∧
      V (vanishingIdeal k B H) = H := by
  subst H
  obtain ⟨hd,hr,q,_,hs,hq⟩ := connected_reductive_projection hA f
  refine ⟨hd,hr,le_antisymm ?_ (le_killSubgroup_vanishingIdeal _)⟩
  intro x hx
  obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq _ ((mem_killSubgroup_iff _ _).mp hx)
  obtain ⟨z,rfl⟩ := hs y
  exact ⟨z,by rw [← MonoidHom.comp_apply,hq]⟩

end AlgebraicGeometry.GroupScheme
