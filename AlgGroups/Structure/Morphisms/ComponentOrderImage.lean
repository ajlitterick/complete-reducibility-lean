import AlgGroups.Structure.Disconnected.ComponentOrder
import AlgGroups.Structure.Morphisms.NormaliserPoints
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import AlgGroups.Structure.SimpleFactors.ProjectionReductive

/-! # Divisibility of component orders under homomorphisms -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

/-- A component order invertible in the field also gives an invertible
index for the intersection with the ambient identity component. -/
theorem image_index_ne_zero {Y : Subgroup (Pt B)} (hi : (componentOrder Y : k) ≠ 0) :
    ((V (identityComponentIdeal k B) ⊓ Y : Subgroup (Pt B)).relIndex Y : k) ≠ 0 := by
  rw [inf_relIndex_right]
  have hle : V (closureIdentityIdeal Y) ≤ V (identityComponentIdeal k B) :=
    fun _ hx => (mem_killSubgroup_iff _ _).mpr fun a ha =>
      (mem_killSubgroup_iff _ _).mp hx a (identityComponentIdeal_le_of_isPrime _ ha)
  obtain ⟨n,hn⟩ := relIndex_dvd_of_le_left Y hle
  intro h
  apply hi
  rw [componentOrder,hn,Nat.cast_mul,h,zero_mul]

/-- In characteristic zero every closed subgroup has invertible component order. -/
theorem componentOrder_charZero [CharZero k] {Y : Subgroup (Pt B)}
    (hY : IsZariskiClosedPoints Y) : (componentOrder Y : k) ≠ 0 := by
  have hy : V (vanishingIdeal k B Y) = Y :=
    le_antisymm (fun x hx => hY x ((mem_killSubgroup_iff _ x).1 hx))
      (le_killSubgroup_vanishingIdeal Y)
  have hi := relIndex_closureIdentity_ne_zero Y
  rw [hy] at hi
  exact Nat.cast_ne_zero.2 hi

set_option maxHeartbeats 500000 in
/-- The order of the component group cannot increase under a morphism. -/
theorem componentOrder_map_dvd (f : B →ₐc[k] A) (H : Subgroup (Pt A)) :
    componentOrder (H.map (pull f)) ∣ componentOrder H := by
  let J := closureIdentityIdeal H
  have hl : closureIdentityIdeal (H.map (pull f)) ≤ Ideal.comap f.toAlgHom.toRingHom J := by
    apply closureIdentityIdeal_le
    · intro b hb
      change f b ∈ closureIdentityIdeal H
      exact vanishingIdeal_le_closureIdentityIdeal H (fun x hx => hb (pull f x) ⟨x,hx,rfl⟩)
    · intro b hb
      have h : (pull f 1).ofConv b = 0 := killsIdeal_one (k := k) J (f b) hb
      rwa [map_one] at h
  unfold componentOrder
  rw [← relIndex_comap]
  apply relIndex_dvd_of_le_left
  intro x hx
  rw [mem_comap,mem_killSubgroup_iff]
  exact fun b hb => (mem_killSubgroup_iff _ _).mp hx (f b) (hl hb)

local notation:max "ιₛ" I:max => affinePoints (k := k) (A := A) (D := A ⧸ I) (mkH I)
local notation:max "πₛ" I:max π:max => affinePoints (k := k) (A := B) (D := A ⧸ I) π

set_option maxHeartbeats 500000 in
/-- The component group of an image has order dividing that of the source.
Here the source subgroup is specified inside G using a closed embedding
of the domain of the morphism. -/
theorem image_componentOrder_dvd
    (I : Ideal A) [I.IsHopfIdeal k] (π : B →ₐc[k] (A ⧸ I))
    (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hn : H ≤ (ιₛ I).range) :
    componentOrder (((H.comap (ιₛ I)).map (πₛ I π)).comap (ev B).toMonoidHom) ∣
      componentOrder (H.comap (ev A).toMonoidHom) := by
  let X := (H.comap (ιₛ I)).comap (ev (A ⧸ I)).toMonoidHom
  have he : X.map (inc I) = H.comap (ev A).toMonoidHom := by
    have h := transport_image (mkH I) (H.comap (ιₛ I))
    rw [Subgroup.map_comap_eq_self hn] at h
    rw [← h,Subgroup.comap_map_eq_self_of_injective
      (show Function.Injective (ev A).toMonoidHom from Spec.mapMulEquiv.injective)]
  rw [← transport_image,Subgroup.comap_map_eq_self_of_injective
    (show Function.Injective (ev B).toMonoidHom from Spec.mapMulEquiv.injective),← he]
  refine (componentOrder_map_dvd π X).trans ?_
  rw [componentOrder,componentOrder,← relIndex_map_map_of_injective _ _
    (kPointsPullHom_mk_injective (k := k) I)]
  exact relIndex_dvd_of_le_left _ (fun _ hx =>
    exists_mem_killSubgroup_closureIdentityIdeal_map (mkH I) X hx)

end AlgebraicGeometry.GroupScheme
