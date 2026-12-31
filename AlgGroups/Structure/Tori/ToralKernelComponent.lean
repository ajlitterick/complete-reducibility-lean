import Mathlib.RepresentationTheory.Basic
import AlgGroups.Structure.FixedPoints.CentraliserE
import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Structure.Tori.TorusCent

/-! # Nondegeneracy on the identity component

Nondegeneracy on passing to the identity component.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
local notation "I" => identityComponentIdeal k A

/-- The identity component of the restricted kernel is a subtorus of the
original connected kernel. This uses geometric points throughout. -/
theorem toral_kernel_component {W : Type*} [AddCommGroup W] [Module k W]
    (ρ : Representation k (Pt A) W)
    (ht : IsTorusIdeal k A (closureIdentityIdeal ρ.ker)) :
    IsTorusIdeal k (A ⧸ I) (closureIdentityIdeal (ρ.comp (inc I)).ker) := by
  let H := (ρ.comp (inc I)).ker
  let J := closureIdentityIdeal H
  let L := Ideal.comap (Ideal.Quotient.mk I) J
  have : L.IsHopfIdeal k := (comap_mk_hopfIdeal_properties (k := k) I J).1
  have hle : closureIdentityIdeal ρ.ker ≤ L := by
    refine closureIdentityIdeal_le _ L ?_ (killsIdeal_one L)
    intro a ha
    apply vanishingIdeal_le_closureIdentityIdeal H
    exact (mem_vanishingIdeal_iff _ _ _ _).mpr fun g hg =>
      (mem_vanishingIdeal_iff _ _ _ _).mp ha (inc I g) hg
  have hT := ht.map_mk I (identityComponentIdeal_le_of_isPrime _)
  have := hT.isHopfIdeal
  exact ⟨inferInstance,inferInstance,
    isTorus_of_le_of_isTorus _ J hT.isTorus (Ideal.map_le_iff_le_comap.mpr hle)⟩

end AlgebraicGeometry.GroupScheme
