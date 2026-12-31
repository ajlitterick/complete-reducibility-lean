import AlgGroups.Structure.Subgroups.ClosedPoints

/-! # Geometric points of nested affine subgroups -/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem inc_range (I : Ideal A) [I.IsHopfIdeal k] : (inc I).range = V I := by
  ext g
  rw [mem_killSubgroup_iff]
  exact ⟨by rintro ⟨x,rfl⟩; exact killsIdeal_kPointsPullHom_mk I x,
    exists_kPointsPullHom_mk_eq I⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
theorem comap_points (I : Ideal A) [I.IsHopfIdeal k] (J : Ideal (A ⧸ I)) [J.IsHopfIdeal k]
    [(J.comap (Ideal.Quotient.mk I)).IsHopfIdeal k] :
    V (J.comap (Ideal.Quotient.mk I)) = (V J).map (inc I) :=
  (map_pull_killSubgroup I J).symm

end AlgebraicGeometry.GroupScheme
