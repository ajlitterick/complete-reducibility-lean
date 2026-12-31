import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.DiagonalRatio
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.ProjectiveNormaliser

/-! # The image torus in PGL₂ is parametrised by the ratio -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo

variable {k B : Type u} [Field k] [IsAlgClosed k] [CommRing B] [HopfAlgebra k B]
  [Algebra.FiniteType k B] [IsDomain B]
variable {q : B →ₐc[k] GLHopf k (Fin 2)} (hq : IsCentreQuotient q)
local notation "A" => GLHopf k (Fin 2)
local notation "D" => glTorusIdeal k 2
local notation "I" => pushIdeal (k := k) (B := B) q D
local notation "π" => kPointsPullHom (k := k) q

include hq

omit [IsDomain B] in
theorem ker_hom : RingHom.ker ((wtBialgHom.{u} k weights).comp q).toAlgHom.toRingHom = I := by
  ext x
  rw [RingHom.mem_ker,mem_pushIdeal]
  change wtBialgHom.{u} k weights (q x) = 0 ↔ _
  constructor
  · intro hx
    apply mem_of_forall_killsIdeal (k := k) D
    intro y hy
    obtain ⟨t,ht⟩ := ratio (x := y) ((mem_killSubgroup_iff _ _).mpr hy)
    have he : π y = π ((diag t)⁻¹) := by
      rw [map_inv]
      exact eq_inv_of_mul_eq_one_right (by rw [← map_mul]; exact
        (hq.kPointsPullHom_eq_one_iff _).mpr ht)
    change (π y).ofConv x = 0
    rw [he]
    have hk : (diag t)⁻¹ ∈ killSubgroup (k := k) (wtTorusIdeal.{u} k weights) :=
      (killSubgroup (k := k) (wtTorusIdeal.{u} k weights)).inv_mem
        ((mem_killSubgroup_iff _ _).mpr (kills_diag t))
    exact ((mem_killSubgroup_iff _ _).mp hk) (q x) ((mem_wtTorusIdeal k weights _).mpr hx)
  · intro hx
    apply eq_zero_of_forall_ofConv (k := k)
    intro y
    exact ((mem_killSubgroup_iff _ _).mp (diagonal_weight y)) (q x) hx

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
