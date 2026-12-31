import AlgGroups.Structure.Borel.BorelFixedPoint
import AlgGroups.Structure.SimpleFactors.Classification
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Examples.RatioKernel

/-! # The image torus in PGL₂ has dimension one -/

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

theorem torus_dim : algDim (B ⧸ I) = 1 := by
  have he := ker_hom hq
  let f := Ideal.Quotient.liftₐ I ((wtBialgHom.{u} k weights).comp q).toAlgHom (fun _ hx => he.ge hx)
  have hi : Function.Injective f :=
    RingHom.lift_injective_of_ker_le_ideal _ (fun _ ha => he.ge ha) he.le
  obtain ⟨a,ha,h⟩ := fiber_dimension_generic f hi
  obtain ⟨z,hz⟩ := exists_algHom_ne_zero_of_isReduced (k := k) ha
  apply le_antisymm
  · rw [← algDim_diagHopf_diagM (k := k) 1,(h z hz).2]
    exact Nat.le_add_right _ _
  · apply Nat.one_le_iff_ne_zero.mpr
    intro hzero
    have : Finite ((B ⧸ I) →ₐ[k] k) := algDim_eq_zero_iff_finite_algHom.mp hzero
    have : Finite (WithConv ((B ⧸ I) →ₐ[k] k)) := Finite.of_injective _ WithConv.ofConv_injective
    apply torus_ne_bot hq
    apply killSubgroup_eq_bot_of_finite
    exact (Set.finite_range (kPointsPullHom (Bialgebra.Quotient.mkBialgHom (R := k) I))).subset
      fun _ hx => exists_kPointsPullHom_mk_eq I ((mem_killSubgroup_iff _ _).mp hx)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.PGLTwo
