import AlgGroups.Structure.GIT.TupleLimits
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LimitOn

/-! # Simultaneous conjugation and tuple limits

The index set need not be finite. For a finite tuple these are the
coordinatewise limits for the conjugation action on the product.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {I : Type*}

section Limits

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}
  {v : I → Points (Spec[R] A) (baseSpec R)}

theorem tupleSubgroup_limit (hv : ∀ i, v i ∈ dynamicParabolic R A c) :
    tupleSubgroup (tupleLimit c v hv) = leviImage c (tupleSubgroup v) := by
  have hh := tupleSubgroup_le_iff.mpr hv
  let f := limitOn c hh
  have he : Set.range (tupleLimit c v hv) =
      f '' ((tupleSubgroup v).subtype ⁻¹' Set.range v) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨v i, tuple_mem v i⟩, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨i, hi⟩, rfl⟩
      change v i = x at hi
      subst x
      exact ⟨i, rfl⟩
  rw [tupleSubgroup, he, ← MonoidHom.map_closure]
  have htop : Subgroup.closure ((tupleSubgroup v).subtype ⁻¹' Set.range v) = ⊤ :=
    Subgroup.closure_preimage_eq_top _
  rw [htop, Subgroup.map_top]
  exact limitOn_range hh

end Limits

end AlgebraicGeometry.GroupScheme
