import AlgGroups.Foundations.HopfPoints
import AlgGroups.Foundations.Rational.Basic

/-! # Pullback of rational representations

Use `hρ.comp_pull f` for the representation pulled back along the morphism
with comorphism `f`. The matrix coefficient pulls back by applying `f`.
-/

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {W : Type*} [AddCommGroup W] [Module k W]
    {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- Pullback of regular matrix coefficients. -/
theorem IsRational.comp_pull {D : Type u} [CommRing D] [HopfAlgebra k D]
    (hρ : IsRational ρ) (f : A →ₐc[k] D) : IsRational (ρ.comp (pull f)) := by
  intro ℓ v
  obtain ⟨a,ha⟩ := hρ ℓ v
  exact ⟨f a,fun x => ha (pull f x)⟩

end AlgebraicGeometry.GroupScheme
