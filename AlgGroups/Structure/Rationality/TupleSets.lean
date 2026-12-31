import AlgGroups.Structure.GIT.TupleLimits
import AlgGroups.Structure.Rationality.Points

/-! # Ground points and cocharacter-closed sets of tuples -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]
variable {I : Type*}

variable (F) in
/-- Cocharacter closure for simultaneous conjugation. Test every
point of the set, with no choice of orbit representative. -/
def IsCocharacterClosedOver (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) (S : Set (I → (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)))) : Prop :=
  ∀ v ∈ S, ∀ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c → ∀ w, HasTupleLimit c v w → w ∈ S

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

variable (F) in
/-- The geometric realisation of K(F) inside G(k). -/
noncomputable def rationalPointsIn (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) :=
  rationalPoints F k A₀ ⊓ K.pointsSubgroup (baseSpec k)

end AlgebraicGeometry.GroupScheme
