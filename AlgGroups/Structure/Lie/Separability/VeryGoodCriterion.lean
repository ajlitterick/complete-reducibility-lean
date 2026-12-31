import AlgGroups.Structure.Lie.Separability.IsogenyDescent
import AlgGroups.Structure.RootDatum.BialgEquivTransport
import AlgGroups.Structure.RootDatum.RootDatumBridge

/-! # Very good characteristic for possibly disconnected reductive groups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable (k A : Type u) [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "A₀" => A ⧸ identityComponentIdeal k A

/-- Very good characteristic for a possibly disconnected group means
very good characteristic for the root datum of its identity component. -/
def VeryGoodCharacteristic : Prop :=
  ∃ (hr : IsReductive k (Spec[k] A₀)) (I : Ideal A₀) (_ : I.IsHopfIdeal k)
    (_ : IsDomain (A₀ ⧸ I)) (hT : IsMaxTorusIdeal k A₀ I),
    IsVeryGoodCharGroup I hr hT (ringChar k)

variable {k A} {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]

/-- Change the coordinate ring of the connected actor using the
bialgebra equivalence from the quotient in two stages. -/
theorem separable_equiv [IsDomain B] (e : A ≃ₐc[k] B)
    (h : ∀ X : Subgroup (WithConv (B →ₐ[k] k)), IsSeparablePts X)
    (H : Subgroup (WithConv (A →ₐ[k] k))) : IsSeparablePts H :=
  separable_descent e.toBialgHom
    (kPointsPullHom_surjective_of_injective _ e.injective)
    ⟨Function.LeftInverse.injective (pointDerivation_map_map_symm e),
      Function.RightInverse.surjective (pointDerivation_map_symm_map e)⟩ h H

end AlgebraicGeometry.GroupScheme
