import AlgGroups.Structure.Disconnected.ComponentMaps
import AlgGroups.Structure.Radical.ImageReductive
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic

/-! # A surjective image of a possibly disconnected reductive group -/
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
open scoped Pointwise
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f

/-- A reduced surjective image on geometric points of a reductive group is reductive. -/
theorem quotient_reductive [_root_.IsReduced A] (hA : IsReductive k (Spec[k] A))
    {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]
    (f : B →ₐc[k] A) (hs : Function.Surjective (pull f)) : IsReductive k (Spec[k] B) := by
  let I := identityComponentIdeal k A
  let J := identityComponentIdeal k B
  obtain ⟨q,hq,_⟩ := restrict_epi f hs
  have hr : IsReductive k (Spec[k] (B ⧸ J)) := isReductive_of_surjective_kPointsPullHom
    (k := k) (B := A ⧸ I) (C := B ⧸ J) (isReductive_quotient_identityComponentIdeal hA) q hq
  have : (⊥ : Ideal B).IsHopfIdeal k := by
    convert isHopfIdeal_ker_bialgHom (BialgHom.id k B); ext x; simp
  let e : (B ⧸ (⊥ : Ideal B)) ≃ₐc[k] B :=
    quotBialgEquivOfSurjective ⊥ (BialgHom.id k B) Function.surjective_id fun b => (Submodule.mem_bot B).symm
  have : _root_.IsReduced (B ⧸ (⊥ : Ideal B)) :=
    isReduced_of_injective e.toAlgEquiv.toRingEquiv.toRingHom e.injective
  have hrb := isReductive_quotient_of_forall_isPrime_le (k := k) (A := B)
    (P := ⊥) (S := J) bot_le (fun L _ _ _ => identityComponentIdeal_le_of_isPrime L) hr
  exact isReductive_of_bialgEquiv e.symm hrb

end AlgebraicGeometry.GroupScheme
