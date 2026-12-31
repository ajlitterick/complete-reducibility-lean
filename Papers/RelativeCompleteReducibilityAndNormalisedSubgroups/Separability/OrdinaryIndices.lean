import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Separability.Consequences

/-! # Journal Remark 5.9, using the indices before taking images -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "E" H:max => V (closureIdentityIdeal H)
local notation:max "pts" => MulEquiv.toMonoidHom (Spec.mapMulEquiv (R := k) (S := A) (T := k))

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation:max "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation:max "K₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation:max "N" => normaliserPoints k K₀
local notation:max "C" => centraliserPoints k K₀
local notation:max "G₀" => identityComponentIdeal k A

private theorem coprime_image {G : Type u} [Group G] {H U Z : Subgroup G} {p : ℕ}
    (h : Nat.Coprime p (U.relIndex H)) : Nat.Coprime p (imageIndex H U Z) :=
  Nat.Coprime.of_dvd_right (imageIndex_dvd H U Z) h

include hG hK

theorem remark_5_9 (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) ((E N).relIndex H)) :
    IsSeparableFor (k := k) K H :=
  theorem_5_4 hG K hK H hn
    (hc.imp_right fun h => ⟨h.1,coprime_image h.2⟩)

theorem remark_5_9_component (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) ((E H).relIndex H)) :
    IsSeparableFor (k := k) K H :=
  theorem_5_4_component hG K hK H hn
    (hc.imp_right fun h => ⟨h.1,coprime_image h.2⟩)

theorem remark_5_9_normaliser (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) ((E N).relIndex N)) :
    IsSeparableFor (k := k) K H :=
  theorem_5_4_normaliser hG K hK H hn
    (hc.imp_right fun h => ⟨h.1,coprime_image h.2⟩)

theorem remark_5_9_separable_pair (hn : H ≤ N) (hp : IsReductivePairFor (k := k) K H)
    (hc : CharZero k ∨ VeryGoodCharacteristic k A ∧
      Nat.Coprime (ringChar k) ((V G₀).relIndex H)) :
    IsSeparableFor (k := k) K H :=
  corollary_5_7 hG K hK H hn hp
    (hc.imp_right fun h => ⟨h.1,coprime_image h.2⟩)

theorem remark_5_9_cr_pair (hn : H ≤ N) (hp : IsReductivePairFor (k := k) K H)
    (hc : CharZero k ∨ VeryGoodCharacteristic k A ∧
      Nat.Coprime (ringChar k) ((V G₀).relIndex H))
    (hss : IsSemisimpleAd (k := k) K H) :
    IsRelativelyGCompletelyReducible k A Kₛ (H.map pts) :=
  corollary_5_8 hG K hK H hn hp
    (hc.imp_right fun h => ⟨h.1,coprime_image h.2⟩) hss

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
