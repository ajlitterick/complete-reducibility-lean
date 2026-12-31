import AlgGroups.Structure.Lie.Separability.FiniteExtension
import AlgGroups.Structure.Lie.Separability.ImageIndices
import AlgGroups.Structure.Lie.Separability.VeryGoodCriterion
import CompleteReducibility.Separability.ConnectedCriterion

/-! # Gruchot–Litterick–Röhrle, Theorem 5.4

Write J for the subgroup acting on K° by inner automorphisms. Each
of the three indices in the theorem is divisible by [H : H ∩ J].
This proves all three assertions without comparing the first index
with the index for N. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A]
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "E" H:max => V (closureIdentityIdeal H)

variable (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) (H : Subgroup (WithConv (A →ₐ[k] k)))
local notation:max "K₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (A ⧸ K))
local notation:max "N" => normaliserPoints k K₀
local notation:max "C" => centraliserPoints k K₀

include hG hK

private theorem actor_index (hn : H ≤ N) (m : ℕ)
    (hd : ∀ [(K₀).IsHopfIdeal k] [IsDomain (A ⧸ K₀)],
      IsReductive k (Spec[k] (A ⧸ K₀)) → (V K₀ ⊔ C : Subgroup Pt).relIndex H ∣ m)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧ Nat.Coprime (ringChar k) m) :
    IsSeparableFor (k := k) K H := by
  rcases hc with h0 | ⟨⟨hr,I,_,_,hT,hvg⟩,hp⟩
  · exact isSeparableFor_of_charZero K H
  rcases CharP.char_is_prime_or_zero k (ringChar k) with hpr | h0
  · have := isReduced_of_isReductive hG
    have := isReduced_of_isReductive hK
    obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K (identityComponentIdeal k (A ⧸ K))
    have : IsDomain (A ⧸ K₀) := isDomain_of_bialgEquiv e
    have hred := (isReductive_iff_of_bialgEquiv e).mpr (isReductive_quotient_identityComponentIdeal hK)
    apply (isSeparableFor_component K H).mp
    refine separable_of_absolute K₀ (separable_equiv e (separable_veryGood hvg)) H hn ?_
    exact fun he => (hpr.coprime_iff_not_dvd.mp hp) ((ringChar.dvd he).trans (hd hred))
  · have : CharP k 0 := ringChar.of_eq h0
    have : CharZero k := CharP.charP_to_charZero k
    exact isSeparableFor_of_charZero K H

/-- **Journal Theorem 5.4**, for the index of π(H ∩ N°) in π(H). -/
theorem theorem_5_4 (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) (imageIndex H (E N) C)) : IsSeparableFor (k := k) K H :=
  actor_index hG K hK H hn _ (by intro _ _ hr; exact inner_dvd_imageIndex K₀ hr H) hc

/-- **Journal Theorem 5.4**, using the index of π(H°) in π(H). -/
theorem theorem_5_4_component (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) (imageIndex H (E H) C)) : IsSeparableFor (k := k) K H :=
  actor_index hG K hK H hn _ (by intro _ _ hr; exact inner_dvd_imageIndex_component K₀ hr H hn) hc

/-- **Journal Theorem 5.4**, using the index of π(N°) in π(N). -/
theorem theorem_5_4_normaliser (hn : H ≤ N)
    (hc : CharZero k ∨ VeryGoodCharacteristic k (A ⧸ K) ∧
      Nat.Coprime (ringChar k) (imageIndex N (E N) C)) : IsSeparableFor (k := k) K H :=
  actor_index hG K hK H hn _ (by intro _ _ hr; exact inner_dvd_imageIndex_normaliser K₀ hr H hn) hc

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
