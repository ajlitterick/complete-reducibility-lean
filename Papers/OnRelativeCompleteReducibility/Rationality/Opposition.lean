import Papers.OnRelativeCompleteReducibility.Rationality.Levi

/-! # Rational opposition

A preferred rational representative on one side and definition over
the ground field on the other suffice to descend a signed pair. The
common-Levi criterion requires the intersection to be a Levi of both.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

section Ideals

variable [_root_.IsReduced (k ⊗[F] A₀)]

theorem IsDefinedOver.parabolic_ideal (h : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c)) :
    ∃ I : Ideal A₀, dynamicParabolicIdeal k (k ⊗[F] A₀) c =
      I.map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)) := by
  obtain ⟨I, hi, hr⟩ := h.exists_ideal
  have := isReduced_dynamicParabolic (A := (k ⊗[F] A₀)) c
  refine ⟨I, le_antisymm (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)
    (le_of_forall_killsIdeal (k := k) _ _ fun x hx => ?_)⟩
  · exact (killsIdeal_parabolic_iff_mem c x).mpr ((hi x).mpr hx)
  · exact (hi x).mp ((killsIdeal_parabolic_iff_mem c x).mp hx)

/-- Since the scheme intersection is the smooth Levi, the sum of
the two defining ideals is already radical. -/
theorem isDefinedOver_levi_of_opposite (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c))
    (hq : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c.neg)) :
    IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c) := by
  obtain ⟨I, hi⟩ := hp.parabolic_ideal
  obtain ⟨J, hj⟩ := hq.parabolic_ideal
  have he : dynamicLeviIdeal k (k ⊗[F] A₀) c =
      (I ⊔ J).map (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)) := by
    rw [Ideal.map_sup, ← hi, ← hj]
    refine le_antisymm (dynamicLeviIdeal_le_sup c)
      (sup_le (dynamicParabolicIdeal_le_dynamicLeviIdeal k (k ⊗[F] A₀) c) ?_)
    rw [← dynamicLeviIdeal_neg c]
    exact dynamicParabolicIdeal_le_dynamicLeviIdeal k (k ⊗[F] A₀) c.neg
  apply isDefinedOver_of_isReduced (I ⊔ J)
  · intro x
    rw [← he]
    exact (killsIdeal_levi_iff_mem c x).symm
  · rw [← he]
    exact isReduced_dynamicLevi c

end Ideals

theorem IsRelativeParabolicPartner.descend (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : IsRelativeParabolicPartner k (k ⊗[F] A₀) K P Q)
    (hp : IsRationalParabolic F K P) (hq : IsDefinedOver F Q) :
    RationalPartner F K P Q := by
  have := isReduced_of_isReductive hG
  have hl := h.isRLeviOf_right
  obtain ⟨c, rfl, rfl⟩ := h
  have hL := isDefinedOver_levi_of_opposite hp.defined hq
  obtain ⟨d, hd, he, hl'⟩ := hp.descend_pair hG
    ((K.exists_cocharacter_iff_hom_mem _).mp ⟨c, rfl⟩) rfl hL
  rw [dynamicParabolic_inter_neg, hl'] at hl
  exact ⟨d, hd, he, hl.eq_neg_of_inf_eq hG (by
    rw [← he, dynamicParabolic_inter_neg, hl'])⟩

/-- Corrected rational analogue of Lemma 2.7 at the level of pairs.
Both the ambient and acting groups may be disconnected. -/
theorem rationalPartner_iff_common_levi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) (hp : IsRationalParabolic F K P)
    (hq : IsRationalParabolic F K Q) :
    RationalPartner F K P Q ↔ IsRLeviOf k (k ⊗[F] A₀) (P ⊓ Q) P ∧ IsRLeviOf k (k ⊗[F] A₀) (P ⊓ Q) Q := by
  have := isReduced_of_isReductive hG
  rw [← isRelativeParabolicPartner_iff_common_levi hG hK hp.geometric hq.geometric]
  exact ⟨RationalPartner.geometric, fun h => h.descend hG hp hq.defined⟩

end AlgebraicGeometry.GroupScheme
