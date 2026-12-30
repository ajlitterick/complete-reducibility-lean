import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.ConjugateLimits
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.LeviImage

/-! # Uniqueness of the relative projection from minimal parabolics

For compatible rational parabolics the conjugator is already rational.
In particular it is one element of K(F) for the whole subgroup H.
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

variable (F) in
/-- The geometric realisation of K(F) inside G(k). -/
noncomputable def rationalPointsIn (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k)) :=
  rationalPoints F k A₀ ⊓ K.pointsSubgroup (baseSpec k)

/-- For two rational representatives of the same parabolic, the
retractions differ on the entire parabolic by unipotent conjugacy. -/
theorem conjugateLimits_of_parabolic_eq (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (he : dynamicParabolic k (k ⊗[F] A₀) c = dynamicParabolic k (k ⊗[F] A₀) d) :
    ConjugateLimits (R := k) (A := (k ⊗[F] A₀)) (rationalPointsIn (A₀ := A₀) F K ⊓ dynamicUnipotent k (k ⊗[F] A₀) d)
      (dynamicParabolic k (k ⊗[F] A₀) c) c d := by
  have hw : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) (dynamicLevi k (k ⊗[F] A₀) c) :=
    ⟨c, hc, he.symm, le_rfl⟩
  obtain ⟨g, hg, hk, hu, hl⟩ := hw.exists_conjugator hG hd
  refine ⟨le_rfl, he.le, g, ⟨⟨hg, hk⟩, hu⟩, fun x hx => ?_⟩
  have hm := limitMap_mem_dynamicLevi k (k ⊗[F] A₀) c ⟨x, hx⟩
  have hp := he.le (dynamicLevi_le_dynamicParabolic k (k ⊗[F] A₀) c hm)
  exact (limitMap_limitMap_of_unipotent_le (dynamicUnipotent_antitone hG he.ge)
    (he.le hx) hx hp).symm.trans (limitMap_eq_conj_of_mem_conj_levi d ⟨_, hp⟩ hu (hl _ hm))

theorem conjugateLimits_of_representatives (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (he : dynamicParabolic k (k ⊗[F] A₀) c = dynamicParabolic k (k ⊗[F] A₀) d) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    ConjugateLimits (R := k) (A := (k ⊗[F] A₀)) (rationalPointsIn (A₀ := A₀) F K) H c d := by
  obtain ⟨hp, hq, g, hg, hl⟩ := (conjugateLimits_of_parabolic_eq hG hc hd he).mono hh
  exact ⟨hp, hq, g, hg.1, hl⟩

/-- Compatible choices for two minimal parabolics have identical
Levis. -/
theorem minimal_rational_levi_eq_of_commute (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c))
    (hn : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) d))
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d) :
    dynamicLevi k (k ⊗[F] A₀) c = dynamicLevi k (k ⊗[F] A₀) d :=
  le_antisymm (dynamicLevi_le_of_le_parabolic_of_commute hG hcd
    (hm.irreducible hc d hd hcd hn.prop.2))
    (dynamicLevi_le_of_le_parabolic_of_commute hG hcd.levi_symm
      (hn.irreducible hd c hc hcd.levi_symm hm.prop.2))

set_option maxHeartbeats 500000 in
/-- For compatible minimal parabolics the limits are conjugate even
on their intersection. No reductivity or rationality of K is required. -/
theorem minimal_limits_on_inf (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c))
    (hn : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) d))
    (ht : RationallyCompatible F K (dynamicParabolic k (k ⊗[F] A₀) c) (dynamicParabolic k (k ⊗[F] A₀) d)) :
    ConjugateLimits (R := k) (A := (k ⊗[F] A₀)) (rationalPointsIn (A₀ := A₀) F K) (dynamicParabolic k (k ⊗[F] A₀) c ⊓ dynamicParabolic k (k ⊗[F] A₀) d) c d := by
  obtain ⟨a, b, ha, hb, he, hf, hab⟩ := ht
  have hL := minimal_rational_levi_eq_of_commute hG ha hb (H := H) (he ▸ hm) (hf ▸ hn) hab
  let T := dynamicParabolic k (k ⊗[F] A₀) c ⊓ dynamicParabolic k (k ⊗[F] A₀) d
  have hl := conjugateLimits_of_representatives hG hc ha he (H := T) inf_le_left
  have hr := conjugateLimits_of_representatives hG hd hb hf (H := T) inf_le_right
  have hm' : T ≤ dynamicParabolic k (k ⊗[F] A₀) a := inf_le_left.trans he.le
  have hn' : T ≤ dynamicParabolic k (k ⊗[F] A₀) b := inf_le_right.trans hf.le
  refine hl.trans (ConjugateLimits.trans (ConjugateLimits.of_eq hm' hn' ?_) hr.symm)
  exact fun _ hx => limitMap_eq_of_common_levi hab.cocharsCommute hL (hm' hx) (hn' hx)

theorem minimal_limits_conjugate (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c))
    (hn : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) d)) :
    ConjugateLimits (R := k) (A := (k ⊗[F] A₀)) (rationalPointsIn (A₀ := A₀) F K) H c d :=
  (minimal_limits_on_inf hG hc hd hm hn (hm.prop.1.compatible hG hK hf hn.prop.1)).mono
    (le_inf hm.prop.2 hn.prop.2)

end AlgebraicGeometry.GroupScheme
