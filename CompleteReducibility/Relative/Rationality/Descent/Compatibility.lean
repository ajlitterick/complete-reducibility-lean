/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Descent.Representatives
import CompleteReducibility.Relative.Rationality.Transfer
import CompleteReducibility.Relative.Parabolics.TorusIntersections
import AlgGroups.Structure.Rationality.Intersection

/-! # Commuting rational representatives -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- It suffices for the prescribed cocharacter to land in the
parabolic. Its parabolic need not be contained in that parabolic. -/
theorem IsRationalParabolic.align_of_mem (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hQ : IsRationalParabolic F K Q)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hc : RationalIn F K c)
    (hm : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ Q = dynamicParabolic k (k ⊗[F] A₀) d ∧
      CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d := by
  obtain ⟨x, rfl⟩ := hc.lift
  obtain ⟨y, hy, hxy⟩ := hQ.geometric.exists_cocharacter_in_levi_of_mem hm
  obtain ⟨d, hd, he, hm'⟩ := hQ.represent_inside hG (hf.inf_levi hc.1 hc.eval_mem)
    y hy hxy.levi_symm le_rfl
  exact ⟨d, hd, he, (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
    fun t => (killsIdeal_levi_iff_mem _ _).mpr (hm' t)⟩

/-- For two rational parabolics of a rational acting subgroup K,
commuting representatives exist over F exactly when they exist
geometrically. K need not be reductive. -/
theorem rationallyCompatible_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hP : IsRationalParabolic F K P) (hQ : IsRationalParabolic F K Q) :
    RationallyCompatible F K P Q ↔ ContainsMaxTorusOf k (k ⊗[F] A₀) K (P ⊓ Q) := by
  rw [hP.geometric.containsMaxTorusOf_inf_iff_commuting hQ.geometric]
  constructor
  · rintro ⟨c, d, hc, hd, he, he', hcd⟩
    obtain ⟨x, rfl⟩ := hc.lift
    obtain ⟨y, rfl⟩ := hd.lift
    exact ⟨x, y, he, he', hcd⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    have hfQ : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ Q) := by
      obtain ⟨z, hz, rfl⟩ := hQ
      exact hf.inf_parabolic hz.1 hz.eval_mem
    obtain ⟨c, hc, hp, hm⟩ := hP.represent_inside hG hfQ a ha hab
      ((dynamicLevi_le_dynamicParabolic _ _ _).trans hb.ge)
    obtain ⟨d, hd, hq, hcd⟩ := hQ.align_of_mem hG hf hc hm
    exact ⟨c, d, hc, hd, hp, hq, hcd⟩

theorem IsRationalParabolic.compatible (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hP : IsRationalParabolic F K P) (hQ : IsRationalParabolic F K Q) :
    RationallyCompatible F K P Q :=
  (rationallyCompatible_iff hG hf hP hQ).mpr
    (hP.geometric.containsMaxTorusOf_inf hK hQ.geometric)

end AlgebraicGeometry.GroupScheme
