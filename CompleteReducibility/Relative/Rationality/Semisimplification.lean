/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Descent.Criterion
import CompleteReducibility.Relative.Rationality.Descent.Compatibility
import AlgGroups.Structure.Levi.ImageInterval

/-! # Relative semisimplification over the ground field -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

set_option maxHeartbeats 500000 in
/-- Minimality forces the projection to be irreducible for the
cocharacter test, even without reductivity of G or K. -/
theorem IsMinimalRationalOvergroup.irreducible_leviImage [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c))
    (hc : RationalIn F K c) : RationalIrreducibleInLevi F K (leviImage c H) c := by
  intro d hd hcd hh
  let M := dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c
  obtain ⟨m, hf⟩ := hc.exists_nsmul_add hd hcd
  obtain ⟨f, hr, -, hp, -⟩ := hf m le_rfl
  have hP : IsRationalParabolic F K (M ⊔ dynamicUnipotent k (k ⊗[F] A₀) c) := ⟨f, hr, hp.symm⟩
  have hle := hm.2 ⟨hP, (leviImage_le_iff hm.prop.2).mp hh⟩
    (sup_le (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _))
      (dynamicUnipotent_le_dynamicParabolic _ _ _))
  have he : (M ⊔ dynamicUnipotent k (k ⊗[F] A₀) c) ⊓ dynamicLevi k (k ⊗[F] A₀) c = M :=
    sup_dynamicUnipotent_inf_dynamicLevi c inf_le_right
  exact (le_inf ((dynamicLevi_le_dynamicParabolic _ _ _).trans hle) le_rfl).trans
    (he.le.trans inf_le_left)

variable [Algebra.FiniteType F A₀]

theorem IsMinimalRationalOvergroup.leviImage_CR (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c)) (hc : RationalIn F K c) :
    IsRelativelyGCompletelyReducibleOver F K (leviImage c H) :=
  RelativeCocharacterCriterionOver.descend hG hf
    ((hm.irreducible_leviImage hc).cr.criterion_of_compatible hG hc (leviImage_le _ _)
      (fun _ hm' _ _ _ hQ _ => hm'.prop.1.compatible hG hK hf hQ))

/-- Every subgroup has a relatively completely reducible image over
F obtained from a single rational cocharacter of K. -/
theorem exists_rational_semisimplification (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : K.IsReductive k) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) :
    ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) ∧
      IsMinimalRationalLevi F K (leviImage c H) (dynamicLevi k (k ⊗[F] A₀) c) ∧
      IsRelativelyGCompletelyReducibleOver F K (leviImage c H) := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  obtain ⟨P, hm, -⟩ := (rationalWitness_top (F := F) (K := K) (H := H)).parabolic.exists_minimal
    (le_top (a := H))
  obtain ⟨c, hc, rfl⟩ := hm.prop.1
  exact ⟨c, hc, hm, (hm.irreducible_leviImage hc).minimal hc (leviImage_le _ _),
    hm.leviImage_CR hG hK hf hc⟩

end AlgebraicGeometry.GroupScheme
