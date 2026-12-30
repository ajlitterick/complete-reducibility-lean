import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Compatibility
import Papers.OnRelativeCompleteReducibility.Rationality.Reconstruction

/-! # Ascent over a ground field

All tests in this file use rational cocharacters. The Levi tests
are written on the ambient group via the factorisation criterion.
Only the ordinary maximal-parabolic test uses connectedness of G.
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
  (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
  (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))

include hG hK hf

/-- Even a single minimal parabolic admitting a witness suffices. -/
theorem rational_criterion_iff_one_minimal :
    RelativeCocharacterCriterionOver F K H ↔
      ∃ P, IsMinimalRationalOvergroup F K H P ∧ RationalWitness F K P H := by
  constructor
  · intro h
    obtain ⟨c, hc, hh, hi⟩ := h.exists_irreducibleInLevi hG
    exact ⟨_, hi.minimalOvergroup hG hc (hh.trans (dynamicLevi_le_dynamicParabolic _ _ _)),
      c, hc, rfl, hh⟩
  · rintro ⟨P, hm, hw⟩
    exact rational_criterion_of_minimal hG hm hw fun _ hQ _ =>
      hm.prop.1.compatible hG hK hf hQ

/-- Proposition 5.5(i), rational cocharacter formulation. -/
theorem rational_criterion_iff_inLevi (hc : RationalIn F K c) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    RelativeCocharacterCriterionOver F K H ↔ RationalCRInLevi F K H c :=
  ⟨fun h => h.inLevi hG hc hh, fun h => h.criterion_of_compatible hG hc hh
    fun _ hm _ _ _ hQ _ => hm.prop.1.compatible hG hK hf hQ⟩

/-- Proposition 5.5(ii), rational cocharacter formulation. -/
theorem rational_criterion_iff_inMinimalLevi (hc : RationalIn F K c)
    (hm : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c)) :
    RelativeCocharacterCriterionOver F K H ↔ RationalIrreducibleInLevi F K H c :=
  (rational_criterion_iff_inLevi hG hK hf hc hm.prop.2).trans (hm.cr_iff_irreducible hc)

theorem rational_criterion_iff_exists_irreducible :
    RelativeCocharacterCriterionOver F K H ↔
      ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c ∧ RationalIrreducibleInLevi F K H c := by
  refine ⟨fun h => h.exists_irreducibleInLevi hG, ?_⟩
  rintro ⟨c, hc, hh, hi⟩
  exact (rational_criterion_iff_inLevi hG hK hf hc hh).mpr hi.cr

/-- The cocharacter version of Theorem 5.6 for possibly disconnected G.
Use maximal non-Levi parabolics. -/
theorem rational_nonLevi_tfae :
    List.TFAE [
      RelativeCocharacterCriterionOver F K H,
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalNonLevi F K) H,
      ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c ∧ RationalIrreducibleInLevi F K H c] := by
  tfae_have 1 ↔ 2 := rational_criterion_iff_nonLevi_test hG hK
  tfae_have 1 ↔ 3 := rational_criterion_iff_exists_irreducible hG hK hf
  tfae_finish

/-- Theorem 5.6 for rational cocharacters. -/
theorem theorem_5_6_cocharacters [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] :
    List.TFAE [
      RelativeCocharacterCriterionOver F K H,
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalParabolic F K) H,
      ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c ∧ RationalIrreducibleInLevi F K H c] := by
  rw [← isMaximalRationalNonLevi_eq hG]
  exact rational_nonLevi_tfae hG hK hf

end AlgebraicGeometry.GroupScheme
