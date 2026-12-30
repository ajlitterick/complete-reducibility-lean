import Papers.OnRelativeCompleteReducibility.Rationality.Levis.LeviFamily

/-! # Proposition 5.5 and Theorem 5.6

Here complete reducibility and irreducibility use Definition 5.1
on the original group and on the actual Levi over the ground field.
Opposition uses the corrected common-Levi condition.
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
  {c₀ : Cocharacter F (Spec[F] A₀)}
  (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hK : K.IsReductive k)
  (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))

include hG hK hf

/-- Proposition 5.5(i), including disconnected reductive groups. -/
theorem proposition_5_5_i (hc : (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k))
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀)) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      IsRelativelyCompletelyReducibleInLeviOver F K H c₀ := by
  rw [remark_5_2 hG hf, relativeCR_inLeviOver_iff hG hf hc hh]
  exact rational_criterion_iff_inLevi hG hK hf ⟨⟨c₀, rfl⟩, hc⟩ hh

/-- The single minimal witness test in the original definition. -/
theorem relativeCR_over_iff_one_minimal :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∃ P, IsMinimalRationalOvergroup F K H P ∧ RationalWitness F K P H :=
  (remark_5_2 hG hf).trans (rational_criterion_iff_one_minimal hG hK hf)

/-- The maximal non-Levi test for the original definition. -/
theorem relativeCR_over_iff_nonLevi :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalNonLevi F K) H :=
  (remark_5_2 hG hf).trans (rational_criterion_iff_nonLevi_test hG hK)

variable [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]

/-- Proposition 5.5(ii) with connected G, as used in Theorem 5.6. -/
theorem proposition_5_5_ii_of_connected
    (hc : (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k))
    (hm : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀))) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      IsRelativelyIrreducibleInLeviOver F K H c₀ := by
  rw [remark_5_2 hG hf, relativeIrreducible_inLeviOver_iff hG hf hc hm.prop.2]
  exact rational_criterion_iff_inMinimalLevi hG hK hf ⟨⟨c₀, rfl⟩, hc⟩ hm

theorem relativeCR_over_iff_exists_irreducible :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∃ c₀ : Cocharacter F (Spec[F] A₀), (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k) ∧
        H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀) ∧ IsRelativelyIrreducibleInLeviOver F K H c₀ := by
  rw [remark_5_2 hG hf, rational_criterion_iff_exists_irreducible hG hK hf]
  constructor
  · rintro ⟨c, ⟨⟨z, rfl⟩, hz⟩, hh, hi⟩
    exact ⟨z, hz, hh, (relativeIrreducible_inLeviOver_iff hG hf hz hh).mpr hi⟩
  · rintro ⟨z, hz, hh, hi⟩
    exact ⟨_, ⟨⟨z, rfl⟩, hz⟩, hh, (relativeIrreducible_inLeviOver_iff hG hf hz hh).mp hi⟩

/-- Theorem 5.6, including the ground-field Levi formulation. -/
theorem theorem_5_6 :
    List.TFAE [
      IsRelativelyGCompletelyReducibleOver F K H,
      CommonLeviTest k (k ⊗[F] A₀) (IsMaximalRationalParabolic F K) H,
      ∃ c₀ : Cocharacter F (Spec[F] A₀), (cocharExt k c₀).hom ∈ K.pointsSubgroup (Gm k) ∧
        H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharExt k c₀) ∧ IsRelativelyIrreducibleInLeviOver F K H c₀] := by
  tfae_have 1 ↔ 2 := (remark_5_2 hG hf).trans (rational_criterion_iff_maximal_test hG hK)
  tfae_have 1 ↔ 3 := relativeCR_over_iff_exists_irreducible hG hK hf
  tfae_finish

end AlgebraicGeometry.GroupScheme
