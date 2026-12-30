import Papers.OnRelativeCompleteReducibility.Rationality.Descent.ScalarRestriction

/-! # Subgroup tests in ambient coordinates over the ground field -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem rational_criterion_iff_forall :
    RelativeCocharacterCriterionOver F K H ↔
    ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d → H ≤ dynamicParabolic k (k ⊗[F] A₀) d →
      ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧ dynamicParabolic k (k ⊗[F] A₀) d = dynamicParabolic k (k ⊗[F] A₀) e ∧
        H ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  refine ⟨fun h d hd => h _ ⟨d, hd, rfl⟩, ?_⟩
  rintro h _ ⟨d, hd, rfl⟩
  exact h d hd

theorem rational_irreducible_iff_forall :
    RelativeIrreducibleCriterionOver F K H ↔
    ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d → H ≤ dynamicParabolic k (k ⊗[F] A₀) d →
      dynamicParabolic k (k ⊗[F] A₀) d = ⊤ := by
  refine ⟨fun h d hd => h _ ⟨d, hd, rfl⟩, ?_⟩
  rintro h _ ⟨d, hd, rfl⟩
  exact h d hd

variable (I : Ideal A₀) [I.IsHopfIdeal F]

theorem comap_le_parabolic_iff (hh : H ≤ (affinePoints (scalarQuotient F k I)).range) (z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))) :
    H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I)) ≤ dynamicParabolic k (k ⊗[F] (A₀ ⧸ I)) z ↔ H ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharPush (scalarQuotient F k I) z) := by
  rw [← comap_affinePoints_parabolic (scalarQuotient F k I) (scalarQuotient_surjective F k I),
    ← Subgroup.map_le_iff_le_comap, Subgroup.map_comap_eq, inf_eq_right.mpr hh]

theorem comap_le_levi_iff (hh : H ≤ (affinePoints (scalarQuotient F k I)).range) (z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))) :
    H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I)) ≤ dynamicLevi k (k ⊗[F] (A₀ ⧸ I)) z ↔ H ≤ dynamicLevi k (k ⊗[F] A₀) (cocharPush (scalarQuotient F k I) z) := by
  rw [← comap_affinePoints_levi (scalarQuotient F k I) (scalarQuotient_surjective F k I),
    ← Subgroup.map_le_iff_le_comap, Subgroup.map_comap_eq, inf_eq_right.mpr hh]

theorem rational_parabolic_eq_iff (z w : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))) :
    dynamicParabolic k (k ⊗[F] (A₀ ⧸ I)) z = dynamicParabolic k (k ⊗[F] (A₀ ⧸ I)) w ↔
      dynamicParabolic k (k ⊗[F] A₀) (cocharPush (scalarQuotient F k I) z) ⊓ (affinePoints (scalarQuotient F k I)).range =
      dynamicParabolic k (k ⊗[F] A₀) (cocharPush (scalarQuotient F k I) w) ⊓ (affinePoints (scalarQuotient F k I)).range := by
  rw [← comap_affinePoints_parabolic (scalarQuotient F k I) (scalarQuotient_surjective F k I),
    ← comap_affinePoints_parabolic (scalarQuotient F k I) (scalarQuotient_surjective F k I), comap_eq_iff_inf_range_eq]

theorem rational_irreducible_preimage_iff (hh : H ≤ (affinePoints (scalarQuotient F k I)).range) :
    RelativeIrreducibleCriterionOver (k := k) (A₀ := A₀ ⧸ I) F (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d → CocharFactorsThrough (extendIdeal F k I) d →
        H ≤ dynamicParabolic k (k ⊗[F] A₀) d → (affinePoints (scalarQuotient F k I)).range ≤ dynamicParabolic k (k ⊗[F] A₀) d := by
  rw [rational_irreducible_iff_forall]
  have he (z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))) : dynamicParabolic k (k ⊗[F] (A₀ ⧸ I)) z = ⊤ ↔
      (affinePoints (scalarQuotient F k I)).range ≤ dynamicParabolic k (k ⊗[F] A₀) (cocharPush (scalarQuotient F k I) z) := by
    rw [← comap_le_parabolic_iff I le_rfl, MonoidHom.comap_range_self, top_le_iff]
  constructor
  · intro h d hd hI hp
    obtain ⟨z, hz, rfl⟩ := hd.exists_preimage I hI
    exact (he z).mp (h z hz ((comap_le_parabolic_iff I hh z).mpr hp))
  · intro h z hz hp
    exact (he z).mpr (h _ (hz.scalarPush I) (cocharFactorsThrough_scalarPush I z)
      ((comap_le_parabolic_iff I hh z).mp hp))

theorem rational_criterion_preimage_iff (hh : H ≤ (affinePoints (scalarQuotient F k I)).range) :
    RelativeCocharacterCriterionOver (k := k) (A₀ := A₀ ⧸ I) F (K.preimage (scalarQuotient F k I)) (H.comap (affinePoints (A := (k ⊗[F] A₀)) (scalarQuotient F k I))) ↔
      ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d → CocharFactorsThrough (extendIdeal F k I) d →
        H ≤ dynamicParabolic k (k ⊗[F] A₀) d →
        ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧ CocharFactorsThrough (extendIdeal F k I) e ∧
          dynamicParabolic k (k ⊗[F] A₀) d ⊓ (affinePoints (scalarQuotient F k I)).range = dynamicParabolic k (k ⊗[F] A₀) e ⊓ (affinePoints (scalarQuotient F k I)).range ∧
          H ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  rw [rational_criterion_iff_forall]
  constructor
  · intro h d hd hI hp
    obtain ⟨z, hz, rfl⟩ := hd.exists_preimage I hI
    obtain ⟨w, hw, he, hl⟩ := h z hz ((comap_le_parabolic_iff I hh z).mpr hp)
    exact ⟨_, hw.scalarPush I, cocharFactorsThrough_scalarPush I w,
      (rational_parabolic_eq_iff I z w).mp he, (comap_le_levi_iff I hh w).mp hl⟩
  · intro h z hz hp
    obtain ⟨e, he, hI, heq, hl⟩ := h _ (hz.scalarPush I) (cocharFactorsThrough_scalarPush I z)
      ((comap_le_parabolic_iff I hh z).mp hp)
    obtain ⟨w, hw, rfl⟩ := he.exists_preimage I hI
    exact ⟨w, hw, (rational_parabolic_eq_iff I z w).mpr heq, (comap_le_levi_iff I hh w).mpr hl⟩

end AlgebraicGeometry.GroupScheme
