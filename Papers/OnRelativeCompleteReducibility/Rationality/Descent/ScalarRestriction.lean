import Papers.OnRelativeCompleteReducibility.Rationality.Levis.Immersion

/-! # Rational cocharacters of an intersection in quotient coordinates -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable (I : Ideal A₀) [I.IsHopfIdeal F]

theorem RationalIn.scalarPush {z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))} (h : RationalIn F (K.preimage (scalarQuotient F k I)) z) :
    RationalIn F K (cocharPush (scalarQuotient F k I) z) := by
  refine ⟨?_, (K.preimage_cocharacter_iff (scalarQuotient F k I) z).mp h.2⟩
  obtain ⟨d₀, rfl⟩ := h.1
  exact ⟨_, (cocharExt_push_scalarQuotient I d₀).symm⟩

theorem cocharFactorsThrough_scalarPush (z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I)))) :
    CocharFactorsThrough (extendIdeal F k I) (cocharPush (scalarQuotient F k I) z) := by
  intro x hx
  rw [← scalarQuotient_ker] at hx
  change (scalarQuotient F k I) x = 0 at hx
  rw [cocharAlg_cocharPush, hx, map_zero]

theorem RationalIn.exists_preimage (h : RationalIn F K c)
    (hc : CocharFactorsThrough (extendIdeal F k I) c) :
    ∃ z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I))), RationalIn F (K.preimage (scalarQuotient F k I)) z ∧ cocharPush (scalarQuotient F k I) z = c := by
  obtain ⟨c₀, rfl⟩ := h.1
  have hm := (cocharFactorsThrough_extendIdeal_iff I c₀).mp hc
  obtain ⟨d₀, hd₀⟩ := exists_cocharPush_of_ker (Bialgebra.Quotient.mkBialgHom (R := F) I)
    Ideal.Quotient.mk_surjective (Ideal.mk_ker (I := I)) hm
  have he := cocharExt_push_scalarQuotient (k := k) I d₀
  rw [hd₀] at he
  refine ⟨cocharExt k d₀, ⟨⟨d₀, rfl⟩, ?_⟩, he⟩
  rw [K.preimage_cocharacter_iff, he]
  exact h.2

theorem rationalIn_preimage_iff :
    (∃ z : Cocharacter k (Spec[k] (k ⊗[F] (A₀ ⧸ I))), RationalIn F (K.preimage (scalarQuotient F k I)) z ∧ cocharPush (scalarQuotient F k I) z = c) ↔
      RationalIn F K c ∧ CocharFactorsThrough (extendIdeal F k I) c := by
  refine ⟨?_, fun h => h.1.exists_preimage I h.2⟩
  rintro ⟨z, hz, rfl⟩
  exact ⟨hz.scalarPush I, cocharFactorsThrough_scalarPush I z⟩

theorem scalarQuotient_range :
    (affinePoints (scalarQuotient F k I)).range =
      (have := isHopfIdeal_extendIdeal F k I
       (ClosedSubgroupScheme.ofHopfIdeal k (k ⊗[F] A₀) (extendIdeal F k I)).pointsSubgroup (baseSpec k)) := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective x
  have := isHopfIdeal_extendIdeal F k I
  rw [mem_affinePoints_range_iff _ (scalarQuotient_surjective F k I), scalarQuotient_ker]
  exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal _ _).symm

end AlgebraicGeometry.GroupScheme
