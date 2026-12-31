import AlgGroups.Structure.Dynamic.Units.Centraliser
import CompleteReducibility.OverSubfield
import CompleteReducibility.Relative.Rationality.Descent.Criterion

/-! # The rational unipotent conjugacy criterion

Test relative complete reducibility on the geometric fibre. The same
conjugacy test makes sense for arbitrary subgroups of geometric points.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [HopfAlgebra F A]
local notation:max "GmA" => (k ⊗[F] A)
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

variable (F) in
/-- Test the parabolics defined by F-cocharacters in X. Both the
conjugator and the testing cocharacter must be rational. -/
def RationalConjugacyTest (X H : Subgroup (Pt GmA)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] GmA), RationalCochar F c →
    (∀ t, cocharEval c t ∈ X) → H ≤ parSubgroup k k c →
    ∃ u ∈ uniSubgroup k k c, u ∈ X ∧ Spec.mapMulEquiv u ∈ rationalPoints F k A ∧
      ∀ x ∈ H, u⁻¹ * x * u ∈ leviSubgroup k k c

/-- Definition 4 with the whole group as actor is the absolute definition. -/
theorem rational_top_iff (H : Subgroup (Points (Spec[k] GmA) (baseSpec k))) :
    IsRelativelyGCompletelyReducibleOver F (ClosedSubgroupScheme.top (Spec[k] GmA)) H ↔
      IsGCompletelyReducibleOver F H := by
  have he (c : Cocharacter k (Spec[k] GmA)) :
      (ClosedSubgroupScheme.top (Spec[k] GmA)).cocharacter k c = c :=
    Cocharacter.ext k (Category.comp_id c.hom)
  constructor
  · rintro h T ⟨c, hc⟩ hd hh
    obtain ⟨d, hp, hl, hh'⟩ := h T ⟨c, hc.trans (congrArg _ (he c)).symm⟩ hd hh
    exact ⟨_, ⟨_, hp, rfl⟩, hl, hh'⟩
  · rintro h T ⟨c, hc⟩ hd hh
    obtain ⟨_, ⟨d, hp, rfl⟩, hl, hh'⟩ := h T ⟨_, hc⟩ hd hh
    exact ⟨d, by rw [he]; exact hp, by rw [he]; exact hl, by rw [he]; exact hh'⟩

variable [IsAlgClosed k] [Algebra.FiniteType F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}

theorem defined_top (hG : IsReductive k (Spec[k] GmA)) :
    IsDefinedOver F ((ClosedSubgroupScheme.top (Spec[k] GmA)).pointsSubgroup (baseSpec k)) := by
  have := isReduced_of_isReductive hG
  rw [ClosedSubgroupScheme.top_pointsSubgroup, ← dynamicParabolic_trivial k GmA]
  exact (rationalIn_trivial (F := F) (K := ClosedSubgroupScheme.top (Spec[k] GmA))).1.parabolic

omit [Algebra.FiniteType F A] in
theorem cochar_mem_iff_eval (K : ClosedSubgroupScheme (Spec[k] GmA))
    (c : Cocharacter k (Spec[k] GmA)) :
    c.hom ∈ K.pointsSubgroup (Gm k) ↔
      ∀ t, cocharEval c t ∈ algPoints (A := GmA) (K.pointsSubgroup (baseSpec k)) := by
  have := infinite_units_of_infinite_field (k := k)
  rw [← K.exists_cocharacter_iff_hom_mem, K.exists_cocharacter_iff_unitSections]
  simp only [mapPoints_unitSection_cocharacter]
  rfl

theorem rational_actor_test (hG : IsReductive k (Spec[k] GmA))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (H : Subgroup (Pt GmA)) :
    IsRelativelyGCompletelyReducibleOver F K (H.map (Spec.mapMulEquiv (R := k) (S := GmA) (T := k)).toMonoidHom) ↔
      RationalConjugacyTest (A := A) (k := k) F (algPoints (A := GmA) (K.pointsSubgroup (baseSpec k))) H := by
  constructor
  · intro h c hr hc hp
    have hK : RationalIn F K c := ⟨hr, (cochar_mem_iff_eval K c).mpr hc⟩
    have hp' : H.map (Spec.mapMulEquiv (R := k) (S := GmA) (T := k)).toMonoidHom ≤ dynamicParabolic k GmA c := by
      rintro _ ⟨x, hx, rfl⟩
      exact (mem_dynamicParabolic_mapMulEquiv_iff k GmA c _).mpr (hp hx)
    obtain ⟨g, hg, hk, hu, hl⟩ := (h.criterion hG _ ⟨c, hK, rfl⟩ hp').exists_conjugator hG hK
    obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GmA) (T := k)).surjective g
    refine ⟨u, (mem_dynamicUnipotent_mapMulEquiv_iff k GmA c u).mp hu,
      hk, hg, fun x hx => ?_⟩
    rw [← mem_dynamicLevi_mapMulEquiv_iff k GmA c, map_mul, map_mul, map_inv]
    exact hl _ ⟨x, hx, rfl⟩
  · intro h
    apply RelativeCocharacterCriterionOver.descend hG hf
    rintro _ ⟨c, hc, rfl⟩ hp
    obtain ⟨u, hu, hk, hr, hl⟩ := h c hc.1 ((cochar_mem_iff_eval K c).mp hc.2) fun x hx =>
      (mem_dynamicParabolic_mapMulEquiv_iff k GmA c x).mp (hp ⟨x, hx, rfl⟩)
    apply hc.witness_of_conj hr hk (dynamicUnipotent_le_dynamicParabolic k GmA c
      ((mem_dynamicUnipotent_mapMulEquiv_iff k GmA c u).mpr hu))
    rintro _ ⟨x, hx, rfl⟩
    have Hx := (mem_dynamicLevi_mapMulEquiv_iff k GmA c _).mpr (hl x hx)
    rw [map_mul, map_mul, map_inv] at Hx
    exact Hx

theorem rational_absolute_test (hG : IsReductive k (Spec[k] GmA)) (H : Subgroup (Pt GmA)) :
    IsGCompletelyReducibleOver F (H.map (Spec.mapMulEquiv (R := k) (S := GmA) (T := k)).toMonoidHom) ↔
      RationalConjugacyTest (A := A) (k := k) F ⊤ H := by
  refine (rational_top_iff _).symm.trans ((rational_actor_test hG (defined_top hG) H).trans ?_)
  rw [ClosedSubgroupScheme.top_pointsSubgroup]
  rfl

end AlgebraicGeometry.GroupScheme
