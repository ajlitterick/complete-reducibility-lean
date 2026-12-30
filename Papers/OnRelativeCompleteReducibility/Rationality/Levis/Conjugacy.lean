import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Criterion

/-! # Conjugation by a rational point of the acting subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}
  {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem IsRationalParabolic.conj (hp : IsRationalParabolic F K P)
    (hg : g ∈ rationalPoints F k A₀) (hk : g ∈ K.pointsSubgroup (baseSpec k)) :
    IsRationalParabolic F K (conjSubgroup g P) := by
  obtain ⟨a, ha, rfl⟩ := hp
  exact ⟨_, ha.conj hg hk, conjSubgroup_dynamicParabolic k (k ⊗[F] A₀) _ _⟩

theorem RationalWitness.conj (hp : RationalWitness F K P H)
    (hg : g ∈ rationalPoints F k A₀) (hk : g ∈ K.pointsSubgroup (baseSpec k)) :
    RationalWitness F K (conjSubgroup g P) (conjSubgroup g H) := by
  obtain ⟨a, ha, rfl, hl⟩ := hp
  exact ⟨_, ha.conj hg hk, conjSubgroup_dynamicParabolic k (k ⊗[F] A₀) _ _,
    (conjSubgroup_mono g hl).trans (conjSubgroup_dynamicLevi k (k ⊗[F] A₀) _ _).le⟩

theorem RelativeCocharacterCriterionOver.conj (h : RelativeCocharacterCriterionOver F K H)
    (hg : g ∈ rationalPoints F k A₀) (hk : g ∈ K.pointsSubgroup (baseSpec k)) :
    RelativeCocharacterCriterionOver F K (conjSubgroup g H) := by
  intro P hp hh
  have ht := conjSubgroup_mono g⁻¹ hh
  rw [conjSubgroup_inv_conjSubgroup] at ht
  have hw := (h _ (hp.conj (inv_mem hg) (inv_mem hk)) ht).conj hg hk
  rwa [conjSubgroup_conjSubgroup_inv] at hw

theorem rational_criterion_conj_iff
    (hg : g ∈ rationalPoints F k A₀) (hk : g ∈ K.pointsSubgroup (baseSpec k)) :
    RelativeCocharacterCriterionOver F K (conjSubgroup g H) ↔
      RelativeCocharacterCriterionOver F K H := by
  refine ⟨fun h => ?_, fun h => h.conj hg hk⟩
  have h' := h.conj (inv_mem hg) (inv_mem hk)
  rwa [conjSubgroup_inv_conjSubgroup] at h'

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem relativeCR_over_conj_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hg : g ∈ rationalPoints F k A₀) (hk : g ∈ K.pointsSubgroup (baseSpec k)) :
    IsRelativelyGCompletelyReducibleOver F K (conjSubgroup g H) ↔
      IsRelativelyGCompletelyReducibleOver F K H := by
  rw [remark_5_2 hG hf, remark_5_2 hG hf, rational_criterion_conj_iff hg hk]

end AlgebraicGeometry.GroupScheme
