import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Enlargement
import Papers.OnRelativeCompleteReducibility.Rationality.Descent.Ascent

/-! # Definition 5.1 and the rational cocharacter criterion

The complete reducibility equivalence requires neither connectedness
of G nor reductivity of K. For irreducibility we distinguish proper
parabolics from parabolics missing part of the identity component.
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

/-- If the enlargement has a rational witness for H, its defining
cocharacter can be moved into position without leaving P. -/
theorem RationalWitness.position (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hd : RationalIn F K d)
    (hm : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ P)
    (hu : dynamicUnipotent k (k ⊗[F] A₀) d ≤ P)
    (hw : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) H) :
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) e t) ∈ P) ∧
      dynamicParabolic k (k ⊗[F] A₀) e = dynamicParabolic k (k ⊗[F] A₀) d ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  obtain ⟨g, hg, hgK, hgu, hl⟩ := hw.exists_conjugator hG hd
  exact ⟨_, hd.conj hg hgK, cocharEval_conj_mem (hu hgu) hm,
    dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) d (dynamicUnipotent_le_dynamicParabolic _ _ _ hgu),
    fun x hx => (mem_dynamicLevi_conj_iff k (k ⊗[F] A₀) _ _ x).mpr (hl x hx)⟩

/-- Intersect with a rational Levi of the enlargement. The sum of
the defining ideals is radical because its defining cocharacter lands
in the original parabolic. -/
theorem RelativeCocharacterCriterionOver.descend (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (h : RelativeCocharacterCriterionOver F K H) :
    IsRelativelyGCompletelyReducibleOver F K H := by
  rintro _ ⟨a, rfl⟩ hp hh
  obtain ⟨d, hd, hm, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  obtain ⟨e, he, hm', heq, hl⟩ := (h _ ⟨d, hd, rfl⟩ (hh.trans hle)).position hG hd hm
    (hu.ge.trans (dynamicUnipotent_le_dynamicParabolic _ _ _))
  obtain ⟨b, rfl⟩ := he.lift
  have ha : IsRelativeRParabolic k (k ⊗[F] A₀) K (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)) := ⟨a, rfl⟩
  obtain ⟨z, hz, hcomm⟩ := ha.exists_cocharacter_in_levi_of_mem hm'
  have hle' := hz.ge.trans (hle.trans heq.ge)
  have hu' := (dynamicUnipotent_antitone hG hz.le).trans
    (hu.le.trans (dynamicUnipotent_antitone hG heq.le))
  have he' := inf_dynamicLevi_eq_of_unipotent_le hG hcomm.levi_symm hle' hu'
  rw [← hz] at he'
  exact ⟨z, hz, he' ▸ hp.inf_levi he.1 hm', (le_inf hh hl).trans he'.le⟩

/-- Remark 5.2, complete reducibility. H need not be defined over F. -/
theorem remark_5_2 (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ RelativeCocharacterCriterionOver F K H :=
  ⟨fun h => h.criterion hG, fun h => h.descend hG hK⟩

/-- Remark 5.2, irreducibility for connected G. -/
theorem remark_5_2_irreducible [ConnectedSpace (Spec ↧(k ⊗[F] A₀))] (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsRelativelyGIrreducibleOver F K H ↔ RelativeIrreducibleCriterionOver F K H := by
  have := isReduced_of_isReductive hG
  exact ⟨fun h => h.criterion,
    fun h P hp hd => h P ((isRationalParabolic_iff hG hK).mpr ⟨hp, hd⟩)⟩

/-- If the rational irreducibility test succeeds, any exceptional
F-defined relative parabolic containing H must contain G°. -/
theorem RelativeIrreducibleCriterionOver.component_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (h : RelativeIrreducibleCriterionOver F K H) (hP : IsRelativeRParabolic k (k ⊗[F] A₀) K P)
    (hp : IsDefinedOver F P) (hh : H ≤ P) :
    (identityComponent k (k ⊗[F] A₀)).pointsSubgroup (baseSpec k) ≤ P := by
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨d, hd, -, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  have he := parabolic_inf_identityComponent_eq_of_unipotent_le hG hle hu.le
  rw [h _ ⟨d, hd, rfl⟩ (hh.trans hle), top_inf_eq] at he
  exact he.ge.trans inf_le_left

end AlgebraicGeometry.GroupScheme
