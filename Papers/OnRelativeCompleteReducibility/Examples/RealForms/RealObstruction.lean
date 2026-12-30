import Papers.OnRelativeCompleteReducibility.Examples.RealForms.RealMonomialWeights
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.FullLevi

/-! # Disconnected irreducibility over the reals

All real cocharacters of this group are central. Nevertheless the
diagonal torus in the complex basis is a proper real-defined
R-parabolic. The acting subgroup is the whole reductive group.
-/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj TensorProduct ComplexConjugate

namespace AlgebraicGeometry.GroupScheme.RealForm.Monomial

open CyclicOpposition

variable {R : Type} [CommRing R] [HopfAlgebra ℝ R]
  {e : (ℂ ⊗[ℝ] R) ≃ₐc[ℂ] D}

/-- The proper real-defined parabolic. -/
theorem proper_defined (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    ∃ P : Subgroup (Points (Spec[ℂ] (ℂ ⊗[ℝ] R)) (baseSpec ℂ)), IsRParabolic ℂ (ℂ ⊗[ℝ] R) P ∧ IsDefinedOver ℝ P ∧ P ≠ ⊤ := by
  let c := cocharPush e.toBialgHom split
  have hp : IsRParabolic ℂ (ℂ ⊗[ℝ] R) (dynamicParabolic ℂ (ℂ ⊗[ℝ] R) c) := ⟨c, rfl⟩
  refine ⟨_, hp, defined_parabolic_of_stable ht hp ?_, ?_⟩
  · intro x hx
    exact (identify_mem_parabolic e split _).mpr
      (split_stable x ((identify_mem_parabolic e split _).mp hx))
  · intro h
    apply split_ne_top
    apply top_unique
    intro y _
    obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := ℂ) (S := D) (T := ℂ)).surjective y
    exact (identify_mem_parabolic e split x).mp (h.ge (Subgroup.mem_top _))

/-- Even with all real cocharacters available, only the whole group
can be tested. -/
theorem rational_top (ht : ∀ x, Paired e.toBialgHom x (twist x))
    {c : Cocharacter ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R))} (hc : RationalCochar ℝ c) :
    dynamicParabolic ℂ (ℂ ⊗[ℝ] R) c = ⊤ := by
  obtain ⟨d, rfl⟩ := exists_push e c
  have hd := parabolic_eq_top_of_fixed d fun _ h => fixed_eval ht hc h
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := identify_surjective e y
  rw [identify_mem_parabolic, hd]
  exact Subgroup.mem_top _

noncomputable abbrev wholeGroup (R : Type) [CommRing R] [HopfAlgebra ℝ R] :=
  ClosedSubgroupScheme.top (Spec[ℂ] (ℂ ⊗[ℝ] R))

variable [Algebra.FiniteType ℝ R]

set_option maxHeartbeats 500000 in
theorem obstruction (ht : ∀ x, Paired e.toBialgHom x (twist x)) :
    IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) ∧ (wholeGroup R).IsReductive ℂ ∧
    IsDefinedOver ℝ ((wholeGroup R).pointsSubgroup (baseSpec ℂ)) ∧
    ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) ∧
    RelativeIrreducibleCriterionOver ℝ (wholeGroup R) ⊥ ∧
    ¬ IsRelativelyGIrreducibleOver ℝ (wholeGroup R) ⊥ ∧
    IsRelativelyGCompletelyReducibleOver ℝ (wholeGroup R) ⊥ ∧
    ∃ c₀ : Cocharacter ℝ (Spec[ℝ] R), (cocharExt ℂ c₀).hom ∈ (wholeGroup R).pointsSubgroup (Gm ℂ) ∧
      dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharExt ℂ c₀) = ⊤ ∧
      IsMinimalRationalLevi ℝ (wholeGroup R) ⊥ (dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharExt ℂ c₀)) ∧
      ¬ IsRelativelyIrreducibleInLeviOver ℝ (wholeGroup R) ⊥ c₀ := by
  have hG := reductive_model e (show IsReductive ℂ (Spec[ℂ] D) from cyclic_isReductive)
  have := isReduced_of_isReductive hG
  have hK : IsDefinedOver ℝ ((wholeGroup R).pointsSubgroup (baseSpec ℂ)) := by
    rw [wholeGroup, ClosedSubgroupScheme.top_pointsSubgroup]
    exact definedOver_top
  have hi : RelativeIrreducibleCriterionOver ℝ (wholeGroup R) ⊥ := by
    rintro _ ⟨_, hc, rfl⟩ _
    exact rational_top ht hc.1
  obtain ⟨P, hp, hf, hn⟩ := proper_defined ht
  have hni : ¬ IsRelativelyGIrreducibleOver ℝ (wholeGroup R) ⊥ :=
    fun h => hn (h P (isRelativeRParabolic_top_iff.mpr hp) hf bot_le)
  have hl (d : Cocharacter ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R))) (hd : RationalIn ℝ (wholeGroup R) d) : dynamicLevi ℂ (ℂ ⊗[ℝ] R) d = ⊤ :=
    dynamicLevi_eq_top_of_dynamicParabolic_eq_top hG d (rational_top ht hd.1)
  refine ⟨hG, hG, hK, fun h => hni ((remark_5_2_irreducible hG hK).mpr hi),
    hi, hni, (remark_5_2 hG hK).mpr (fun _ hp _ => hp.witness_bot), ?_⟩
  have ht' : RationalIn ℝ (wholeGroup R) (trivialCocharacter ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R))) := rationalIn_trivial
  obtain ⟨c₀, he⟩ := ht'.1
  rw [← he] at ht'
  refine ⟨c₀, ht'.2, hl _ ht', ⟨⟨⟨_, ht', rfl⟩, bot_le⟩, ?_⟩,
    fun h => hni (h.of_top (hl _ ht'))⟩
  rintro _ ⟨⟨d, hd, rfl⟩, _⟩ _
  rw [hl d hd]
  exact le_top

/-- A counterexample to the unrestricted irreducibility assertion
in Remark 5.2 and to Proposition 5.5(ii) with disconnected ambient
group. The acting subgroup is G and H is trivial. -/
theorem disconnected_irreducibility_counterexample :
    ∃ (R : Type) (_ : CommRing R) (_ : HopfAlgebra ℝ R) (_ : Algebra.FiniteType ℝ R),
    IsReductive ℂ (Spec[ℂ] (ℂ ⊗[ℝ] R)) ∧ (wholeGroup R).IsReductive ℂ ∧
    IsDefinedOver ℝ ((wholeGroup R).pointsSubgroup (baseSpec ℂ)) ∧
    ¬ ConnectedSpace (Spec ↧(ℂ ⊗[ℝ] R)) ∧
    RelativeIrreducibleCriterionOver ℝ (wholeGroup R) ⊥ ∧
    ¬ IsRelativelyGIrreducibleOver ℝ (wholeGroup R) ⊥ ∧
    IsRelativelyGCompletelyReducibleOver ℝ (wholeGroup R) ⊥ ∧
    ∃ c₀ : Cocharacter ℝ (Spec[ℝ] R), (cocharExt ℂ c₀).hom ∈ (wholeGroup R).pointsSubgroup (Gm ℂ) ∧
      dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharExt ℂ c₀) = ⊤ ∧
      IsMinimalRationalLevi ℝ (wholeGroup R) ⊥ (dynamicLevi ℂ (ℂ ⊗[ℝ] R) (cocharExt ℂ c₀)) ∧
      ¬ IsRelativelyIrreducibleInLeviOver ℝ (wholeGroup R) ⊥ c₀ := by
  obtain ⟨R, hR, hH, hf, e, ht⟩ := model
  exact ⟨R, hR, hH, hf, obstruction ht⟩

end AlgebraicGeometry.GroupScheme.RealForm.Monomial
