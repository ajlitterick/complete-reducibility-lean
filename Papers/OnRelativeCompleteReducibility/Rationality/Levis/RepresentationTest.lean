import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Theorems
import Papers.OnRelativeCompleteReducibility.Rationality.Reconstruction

/-! # Rational representatives suffice for the minimal flag argument -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

variable (F K) in
/-- Every defined relative parabolic has a representative in K over F. -/
def HasRationalRepresentatives : Prop :=
  ∀ P, IsDefinedParabolic F K P → IsRationalParabolic F K P

theorem hasRationalRepresentatives_of_defined [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    HasRationalRepresentatives F K := fun _ hp => (isRationalParabolic_iff hG hf).mpr hp

theorem HasRationalRepresentatives.criterion (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hr : HasRationalRepresentatives F K) :
    IsRelativelyGCompletelyReducibleOver F K H ↔ RelativeCocharacterCriterionOver F K H := by
  have := isReduced_of_isReductive hG
  refine ⟨fun h => h.criterion hG,fun h P hp hd hh => ?_⟩
  obtain ⟨c,hc,he,hl⟩ := h P (hr P ⟨hp,hd⟩) hh
  obtain ⟨a,rfl⟩ := hc.lift
  exact ⟨a,he,hc.1.levi,hl⟩

/-- In a connected ambient group the signed tests at maximal
defined parabolics suffice under the representative hypothesis.
There is no reductivity hypothesis on K. -/
theorem HasRationalRepresentatives.maximal [ConnectedSpace (Spec ↧(k ⊗[F] A₀))]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hr : HasRationalRepresentatives F K) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∀ P, IsMaximalDefinedParabolic F K P → H ≤ P →
        ∃ Q, IsMaximalDefinedParabolic F K Q ∧ DefinedPartner F K P Q ∧ H ≤ Q := by
  have := isReduced_of_isReductive hG
  constructor
  · intro h P hp hh
    obtain ⟨Q,hq,ht⟩ := (definedWitness_iff_exists_partner hG hp.prop.1.2 hh).mp
      (h P hp.prop.1.1 hp.prop.1.2 hh)
    exact ⟨Q,hq.maximal hG hp,hq,ht⟩
  · intro h
    have he : IsDefinedParabolic F K = IsRationalParabolic F K :=
      funext fun P => propext ⟨hr _,fun hp => ⟨hp.geometric,hp.defined⟩⟩
    have hm : IsMaximalDefinedParabolic F K = IsMaximalRationalParabolic F K := by
      unfold IsMaximalDefinedParabolic IsMaximalRationalParabolic
      rw [he]
    rw [hr.criterion hG,rational_criterion_iff_nonLevi hG,isMaximalRationalNonLevi_eq hG,← hm]
    intro P hp hh
    obtain ⟨Q,_,hq,ht⟩ := h P hp hh
    exact ⟨Q,hq.1.descend hG (hr _ hp.prop.1) hq.2.2,ht⟩

end AlgebraicGeometry.GroupScheme
