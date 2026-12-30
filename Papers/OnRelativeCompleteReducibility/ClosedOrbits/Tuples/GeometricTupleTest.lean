import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.GeometricLeviImage
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.TupleCurves

/-! # Relative complete reducibility from a single tuple limit -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}

/-- The orbit condition at the given tuple, expressed by genuine
extensions to the affine line. -/
def TupleLimitsInOrbit (K : ClosedSubgroupScheme (Spec[k] A))
    (v : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  ∀ c : Cocharacter k K.carrier, ∀ w, HasTupleLimit (K.cocharacter k c) v w →
    w ∈ tupleOrbit (K.pointsSubgroup (baseSpec k)) v

variable [IsAlgClosed k]

theorem IsRelativelyGCompletelyReducible.tuple_limit (hG : IsReductive k (Spec[k] A))
    (h : IsRelativelyGCompletelyReducible k A K (tupleSubgroup v))
    (hl : HasTupleLimit (K.cocharacter k c) v w) :
    w ∈ tupleOrbit (K.pointsSubgroup (baseSpec k) ⊓
      dynamicUnipotent k A (K.cocharacter k c)) v := by
  obtain ⟨hv,rfl⟩ := hasTupleLimit_iff.mp hl
  obtain ⟨g,hg,hu,he⟩ := h.limit_conjugate hG c (tupleSubgroup_le_iff.mpr hv)
  exact ⟨g,⟨hg,hu⟩,fun i => he _ (tuple_mem v i)⟩

theorem IsRelativelyGCompletelyReducible.limits_in_orbit (hG : IsReductive k (Spec[k] A))
    (h : IsRelativelyGCompletelyReducible k A K (tupleSubgroup v)) : TupleLimitsInOrbit K v := by
  intro c w hl
  obtain ⟨g,hg,he⟩ := h.tuple_limit hG hl
  exact ⟨g,hg.1,he⟩

variable (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)

include hG hK

theorem relativeCR_iff_one_tuple_limit
    (hm : IsMinimalRelativeOvergroup k A K (tupleSubgroup v)
      (dynamicParabolic k A (K.cocharacter k c)))
    (hl : HasTupleLimit (K.cocharacter k c) v w) :
    IsRelativelyGCompletelyReducible k A K (tupleSubgroup v) ↔
      w ∈ tupleOrbit (K.pointsSubgroup (baseSpec k)) v := by
  refine ⟨fun h => h.limits_in_orbit hG c w hl,?_⟩
  rintro ⟨g,hg,he⟩
  exact (relativeCR_iff_conjugate_minimal_image hG hK hm).mpr
    ⟨g,hg,hl.image.symm.trans (tupleSubgroup_conj he)⟩

theorem relativeCR_iff_tuple_limits :
    IsRelativelyGCompletelyReducible k A K (tupleSubgroup v) ↔ TupleLimitsInOrbit K v := by
  refine ⟨fun h => h.limits_in_orbit hG,fun h => ?_⟩
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c,hm⟩ := exists_minimal_relative_cocharacter K (tupleSubgroup v)
  obtain ⟨w,hl⟩ := exists_tupleLimit_iff.mpr hm.prop.2
  exact (relativeCR_iff_one_tuple_limit hG hK hm hl).mpr (h c w hl)

/-- Every tuple admits a single limiting degeneration whose
generated subgroup is relatively completely reducible. -/
theorem exists_relative_tuple_semisimplification (v : I → Points (Spec[k] A) (baseSpec k)) :
    ∃ c : Cocharacter k K.carrier, ∃ w,
      IsMinimalRelativeOvergroup k A K (tupleSubgroup v) (dynamicParabolic k A (K.cocharacter k c)) ∧
      HasTupleLimit (K.cocharacter k c) v w ∧
      IsRelativelyGCompletelyReducible k A K (tupleSubgroup w) := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨c,hm⟩ := exists_minimal_relative_cocharacter K (tupleSubgroup v)
  obtain ⟨w,hl⟩ := exists_tupleLimit_iff.mpr hm.prop.2
  refine ⟨c,w,hm,hl,?_⟩
  rw [hl.image]
  exact hm.image_CR hG hK

end AlgebraicGeometry.GroupScheme
