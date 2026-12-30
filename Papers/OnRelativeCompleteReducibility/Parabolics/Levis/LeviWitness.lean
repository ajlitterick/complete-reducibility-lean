import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.TorusLevi

/-! # A local test for an allowed Levi witness -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section

variable {k A : Type u} [CommRing k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P L : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A point subgroup between H and an allowed P can certify a Levi
witness at P even when H fails the global test. -/
theorem IsRelativeRParabolic.witness_of_le (hp : IsRelativeRParabolic k A K P)
    (hl : IsRelativelyGCompletelyReducible k A K L) (hh : H ≤ L) (hle : L ≤ P) :
    HasRelativeLeviContaining k A K P H := by
  obtain ⟨c, rfl⟩ := hp
  obtain ⟨d, hd, h⟩ := hl c hle
  exact ⟨d, hd, hh.trans h⟩

end

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A prescribed allowed parabolic admits an allowed Levi over H iff
it contains a minimal allowed Levi over H. -/
theorem IsRelativeRParabolic.witness_iff_minimalLevi (hG : IsReductive k (Spec[k] A))
    (hp : IsRelativeRParabolic k A K P) :
    HasRelativeLeviContaining k A K P H ↔ ∃ L, IsMinimalRelativeLevi k A K H L ∧ L ≤ P := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  constructor
  · rintro ⟨c, rfl, hh⟩
    obtain ⟨M, hm, hle⟩ := (show IsRelativeRLevi k A K _ from ⟨c, rfl⟩).exists_minimal hh
    exact ⟨M, hm, hle.trans (dynamicLevi_le_dynamicParabolic _ _ _)⟩
  · rintro ⟨M, ⟨⟨⟨c, rfl⟩, hh⟩, -⟩, hle⟩
    exact hp.witness_of_le (isRelativelyGCompletelyReducible_dynamicLevi_of_reductive c
      (isReductive_dynamicLevi_of_isReductive hG _)) hh hle

theorem IsRelativeRParabolic.witness_iff_centralizer [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hp : IsRelativeRParabolic k A K P) :
    HasRelativeLeviContaining k A K P H ↔
      ∃ S, IsMaxTorusOf k A (K.centralizerOfPoints H) S ∧ Subgroup.centralizer (S : Set _) ≤ P := by
  rw [hp.witness_iff_minimalLevi hG]
  constructor
  · rintro ⟨L, hl, hle⟩
    obtain ⟨S, hs, rfl⟩ := isMinimalRelativeLevi_iff_centralizer_maxTorus.mp hl
    exact ⟨S, hs, hle⟩
  · rintro ⟨S, hs, hle⟩
    exact ⟨_, isMinimalRelativeLevi_iff_centralizer_maxTorus.mpr ⟨S, hs, rfl⟩, hle⟩

end AlgebraicGeometry.GroupScheme
