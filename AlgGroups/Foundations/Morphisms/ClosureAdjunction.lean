import AlgGroups.Foundations.IdentityComponent

/-! # The adjunction between closure and rational points -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {K : ClosedSubgroupScheme (Spec[k] A)}
    {H P Q R T : Subgroup (Points (Spec[k] A) (baseSpec k))}

theorem zariskiClosurePoints_le_iff :
    zariskiClosurePoints k A H ≤ K ↔ H ≤ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨I,hI,hl,hr⟩ := K.exists_ofHopfIdeal_equiv
  have he : (zariskiClosurePoints k A H ≤ K) ↔
      zariskiClosurePoints k A H ≤ ClosedSubgroupScheme.ofHopfIdeal k _ I :=
    ⟨fun h => h.trans hl,fun h => h.trans hr⟩
  have hp : K.pointsSubgroup (baseSpec k) =
      (ClosedSubgroupScheme.ofHopfIdeal k _ I).pointsSubgroup (baseSpec k) :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono hl _)
      (ClosedSubgroupScheme.pointsSubgroup_mono hr _)
  rw [he,hp,zariskiClosurePoints,zariskiClosure_le_ofHopfIdeal_iff]
  refine ⟨fun h g hg => ?_,fun h _ hg => h hg⟩
  obtain ⟨z,rfl⟩ := (affinePointsEquiv (R := k) (A := A) (T := k)).surjective g
  exact h z hg

theorem zariskiClosurePoints_gc (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    GaloisConnection (zariskiClosurePoints k A) (fun K => K.pointsSubgroup (baseSpec k)) :=
  fun _ _ => zariskiClosurePoints_le_iff

theorem zariskiClosurePoints_mono (h : H ≤ P) :
    zariskiClosurePoints k A H ≤ zariskiClosurePoints k A P :=
  (zariskiClosurePoints_gc k A).monotone_l h

end AlgebraicGeometry.GroupScheme
