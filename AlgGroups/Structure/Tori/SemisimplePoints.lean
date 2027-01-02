import AlgGroups.Structure.GIT.Luna

/-! # Semisimple points and maximal torus ideals

These lemmas package the torus hypotheses in `IsMaxTorusIdeal`.
-/

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A]

/-- Over an algebraically closed field, find a maximal torus through a semisimple point
of an integral affine group of finite type. The conclusion bundles maximality. -/
theorem IsSemisimplePoint.exists_isMaxTorusIdeal {s : GPoints k A} (hs : IsSemisimplePoint s) :
    ∃ I : Ideal A, IsMaxTorusIdeal k A I ∧ KillsIdeal k A I s := by
  obtain ⟨I, hI, hD, hT, hsI, hmax⟩ := exists_maximalTorus_mem_of_isSemisimple s hs
  exact ⟨I, (isMaxTorusIdeal_iff I).mpr ⟨hT, hmax⟩, hsI⟩

/-- The centraliser of a maximal torus in a connected reductive group is that torus. -/
theorem IsMaxTorusIdeal.centraliserIdeal_eq {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (hG : IsReductive k (Spec[k] A)) : centraliserIdeal k A I = I := by
  have := hT.isHopfIdeal
  have := hT.isDomain
  exact centraliserIdeal_maximalTorus_eq_self hG I hT

end AlgebraicGeometry.GroupScheme
