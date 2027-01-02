import AlgGroups.Tori

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme
open scoped MonoidalCategory MonObj

namespace Examples

universe u
variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

section Connected
variable [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain A]

-- Find a maximal torus through a given semisimple point, then identify its centraliser.
theorem torusThrough (hG : IsReductive k (Spec[k] A)) (s : GPoints k A) (hs : IsSemisimplePoint s) :
    ∃ I : Ideal A, IsMaxTorusIdeal k A I ∧ KillsIdeal k A I s ∧ centraliserIdeal k A I = I := by
  obtain ⟨I, hT, hsI⟩ := hs.exists_isMaxTorusIdeal
  exact ⟨I, hT, hsI, hT.centraliserIdeal_eq hG⟩

-- Turn a commutation test into membership in the maximal torus.
theorem inTorus (hG : IsReductive k (Spec[k] A)) {I : Ideal A} (hT : IsMaxTorusIdeal k A I)
    (g : GPoints k A) (hc : ∀ t : GPoints k A, KillsIdeal k A I t → g * t = t * g) :
    KillsIdeal k A I g := by
  have := hT.isHopfIdeal
  have := hT.isDomain
  exact (centraliser_maximalTorus_kPoints_eq_self hG I hT g).mp hc

-- In the bundled presentation, conjugacy is equality of closed subgroups.
theorem conjugateTori {S T : AffineClosedSubgroup k A} (hS : S.IsMaximalTorus)
    (hT : T.IsMaximalTorus) : ∃ g : GPoints k A, S = T.conj g :=
  hS.exists_eq_conj hT

end Connected

end Examples
