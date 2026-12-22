import AlgGroups
import CompleteReducibility
/-! Temporary: compile claims made in the audit. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AuditCheck
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

-- the cited covering theorem is proved
theorem borelCover [IsDomain A] : MalleTestermanBorelCover k A := fun I_B hB g => by
  obtain ⟨h, hh⟩ := exists_conj_mem_borel I_B hB g
  exact ⟨h⁻¹, by rwa [inv_inv]⟩

-- Mathlib's instance is found
example (I : Ideal A) : Algebra.FiniteType k (A ⧸ I) := inferInstance
example (I : Ideal A) (J : Ideal (A ⧸ I)) : Algebra.FiniteType k ((A ⧸ I) ⧸ J) := inferInstance

-- IsLinearlyReductive's conditions are those of Comodule
example {V : Type u} [AddCommGroup V] [Module k V] (ρ : Comodule k A V) : RationalModule.IsCoaction ρ.coact :=
  ⟨ρ.coassoc, ρ.counit⟩

-- the short name for closed subgroups is ambiguous when Mathlib's is in scope
#check @AlgebraicGeometry.GroupScheme.ClosedSubgroup
#check @_root_.ClosedSubgroup

-- 1 and composites count as good characteristics
example {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y) [P.IsReduced] :
    True := trivial
end AuditCheck
#print axioms AuditCheck.borelCover
