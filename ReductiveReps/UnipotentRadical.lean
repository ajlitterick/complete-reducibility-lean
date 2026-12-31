import AlgGroups.Structure.Kempf.RationalComodule
import ReductiveReps.ReductiveModule

/-! # A semisimple rational module kills the unipotent radical -/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
    [Algebra.FiniteType k A] [IsDomain A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

/-- No faithfulness is needed to annihilate the unipotent radical. -/
theorem IsRational.radical_le_ker {W : Type*} [AddCommGroup W] [Module k W]
    [FiniteDimensional k W] {ρ : Representation k (Pt A) W}
    (hρ : IsRational ρ) (hs : ρ.IsSemisimpleRepresentation) :
    unipotentRadicalPoints k A ≤ ρ.ker := by
  obtain ⟨M,hM⟩ := exists_comodule_of_isRational hρ (Module.finBasis k W)
  have he : M.rep = ρ := MonoidHom.ext hM
  rw [← he] at hs ⊢
  exact fun _ hx => MonoidHom.mem_ker.mpr (M.rep_eq_one_of_mem_unipotentRadicalPoints hs hx)

end AlgebraicGeometry.GroupScheme
