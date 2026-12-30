import AlgGroups.Structure.Dynamic.CellFactorOpen

/-! # Detecting points of an integral cell by nonvanishing -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  {K J : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q M S : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c d : Cocharacter k (Spec[k] A)}

variable [Algebra.FiniteType k A] [IsDomain A]

theorem exists_cell_basicOpen (c : Cocharacter k (Spec[k] A)) {b : A} (hb : b ≠ 0) :
    ∃ u ∈ dynamicUnipotent k A c.neg, ∃ p ∈ dynamicParabolic k A c,
      (u * p).left (⊥ : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen b := by
  by_contra hn
  refine hb (eq_zero_of_forall_cell c ?_)
  intro u p hu hp
  by_contra he
  apply hn
  refine ⟨Spec.mapMulEquiv u,(killsIdeal_unipotent_iff_mem _ _).mp hu,
    Spec.mapMulEquiv p,(killsIdeal_parabolic_iff_mem _ _).mp hp,?_⟩
  rw [← map_mul]
  exact (mapMulEquiv_mem_basicOpen_iff _ _).mpr he

end AlgebraicGeometry.GroupScheme
