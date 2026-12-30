import Papers.OnRelativeCompleteReducibility.ClosedOrbits.OrbitPresentation

/-! # Relative complete reducibility and closed orbits

The cited Theorem 1.1 in On relative complete reducibility.
The entries lie in the ambient group, the conjugators lie in K. -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}

open RelativeOrbit

variable [IsAlgClosed k]

theorem zariskiClosedTupleOrbit_iff_limits [Algebra.FiniteType k A]
    (hK : K.IsReductive k) :
    IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) v ↔ TupleLimitsInOrbit K v := by
  obtain ⟨J,hJ,hl,hr⟩ := K.exists_ofHopfIdeal_equiv
  have hp := presents_quotient J hl hr
  have hB := isReductive_quotient_of_le_of_le K hK J hl hr
  rw [zariskiClosedTupleOrbit_iff,← hp.points,closed_iff_allLimits _ hB,hp.limits]

variable (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)

include hG hK

theorem relativeCR_iff_zariskiClosedTupleOrbit :
    IsRelativelyGCompletelyReducible k A K (tupleSubgroup v) ↔
      IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) v := by
  have := finiteType_of_isReductive hG
  rw [relativeCR_iff_tuple_limits hG hK,zariskiClosedTupleOrbit_iff_limits hK]

/-- The tuple need only detect incidence with the allowed parabolics. -/
theorem relativeCR_iff_closed_of_same_relative_parabolics
    (same : ∀ P, IsRelativeRParabolic k A K P → (tupleSubgroup v ≤ P ↔ H ≤ P)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) v :=
  (relative_iff_of_same_relative_parabolics same).1.symm.trans
    (relativeCR_iff_zariskiClosedTupleOrbit hG hK)

/-- The generic-tuple test. A generic tuple may have arbitrary
cardinality and need not lie in H. -/
theorem IsGenericTuple.relativeCR_iff_closed (hv : IsGenericTuple k A H v) :
    IsRelativelyGCompletelyReducible k A K H ↔
      IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) v :=
  relativeCR_iff_closed_of_same_relative_parabolics hG hK (by
    rintro P ⟨c,rfl⟩
    exact hv.same_parabolics _)

/-- Each tuple admits a single cocharacter limit with a closed
K-orbit. No chain of degenerations is needed. -/
theorem exists_closed_relative_limit (v : I → Points (Spec[k] A) (baseSpec k)) :
    ∃ c : Cocharacter k K.carrier, ∃ w,
      HasTupleLimit (K.cocharacter k c) v w ∧
      IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) w := by
  obtain ⟨c,w,_,hl,h⟩ := exists_relative_tuple_semisimplification hG hK v
  exact ⟨c,w,hl,(relativeCR_iff_zariskiClosedTupleOrbit hG hK).mp h⟩

omit hK in
/-- Simultaneous detection for all reductive acting subgroups, by a
tuple of distinct elements of H independent of the acting subgroup. -/
theorem exists_uniform_relative_orbit_test (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ (m : ℕ) (v : Fin m → Points (Spec[k] A) (baseSpec k)), Function.Injective v ∧
      (∀ i, v i ∈ H) ∧ IsGenericTuple k A H v ∧
      ∀ K : ClosedSubgroupScheme (Spec[k] A), K.IsReductive k →
        (IsRelativelyGCompletelyReducible k A K H ↔
          IsZariskiClosedTupleOrbit (K.pointsSubgroup (baseSpec k)) v) := by
  have := finiteType_of_isReductive hG
  obtain ⟨m,v,hv,hh,hg⟩ := exists_genericTuple H
  exact ⟨m,v,hv,hh,hg,fun K hK => hg.relativeCR_iff_closed hG hK⟩

end AlgebraicGeometry.GroupScheme
