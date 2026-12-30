import Papers.OnRelativeCompleteReducibility.ClosedOrbits.TupleZariski
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting
import Papers.OnRelativeCompleteReducibility.Parabolics.Restriction

/-! # Presenting a closed acting subgroup by an affine quotient -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}
  {B : Type u} [CommRing B] [HopfAlgebra k B]

namespace RelativeOrbit

/-- The two pieces of data an affine source supplies to the orbit
criterion. We record exactly the sets of points and cocharacters. -/
structure Presents (K : ClosedSubgroupScheme (Spec[k] A)) (φ : A →ₐc[k] B) : Prop where
  points : (kPointsPullHom (k := k) φ).range = rawGroup (K.pointsSubgroup (baseSpec k))
  cocharacters : Set.range (cocharPush φ) = Set.range (K.cocharacter k)

theorem presents_quotient (J : Ideal A) [J.IsHopfIdeal k]
    (hl : K ≤ ClosedSubgroupScheme.ofHopfIdeal k A J)
    (hr : ClosedSubgroupScheme.ofHopfIdeal k A J ≤ K) :
    Presents K (Bialgebra.Quotient.mkBialgHom (R := k) J) := by
  have he (T) : K.pointsSubgroup T = (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup T :=
    le_antisymm (ClosedSubgroupScheme.pointsSubgroup_mono hl _)
      (ClosedSubgroupScheme.pointsSubgroup_mono hr _)
  constructor
  · ext g
    rw [he]
    refine Iff.trans ?_ (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).symm
    exact ⟨by rintro ⟨x,rfl⟩; exact killsIdeal_kPointsPullHom_mk J x,
      fun h => exists_kPointsPullHom_mk_eq J h⟩
  · ext d
    change (∃ c : Cocharacter k (ClosedSubgroupScheme.ofHopfIdeal k A J).carrier,
      (ClosedSubgroupScheme.ofHopfIdeal k A J).cocharacter k c = d) ↔ ∃ c, K.cocharacter k c = d
    rw [ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,
      ClosedSubgroupScheme.exists_cocharacter_iff_hom_mem,he]

theorem Presents.limits {φ : A →ₐc[k] B} (hp : Presents K φ) :
    AllLimits φ (raw v) ↔ TupleLimitsInOrbit K v := by
  constructor
  · intro h c w hl
    obtain ⟨d,hd⟩ := hp.cocharacters.ge (Set.mem_range_self c)
    rw [← hd] at hl
    have hP : ∀ i, raw v i ∈ parSubgroup k k (cocharPush φ d) := by
      obtain ⟨hv,_⟩ := hasTupleLimit_iff.mp hl
      intro i
      apply (mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp
      exact (show pointEquiv k A (raw v i) = v i from congrFun (raw_apply v) i).symm ▸ hv i
    have he := limit_points _ hP
    rw [raw_apply] at he
    rw [hl.unique he,← raw_orbit,raw_comp,← hp.points]
    exact h d hP
  · intro h d hd
    obtain ⟨c,hc⟩ := hp.cocharacters.le (Set.mem_range_self d)
    have he := limit_points _ hd
    rw [raw_apply] at he
    apply (orbit_iff_points hp.points).mpr
    rw [raw_apply]
    exact h c _ (by rwa [hc])

end RelativeOrbit

end AlgebraicGeometry.GroupScheme
