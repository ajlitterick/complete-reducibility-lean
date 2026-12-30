import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.TupleLimits

/-! # Limits of simultaneous conjugation via affine-line extensions -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}
variable {I : Type*} {v w z : I → Points (Spec[R] A) (baseSpec R)}

/-- A family of orbit maps extending across zero, with prescribed
value there. For finite I this describes the limit in the product G^I. -/
def HasTupleLimit (c : Cocharacter R (Spec[R] A))
    (v w : I → Points (Spec[R] A) (baseSpec R)) : Prop :=
  ∃ f : I → Points (Spec[R] A) (A1Scheme R), ∀ i,
    gmToA1PointsHom R A (f i) = conjOrbitHom R A c (v i) ∧ a1ZeroPointsHom R A (f i) = w i

theorem hasTupleLimit_iff :
    HasTupleLimit c v w ↔ ∃ hv : ∀ i, v i ∈ dynamicParabolic R A c, tupleLimit c v hv = w := by
  constructor
  · rintro ⟨f, hf⟩
    have hv (i : I) : v i ∈ dynamicParabolic R A c := ⟨f i, (hf i).1⟩
    exact ⟨hv, funext fun i => (limitMap_eq_of_lift R A c ⟨_, hv i⟩ _ (hf i).1).trans (hf i).2⟩
  · rintro ⟨hv, rfl⟩
    exact ⟨fun i => (hv i).choose, fun i => ⟨(hv i).choose_spec, rfl⟩⟩

theorem hasTupleLimit (hv : ∀ i, v i ∈ dynamicParabolic R A c) :
    HasTupleLimit c v (tupleLimit c v hv) :=
  hasTupleLimit_iff.mpr ⟨hv, rfl⟩

theorem HasTupleLimit.unique (h : HasTupleLimit c v w) (h' : HasTupleLimit c v z) : w = z := by
  obtain ⟨hv, rfl⟩ := hasTupleLimit_iff.mp h
  exact (hasTupleLimit_iff.mp h').choose_spec

theorem exists_tupleLimit_iff :
    (∃ w, HasTupleLimit c v w) ↔ tupleSubgroup v ≤ dynamicParabolic R A c := by
  rw [tupleSubgroup_le_iff]
  exact ⟨fun ⟨_, h⟩ => (hasTupleLimit_iff.mp h).choose, fun h => ⟨_, hasTupleLimit h⟩⟩

theorem HasTupleLimit.image (h : HasTupleLimit c v w) :
    tupleSubgroup w = leviImage c (tupleSubgroup v) := by
  obtain ⟨hv, rfl⟩ := hasTupleLimit_iff.mp h
  exact tupleSubgroup_limit hv

end AlgebraicGeometry.GroupScheme
