import AlgGroups.Structure.Dynamic.RParabolic

/-! # Simultaneous conjugation and tuple limits

The index set need not be finite. For a finite tuple these are the
coordinatewise limits for the conjugation action on the product.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {I : Type*}

section Groups

variable {G : Type*} [Group G] {v w : I → G} {S : Subgroup G}

def tupleSubgroup (v : I → G) : Subgroup G := Subgroup.closure (Set.range v)

theorem tuple_mem (v : I → G) (i : I) : v i ∈ tupleSubgroup v :=
  Subgroup.subset_closure (Set.mem_range_self i)

theorem tupleSubgroup_le_iff : tupleSubgroup v ≤ S ↔ ∀ i, v i ∈ S := by
  rw [tupleSubgroup, Subgroup.closure_le, Set.range_subset_iff]
  rfl

/-- Simultaneous, with the same conjugator for every coordinate. -/
def tupleOrbit (S : Subgroup G) (v : I → G) : Set (I → G) :=
  {w | ∃ g ∈ S, ∀ i, w i = g * v i * g⁻¹}

theorem mem_tupleOrbit (S : Subgroup G) (v : I → G) : v ∈ tupleOrbit S v :=
  ⟨1, S.one_mem, fun _ => by simp⟩

theorem tupleOrbit_trans {z : I → G} (h : w ∈ tupleOrbit S v) (h' : z ∈ tupleOrbit S w) :
    z ∈ tupleOrbit S v := by
  obtain ⟨g, hg, he⟩ := h
  obtain ⟨a, ha, hf⟩ := h'
  exact ⟨a * g, S.mul_mem ha hg, fun i => by rw [hf, he, mul_inv_rev]; simp only [mul_assoc]⟩

theorem tupleSubgroup_conj {g : G} (h : ∀ i, w i = g * v i * g⁻¹) :
    tupleSubgroup w = conjSubgroup g (tupleSubgroup v) := by
  have he : w = (MulAut.conj g).toMonoidHom ∘ v := funext h
  rw [he, tupleSubgroup, tupleSubgroup, conjSubgroup, MonoidHom.map_closure, Set.range_comp]

end Groups

section Limits

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}
  {v : I → Points (Spec[R] A) (baseSpec R)}

/-- The tuple of limits when all the orbit curves extend to zero. -/
noncomputable def tupleLimit (c : Cocharacter R (Spec[R] A))
    (v : I → Points (Spec[R] A) (baseSpec R)) (hv : ∀ i, v i ∈ dynamicParabolic R A c) :
    I → Points (Spec[R] A) (baseSpec R) :=
  fun i => limitMap R A c ⟨v i, hv i⟩

end Limits

section Curves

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

end Curves

end AlgebraicGeometry.GroupScheme
