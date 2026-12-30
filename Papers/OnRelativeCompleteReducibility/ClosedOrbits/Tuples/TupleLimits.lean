import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LimitOn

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

theorem tupleSubgroup_limit (hv : ∀ i, v i ∈ dynamicParabolic R A c) :
    tupleSubgroup (tupleLimit c v hv) = leviImage c (tupleSubgroup v) := by
  have hh := tupleSubgroup_le_iff.mpr hv
  let f := limitOn c hh
  have he : Set.range (tupleLimit c v hv) =
      f '' ((tupleSubgroup v).subtype ⁻¹' Set.range v) := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨v i, tuple_mem v i⟩, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨⟨x, hx⟩, ⟨i, hi⟩, rfl⟩
      change v i = x at hi
      subst x
      exact ⟨i, rfl⟩
  rw [tupleSubgroup, he, ← MonoidHom.map_closure]
  have htop : Subgroup.closure ((tupleSubgroup v).subtype ⁻¹' Set.range v) = ⊤ :=
    Subgroup.closure_preimage_eq_top _
  rw [htop, Subgroup.map_top]
  exact limitOn_range hh

end Limits

end AlgebraicGeometry.GroupScheme
