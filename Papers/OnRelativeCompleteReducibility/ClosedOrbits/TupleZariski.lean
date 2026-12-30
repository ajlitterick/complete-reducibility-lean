import Papers.OnRelativeCompleteReducibility.ClosedOrbits.HilbertMumford
import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.GeometricTupleTest

/-! # Zariski orbit closures on scheme points -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}
  {a b : I → WithConv (A →ₐ[k] k)}

open DisconnectedKempf

namespace RelativeOrbit

noncomputable abbrev pointEquiv (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A] :
    WithConv (A →ₐ[k] k) ≃* Points (Spec[k] A) (baseSpec k) :=
  Spec.mapMulEquiv


noncomputable abbrev raw (v : I → Points (Spec[k] A) (baseSpec k)) :=
  (pointEquiv k A).symm ∘ v

noncomputable abbrev rawGroup (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :=
  H.comap (pointEquiv k A).toMonoidHom

lemma orbit_iff_points {S : Subgroup (WithConv (A →ₐ[k] k))}
    (hs : S = rawGroup H) :
    (∃ g ∈ S, b = conjTuples I g a) ↔
      pointEquiv k A ∘ b ∈ tupleOrbit H (pointEquiv k A ∘ a) := by
  subst S
  constructor
  · rintro ⟨g,hg,rfl⟩
    refine ⟨pointEquiv k A g,hg,fun i => ?_⟩
    simp only [Function.comp_apply,conjTuples_apply,map_mul,map_inv]
  · rintro ⟨g,hg,he⟩
    obtain ⟨g,rfl⟩ := (pointEquiv k A).surjective g
    refine ⟨g,hg,funext fun i => (pointEquiv k A).injective ?_⟩
    simpa only [Function.comp_apply,conjTuples_apply,map_mul,map_inv] using he i

lemma raw_apply (v : I → Points (Spec[k] A) (baseSpec k)) :
    pointEquiv k A ∘ raw v = v := funext fun _ => MulEquiv.apply_symm_apply _ _

lemma raw_comp (a : I → WithConv (A →ₐ[k] k)) :
    raw (pointEquiv k A ∘ a) = a := funext fun _ => MulEquiv.symm_apply_apply _ _

lemma raw_orbit :
    (∃ g ∈ rawGroup H, raw w = conjTuples I g (raw v)) ↔ w ∈ tupleOrbit H v := by
  rw [orbit_iff_points rfl,raw_apply,raw_apply]

lemma limit_points (d : Cocharacter k (Spec[k] A))
    (h : ∀ i, a i ∈ parSubgroup k k d) :
    HasTupleLimit d (pointEquiv k A ∘ a)
      (pointEquiv k A ∘ (fun i => limitMapPoints d ⟨a i,h i⟩)) := by
  refine hasTupleLimit_iff.mpr
    ⟨fun i => (mem_dynamicParabolic_mapMulEquiv_iff k A d _).mpr (h i),?_⟩
  exact funext fun i => (mapMulEquiv_limitMapPoints d ⟨a i,h i⟩).symm

end RelativeOrbit

open RelativeOrbit

/-- Orbit closure for simultaneous conjugation, computed with
regular functions in the ambient tuple coordinates. -/
def InTupleOrbitClosure (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (v w : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  InClosure (rawGroup H) (raw v) (raw w)

/-- The orbit equals its Zariski closure on points. -/
def IsZariskiClosedTupleOrbit (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (v : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  ∀ w, InTupleOrbitClosure H v w → w ∈ tupleOrbit H v

theorem tupleOrbitClosure_of_mem (hw : w ∈ tupleOrbit H v) : InTupleOrbitClosure H v w := by
  obtain ⟨g,hg,he⟩ := raw_orbit.mpr hw
  rw [InTupleOrbitClosure,he]
  exact inClosure_of_mem hg _

theorem zariskiClosedTupleOrbit_iff :
    IsZariskiClosedTupleOrbit H v ↔ RelativeOrbit.Closed (rawGroup H) (raw v) := by
  constructor
  · intro h b hb
    apply (orbit_iff_points rfl).mpr
    rw [raw_apply]
    exact h _ (by rwa [InTupleOrbitClosure,raw_comp])
  exact fun h w hw => raw_orbit.mp (h _ hw)

end AlgebraicGeometry.GroupScheme
