import AlgGroups.Structure.Subgroups.NormaliserComponent

/-! # Derived subgroups under the action of the normaliser

A closed model of D and finiteness of D ∩ C in Lemma 3.1.
-/
open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)

open Subgroup

private theorem finite_central [IsDomain A] (h : IsReductive k (Spec[k] A))
    (hr : radicalIdeal k A = RingHom.ker (Bialgebra.counitAlgHom k A).toRingHom) :
    {x : Pt A | ∀ y : Pt A, Commute x y}.Finite := by
  obtain ⟨T,hT⟩ := exists_isMaxTorusIdeal (k := k) A
  have := hT.isHopfIdeal
  have := hT.isDomain
  have := (radicalIdeal_eq_ker_counit_iff_finite T h hT).mp hr
  have := finite_centrePoints T h hT
  have := (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal A)).mpr Ideal.isPrime_bot
  refine (Set.finite_range (inc (centreIdeal k A))).subset ?_
  intro x hx
  apply exists_kPointsPullHom_mk_eq
  exact (killsIdeal_centraliserIdeal_kPoints_iff k A ⊥ x).mpr
    (fun y _ => mul_inv_eq_iff_eq_mul.mpr (hx y))

private theorem finite_derived_central [IsDomain A] (h : IsReductive k (Spec[k] A)) :
    {x : Pt A | x ∈ derivedPoints k A ∧ ∀ y : Pt A, Commute x y}.Finite := by
  let J := derivedIdeal k A
  have : IsDomain (A ⧸ J) := isDomain_quotient_derivedIdeal
  have hf := finite_central (k := k) (A := A ⧸ J) (isReductive_derivedSubgroup h) (radicalIdeal_derivedSubgroup_eq_ker_counit h)
  refine (hf.image (inc J)).subset ?_
  rintro x ⟨hx,hc⟩
  obtain ⟨z,rfl⟩ := exists_kPointsPullHom_mk_eq J ((killsIdeal_derivedIdeal_iff x).mpr hx)
  refine ⟨z,fun y => ?_,rfl⟩
  change _ * _ = _ * _
  apply kPointsPullHom_mk_injective (k := k) J
  rw [map_mul,map_mul]
  exact hc (inc J y)

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

theorem finite_derived_inter (hI : IsReductive k (Spec[k] (A ⧸ I))) :
    Finite (⁅V I,V I⁆ ⊓ centraliserPoints k I : Subgroup (Pt A)) := by
  apply Set.finite_coe_iff.mpr
  refine ((finite_derived_central hI).image (inc I)).subset ?_
  rintro x ⟨hx,hc⟩
  obtain ⟨z,hz,rfl⟩ := (derived_map (k := k) I).ge hx
  refine ⟨z,⟨hz,fun y => ?_⟩,rfl⟩
  change _ * _ = _ * _
  apply kPointsPullHom_mk_injective (k := k) I
  rw [map_mul,map_mul]
  exact (central_iff I _).mp hc _ ((inc_range (k := k) I).le ⟨y,rfl⟩)

theorem derived_model (hI : IsReductive k (Spec[k] (A ⧸ I))) :
    ∃ (L : Ideal A) (_ : L.IsHopfIdeal k) (_ : IsDomain (A ⧸ L)),
      V L = ⁅V I,V I⁆ ∧ IsReductive k (Spec[k] (A ⧸ L)) := by
  let J := derivedIdeal k (A ⧸ I)
  have : IsDomain ((A ⧸ I) ⧸ J) := isDomain_quotient_derivedIdeal
  obtain ⟨hL,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) I J
  have : IsDomain (A ⧸ J.comap (Ideal.Quotient.mk I)) := isDomain_of_bialgEquiv e
  refine ⟨_,hL,this,?_,isReductive_of_bialgEquiv e (isReductive_derivedSubgroup hI)⟩
  have eq : V J = derivedPoints k (A ⧸ I) := SetLike.ext fun g =>
    (mem_killSubgroup_iff J g).trans (killsIdeal_derivedIdeal_iff g)
  rw [comap_points,eq,derived_map]

end AlgebraicGeometry.GroupScheme
