import AlgGroups.Structure.Subgroups.ConnectedInner

/-! # Factorisation of the identity component of a normaliser

The identity component of the normaliser lies in D C.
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

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [IsDomain (A ⧸ I)] in
theorem derived_map : (derivedPoints k (A ⧸ I)).map (inc I) = ⁅V I,V I⁆ := by
  rw [derivedPoints,map_commutator,Subgroup.map_top,inc_range]

theorem central_iff (g : Pt A) :
    g ∈ centraliserPoints k I ↔ ∀ x ∈ V I, Commute g x := by
  simp only [mem_centraliserPoints_iff,mem_killSubgroup_iff,mul_inv_eq_iff_eq_mul,Commute,SemiconjBy]

private theorem inner_in (hI : IsReductive k (Spec[k] (A ⧸ I)))
    (P : Ideal A) [P.IsHopfIdeal k] [IsDomain (A ⧸ P)] (hp : P ≤ I)
    (hn : ∀ g : Pt (A ⧸ P), inc P g ∈ normaliserPoints k I) (a : Pt (A ⧸ P)) :
    ∃ y ∈ V I, y⁻¹ * inc P a ∈ centraliserPoints k I := by
  let J := I.map (Ideal.Quotient.mk P)
  obtain ⟨_,e,_⟩ := map_mk_hopfIdeal_properties (k := k) P I hp
  have : IsDomain ((A ⧸ P) ⧸ J) := isDomain_of_bialgEquiv e
  have hj (a : Pt (A ⧸ P)) : a ∈ V J ↔ inc P a ∈ V I := by
    rw [mem_killSubgroup_iff,mem_killSubgroup_iff]
    exact killsIdeal_map_mk_iff P I a
  have : (V J).Normal := by
    constructor
    intro z hz g
    rw [hj,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I _).mp (hn g) _ ((mem_killSubgroup_iff _ _).mp ((hj z).mp hz))).1
  have hr : IsReductive k (Spec[k] ((A ⧸ P) ⧸ J)) := isReductive_of_bialgEquiv e hI
  obtain ⟨b,hb,hc⟩ := connected_inner (k := k) (A := A ⧸ P) J hr a
  have hc' : (inc P b)⁻¹ * inc P a ∈ centraliserPoints k I := by
    rw [central_iff]
    intro z hz
    have h := (mem_killSubgroup_iff _ _).mp hz
    have hzP : KillsIdeal k A P z := fun t ht => h t (hp ht)
    obtain ⟨w,rfl⟩ := exists_kPointsPullHom_mk_eq P hzP
    have hc₀ := (hc w ((hj w).mpr hz)).map (inc P)
    rwa [map_mul,map_inv] at hc₀
  exact ⟨_,(hj b).mp hb,hc'⟩

theorem component_factor (hI : IsReductive k (Spec[k] (A ⧸ I)))
    {x : Pt A} (hx : x ∈ V (closureIdentityIdeal (normaliserPoints k I))) :
    ∃ d ∈ ⁅V I,V I⁆, d⁻¹ * x ∈ centraliserPoints k I := by
  let N := normaliserPoints k I
  let P := closureIdentityIdeal N
  have : IsDomain (A ⧸ P) := isDomain_closureIdentityIdeal N
  have : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
  have hN := reduced_normaliser (k := k) I
  have hp := closureIdentityIdeal_le N I hN.1 (killsIdeal_one I)
  obtain ⟨a,rfl⟩ := exists_kPointsPullHom_mk_eq P ((mem_killSubgroup_iff _ _).mp hx)
  have hn (g : Pt (A ⧸ P)) : inc P g ∈ N := hN.2.le ((mem_killSubgroup_iff _ _).mpr
      fun a ha => killsIdeal_kPointsPullHom_mk P g a (vanishingIdeal_le_closureIdentityIdeal N ha))
  obtain ⟨b,hb,hc'⟩ := inner_in I hI P hp hn a
  obtain ⟨y,hy⟩ := (inc_range (k := k) I).ge hb
  obtain ⟨r,hr,d,hd,rfl⟩ := exists_radical_mul_derived hI y
  have hr' : inc I r ∈ centraliserPoints k I := by
    rw [central_iff]
    intro z hz
    obtain ⟨w,rfl⟩ := (inc_range (k := k) I).ge hz
    exact (commute_of_mem_radicalPoints (w := w) hI hr).symm.map (inc I)
  refine ⟨_,(derived_map (k := k) I).le ⟨d,hd,rfl⟩,?_⟩
  rw [← hy,(commute_of_mem_radicalPoints (w := d) hI hr).symm.eq,map_mul,mul_inv_rev, mul_assoc] at hc'
  simpa using (centraliserPoints k I).mul_mem hr' hc'

end AlgebraicGeometry.GroupScheme
