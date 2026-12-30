import Papers.OnRelativeCompleteReducibility.Opposition.MinimalOpposition
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviImageInterval
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.ImageCriterion

/-! # The image in a minimal relative parabolic -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k K.carrier} {I : Type*}
  {v w : I → Points (Spec[k] A) (baseSpec k)}

theorem relativeCR_conj_point_iff {g : Points (Spec[k] A) (baseSpec k)}
    (hg : g ∈ K.pointsSubgroup (baseSpec k)) :
    IsRelativelyGCompletelyReducible k A K (conjSubgroup g H) ↔
      IsRelativelyGCompletelyReducible k A K H := by
  obtain ⟨a,rfl⟩ := hg
  exact isRelativelyGCompletelyReducible_conj_iff K a H

variable [IsAlgClosed k]

theorem IsRelativelyGCompletelyReducible.limit_conjugate
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H)
    (c : Cocharacter k K.carrier) (hh : H ≤ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ g ∈ K.pointsSubgroup (baseSpec k), g ∈ dynamicUnipotent k A (K.cocharacter k c) ∧
      ∀ x, ∀ hx : x ∈ H, limitMap k A (K.cocharacter k c) ⟨x,hh hx⟩ = g * x * g⁻¹ := by
  have := finiteType_of_isReductive hG
  have hl : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H :=
    h c hh
  obtain ⟨u,hu,hv,he⟩ := hl.exists_conjugator hG
  refine ⟨u⁻¹,inv_mem hu,inv_mem hv,fun x hx => ?_⟩
  rw [inv_inv]
  exact limitMap_eq_conj_of_mem_conj_levi _ _ hv (he x hx)

/-- The standard Levi image in any minimal allowed parabolic is
already relatively completely reducible. -/
theorem IsMinimalRelativeOvergroup.image_CR
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hm : IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c))) :
    IsRelativelyGCompletelyReducible k A K (leviImage (K.cocharacter k c) H) := by
  have := finiteType_of_isReductive hG
  have hm' := (minimal_overgroup_iff_leviImage hG
    (p := IsRelativeRParabolic k A K) (fun _ h => h.isRParabolic) hm.prop.2).mp hm
  refine (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hG hK).mpr
    ⟨_,hm',_,⟨c,rfl,rfl⟩,?_⟩
  have hl := leviImage_le (K.cocharacter k c) H
  rw [← dynamicParabolic_inter_neg] at hl
  exact hl.trans inf_le_right

omit [IsAlgClosed k] in
theorem exists_minimal_relative_cocharacter [IsNoetherianRing A]
    (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ c : Cocharacter k K.carrier,
      IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c)) := by
  obtain ⟨P,hP,_⟩ := (top_isRelativeRParabolic (R := k) (A := A) (K := K)).exists_minimal_overgroup
    (show H ≤ ⊤ from le_top)
  obtain ⟨c,rfl⟩ := hP.prop.1
  exact ⟨c,hP⟩

/-- A single comparison of unlabelled subgroups suffices. -/
theorem relativeCR_iff_conjugate_minimal_image
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hm : IsMinimalRelativeOvergroup k A K H (dynamicParabolic k A (K.cocharacter k c))) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∃ g ∈ K.pointsSubgroup (baseSpec k), leviImage (K.cocharacter k c) H = conjSubgroup g H := by
  constructor
  · intro h
    obtain ⟨g,hg,_,he⟩ := h.limit_conjugate hG c hm.prop.2
    exact ⟨g,hg,leviImage_eq_conj hm.prop.2 he⟩
  · rintro ⟨g,hg,he⟩
    apply (relativeCR_conj_point_iff hg).mp
    rw [← he]
    exact hm.image_CR hG hK

end AlgebraicGeometry.GroupScheme
