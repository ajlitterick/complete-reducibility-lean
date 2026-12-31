import AlgGroups.Foundations.GLReductive.Main
import AlgGroups.Structure.Dynamic.LimitSubgroups
import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import CompleteReducibility.Relative.Parabolics.LeviWitness
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.AdjointExample.Delta

/-! # Failure of relative complete reducibility for the first factor -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample

open «GL»

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "A₆" => GLHopf k IX
local notation "I" => matrixGroupIdeal k IX (actor k)
local notation "K" => ClosedSubgroupScheme.ofHopfIdeal k A₆ I

/-- The actor centralises δ. Consequently it has no nonidentity
unipotent conjugator for the parabolic attached to δ. -/
theorem first_not_cr :
    ¬ IsRelativelyGCompletelyReducible k A₆ K (geom (first k)) := by
  intro hc
  obtain ⟨d,hd⟩ := (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff I _).mpr delta_factors
  have hp := first_le_parabolic (k := k)
  rw [← hd] at hp
  have hl : HasRelativeLeviContaining k A₆ K
      (dynamicParabolic k A₆ ((K).cocharacter k d)) (geom (first k)) := hc d hp
  obtain ⟨u,hu,hur,h⟩ := hl.exists_conjugator (isReductive_GLScheme k IX)
  rw [hd] at hur h
  rw [← geom_eq actor_reductive] at hu
  have he : u = 1 := mem_bot.mp ((dynamicLevi_inf_dynamicUnipotent k A₆ _).le
    (mem_inf.mpr ⟨actor_le_levi hu,hur⟩))
  apply first_not_le_levi (k := k)
  intro x hx
  simpa only [he,inv_one,one_mul,mul_one] using h x hx

omit [IsAlgClosed k] in
theorem geom_first_normal :
    geom (first k) ≤ geom (both k) ∧ geom (both k) ≤ normalizer (geom (first k)) := by
  have h (x : Pt k IX) (hx : x ∈ geom (both k)) (y : Pt k IX)
      (hy : y ∈ geom (first k)) : x*y*x⁻¹ ∈ geom (first k) := by
    obtain ⟨g,hg,rfl⟩ := hx
    obtain ⟨m,hm,rfl⟩ := hy
    exact ⟨_,first_normal.2 g hg m hm,by rw [map_mul,map_mul,map_inv]⟩
  refine ⟨Subgroup.map_mono first_normal.1,fun x hx => mem_normalizer_iff.mpr fun y =>
    ⟨h x hx y,fun hy => ?_⟩⟩
  simpa only [inv_inv,← mul_assoc,inv_mul_cancel,one_mul,inv_mul_cancel_right] using
    h x⁻¹ ((geom (both k)).inv_mem hx) _ hy

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.AdjointExample
