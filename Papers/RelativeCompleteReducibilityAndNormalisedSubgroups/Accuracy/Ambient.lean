import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Borel
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Accuracy.Quotient
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Preliminaries.Ambient

/-! # The nonreductive change of ambient group in Remark 2.3 -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj Matrix
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2]
local notation "S" => slGroupIdeal k (Fin 2)
local notation "A" => GLHopf k (Fin 2) ⧸ S
local notation "T" => slTorusIdeal k 1
local notation "D" => killSubgroup (k := k) T

local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A T
local notation "c" => diagonal_cochar (k := k)
local notation "P" => parSubgroup k k c
local notation "L" => leviSubgroup k k c
local notation "U" => uniSubgroup k k c
local notation "R" => dynamicParabolicIdeal k A c

local notation "e" => Spec.mapMulEquiv («R» := k) («S» := A) («T» := k)
local notation "J" => Ideal.map (Ideal.Quotient.mk R) T
local notation "H" => Subgroup.map (MulEquiv.toMonoidHom e) P
local notation "rel" => IsRelativelyGCompletelyReducible k A Kₛ H

omit [CharP k 2] in
private theorem not_relative : ¬ rel := by
  rw [actor_test (isReductive_sl k 2)]
  intro hc
  obtain ⟨u,hu,_,hw⟩ := hc c cochar_in_torus le_rfl
  obtain ⟨x,hx,hne⟩ := borel_unipotent (k := k)
  have hp := uniSubgroup_le_parSubgroup c k
  have h := hw (u * x * u⁻¹) (mul_mem (mul_mem (hp hu) (hp hx)) (inv_mem (hp hu)))
  rw [show u⁻¹ * (u * x * u⁻¹) * u = x by group] at h
  exact hne h

omit [CharP k 2] in
private theorem actor_inside :
    let _ := isHopfIdeal_map_mk (k := k) R T
    IsReductive k (Spec[k] ((A ⧸ R) ⧸ J)) := by
  intro inst
  obtain ⟨_,f,_⟩ := comap_mk_hopfIdeal_properties (k := k) R J
  have hj : T = Ideal.comap (Ideal.Quotient.mk R) J := by
    rw [comap_map_mk_eq_sup,sup_eq_left.mpr torus_in_borel]
  obtain ⟨_,hK⟩ := isReductive_quotient_of_eq (k := k) _ _ hj ⟨inferInstance,torus_reductive⟩
  have := (IsMaxTorusIdeal.map_mk R (isMaxTorusIdeal_slTorus k 1) torus_in_borel).isDomain
  exact isReductive_of_bialgEquiv f.symm hK

variable (k) in
/-- Take G = SL₂, K its diagonal torus and H the upper triangular
parabolic. Definition 1 holds with ambient H, and fails with ambient G. -/
theorem remark_2_3_counterexample :
    let _ := isHopfIdeal_map_mk (k := k) R T
    IsReductive k (Spec[k] A) ∧ IsMaxTorusIdeal k A T ∧ IsReductive k (Spec[k] (A ⧸ T)) ∧
    c ≠ trivialCocharacter k (Spec[k] A) ∧ P ≠ ⊤ ∧ U ≠ ⊥ ∧ L = D ∧
    IsDomain (A ⧸ R) ∧ R ≤ T ∧ IsReductive k (Spec[k] ((A ⧸ R) ⧸ J)) ∧
    ¬ IsReductive k (Spec[k] (A ⧸ R)) ∧
    IsRelativelyGCompletelyReducible k (A ⧸ R)
      (ClosedSubgroupScheme.ofHopfIdeal k (A ⧸ R) J) ⊤ ∧ ¬ rel := by
  intro inst
  have hs : IsRelativelyGCompletelyReducible k (A ⧸ R)
      (ClosedSubgroupScheme.ofHopfIdeal k (A ⧸ R) J) ⊤ :=
    IsRelativelyGIrreducible.isRelativelyGCompletelyReducible (fun _ h => top_le_iff.mp h)
  refine ⟨isReductive_sl k 2,isMaxTorusIdeal_slTorus k 1,torus_reductive,?_,borel_proper,
    ?_,levi_torus,isDomain_dynamicParabolic c,torus_in_borel,actor_inside,?_,hs,not_relative⟩
  · intro he
    apply borel_proper (k := k)
    refine top_unique fun x _ => leviSubgroup_le_parSubgroup c k ?_
    rw [mem_leviSubgroup_iff_commute,he]
    intro t
    rw [cocharEval_trivialCocharacter,one_mul,mul_one]
  · obtain ⟨x,hx,hn⟩ := borel_unipotent (k := k)
    intro h
    rw [h,mem_bot] at hx
    exact hn (hx.symm ▸ one_mem _)
  · intro hred
    have he := remark_2_3 (isReductive_sl k 2) T R torus_in_borel torus_reductive hred
      (ClosedSubgroupScheme.top _)
    simp only [ClosedSubgroupScheme.top_pointsSubgroup,Subgroup.comap_top,
      Subgroup.map_top,inc_range,borel_points] at he
    exact not_relative (he.mpr hs)

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Accuracy
