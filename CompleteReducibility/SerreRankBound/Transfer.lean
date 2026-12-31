import CompleteReducibility.HereditaryExamples
import CompleteReducibility.LinearlyReductiveExtension
import CompleteReducibility.SerreRankBound.Classical.Isogeny

/-! # Transport of the rank bound through derived groups and components

Transport of the connected subgroup conclusion in Serre's rank bound.
Pass to the derived subgroup and lift the result to a tame extension.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.ReductiveSubgroupsGCR

variable {k B : Type u} [Field k] [IsAlgClosed k]
  [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

/-- Serre's conclusion is inherited by the derived group. -/
theorem of_derived [IsDomain B] (hr : IsReductive k (Spec[k] B))
    (h : ReductiveSubgroupsGCR k B) : ReductiveSubgroupsGCR k (B ⧸ derivedIdeal k B) := by
  intro L _ _ hL
  have : IsDomain ((B ⧸ derivedIdeal k B) ⧸ L) := Ideal.Quotient.isDomain L
  apply (isGCompletelyReducible_map_pull_derivedIdeal_iff hr _).mp
  let f := (mkH L).comp (mkH (derivedIdeal k B))
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨z,rfl⟩
  have h0 := h.apply_imagePoints hf hL
  change IsGCompletelyReducible k B (((⊤ : Subgroup (Pt ((B ⧸ derivedIdeal k B) ⧸ L))).map (pull f)).map _) at h0
  unfold f at h0
  rwa [Subgroup.map_top,range_kPointsPullHom_mk_comp] at h0

/-- Apply the connected statement in the identity component and then
pass through the component group of the subgroup. -/
theorem apply_component (hr : IsReductive k (Spec[k] B))
    (h : ReductiveSubgroupsGCR k (B ⧸ identityComponentIdeal k B))
    {Y : Subgroup (Pt B)} (hY : IsZariskiClosedPoints Y)
    (hrY : IsReductive k (Spec[k] (B ⧸ closureIdentityIdeal Y)))
    (hi : (((V (closureIdentityIdeal Y)).relIndex Y : ℕ) : k) ≠ 0) :
    IsGCompletelyReducible k B (Y.map (Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_relIndex_ne_zero hr
    (fun _ hx => mem_of_mem_killSubgroup_closureIdentityIdeal hY hx)
    (fun _ hx _ hn => conj_mem_killSubgroup_closureIdentityIdeal
      (fun _ hs => mul_mem (mul_mem hx hs) (inv_mem hx)) hn) hi ?_
  let I := identityComponentIdeal k B
  let J := closureIdentityIdeal Y
  let L := J.map (Ideal.Quotient.mk I)
  have : J.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_closureIdentityIdeal Y)
  have hle : I ≤ J := identityComponentIdeal_le_of_isPrime _
  obtain ⟨_,e,_⟩ := map_mk_hopfIdeal_properties (k := k) I J hle
  have : IsDomain (B ⧸ J) := isDomain_closureIdentityIdeal Y
  have : L.IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_of_bialgEquiv e)
  have hl : (V L).map (inc I) = V J := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact (mem_killSubgroup_iff _ _).mpr
        ((killsIdeal_map_mk_iff I J y).mp ((mem_killSubgroup_iff _ _).mp hy))
    · intro hx
      obtain ⟨y,rfl⟩ := exists_kPointsPullHom_mk_eq I
        (show KillsIdeal k B I x from fun z hz => (mem_killSubgroup_iff _ _).mp hx z (hle hz))
      exact ⟨y,(mem_killSubgroup_iff _ _).mpr
        ((killsIdeal_map_mk_iff I J y).mpr ((mem_killSubgroup_iff _ _).mp hx)),rfl⟩
  rw [← hl,isGCompletelyReducible_map_pull_identityComponentIdeal_iff hr]
  exact h L (isReductive_of_bialgEquiv e hrY)

end AlgebraicGeometry.GroupScheme.ReductiveSubgroupsGCR
