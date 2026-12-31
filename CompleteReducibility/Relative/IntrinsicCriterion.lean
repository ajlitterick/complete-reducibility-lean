import CompleteReducibility.Relative.Actors

/-! # Intrinsic complete reducibility inside the acting subgroup

For subgroups of the actor, the relative conjugacy test restricts to
the ordinary test in the actor. This comparison is used in Example 3.10,
the representation criterion in Corollary 4.6 and Remark 4.7. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "inc" I:max => kPointsPullHom (k := k) (mkH I)
local notation:max "ev" D:max => Spec.mapMulEquiv (R := k) (S := D) (T := k)

variable (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
  (hG : IsReductive k (Spec[k] A))
include hK hG

/-- Relative complete reducibility with respect to K coincides with
K-complete reducibility on subgroups of K. -/
theorem isRelativelyGCompletelyReducible_iff_of_subgroup (H : Subgroup (Pt (A ⧸ K))) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K)
        ((H.map (inc K)).map (ev A).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ K) (H.map (ev (A ⧸ K)).toMonoidHom) := by
  rw [actor_test hG K,restrict_test K (V K) le_rfl H]
  have hall (g : Pt (A ⧸ K)) : g ∈ (V K).comap (inc K) := by
    rw [mem_comap,mem_killSubgroup_iff]
    exact killsIdeal_kPointsPullHom_mk K g
  constructor
  · intro h
    refine isGCompletelyReducible_of_forall_conj fun c hp => ?_
    obtain ⟨u,hu,_,hl⟩ := h c (fun _ => hall _) hp
    exact ⟨u,hu,hl⟩
  · intro h c _ hp
    obtain ⟨u,hu,hl⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible
      hK c hp h
    exact ⟨u,hu,hall u,hl⟩

end AlgebraicGeometry.GroupScheme
