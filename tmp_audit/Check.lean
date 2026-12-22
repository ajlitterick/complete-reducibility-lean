import AlgGroups
import CompleteReducibility
/-! Temporary: compile claims made in the audit. -/
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AuditCheck
open AlgebraicGeometry.GroupScheme.ClosedSubgroup
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- `⟨Y, S(k)⟩`, as in the lemmas on centralising tori, is `S ⊔ Y`. -/
lemma closure_eq (I : Ideal A) [I.IsHopfIdeal k] (Y : Subgroup (GPoints k A)) :
    Subgroup.closure (((Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom : Subgroup _) : Set _) ∪
      {p | ∃ s : WithConv (A →ₐ[k] k), KillsIdeal k A I s ∧ Spec.mapMulEquiv (R := k) (S := A) (T := k) s = p}) =
    (killSubgroup (k := k) I ⊔ Y).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom := by
  apply le_antisymm
  · rw [Subgroup.closure_le]
    rintro p (⟨y, hy, rfl⟩ | ⟨s, hs, rfl⟩)
    · exact ⟨y, (le_sup_right : Y ≤ killSubgroup (k := k) I ⊔ Y) hy, rfl⟩
    · exact ⟨s, (le_sup_left : killSubgroup (k := k) I ≤ killSubgroup (k := k) I ⊔ Y)
        ((mem_killSubgroup_iff I s).2 hs), rfl⟩
  · rw [Subgroup.map_le_iff_le_comap]
    refine sup_le (fun s hs => ?_) (fun y hy => ?_)
    · exact Subgroup.subset_closure (Or.inr ⟨s, (mem_killSubgroup_iff I s).1 hs, rfl⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨y, hy, rfl⟩)

theorem leviSubgroupCR_of_normal [IsDomain A] (hN : NormalSubgroupGCROfGCR k A) : LeviSubgroupCR k A := by
  intro hG c X _
  let S : ClosedSubgroup k A := of (k := k) (cocharImageIdeal k c)
  let M : ClosedSubgroup k A := of (k := k) (dynamicLeviIdeal k A c)
  have hS : IsTorusIdeal k A (cocharImageIdeal k c) := isTorusIdeal_cocharImageIdeal c
  have hM : M.IsReductive := isReductive_dynamicLevi_of_isReductive hG c
  -- `S` and `M` commute
  have hSM : ∀ s ∈ S.points, ∀ m ∈ M.points, s * m = m * s := by
    intro s hs m hm
    have h1 := (isTorus_and_centralizerIdeal_eq_dynamicLeviIdeal c (cocharImageIdeal k c)
      (mem_cocharImageIdeal c)).2
    have h2 : KillsIdeal k A (centralizerIdeal k A (cocharImageIdeal k c)) m := by
      rw [h1]; exact (mem_killSubgroup_iff _ m).1 hm
    have h3 := (killsIdeal_centralizerIdeal_kPoints_iff (k := k) (A := A) _ m).1 h2 s
      ((mem_killSubgroup_iff _ s).1 hs)
    exact (mul_inv_eq_iff_eq_mul.1 h3).symm
  -- `C_G(S)° ≤ M`
  have hCM : centralizerIdentity S.points ≤ M := by
    have : IsDomain (A ⧸ centralizerIdentityIdeal k A (S.points : Set (GPoints k A))) :=
      isDomain_centralizerIdentityIdeal k A _
    refine le_of_forall_killsIdeal (k := k) (dynamicLeviIdeal k A c)
      (centralizerIdentityIdeal k A (S.points : Set (GPoints k A))) fun g hg => ?_
    refine (killsIdeal_dynamicLeviIdeal_iff_commute c g).2 fun lam => ?_
    exact Subgroup.mem_centralizer_iff.1 (mem_centralizer_of_killsIdeal_centralizerIdentityIdeal hg) _
      ((mem_killSubgroup_iff _ _).2 (killsIdeal_cocharImageIdeal_cocharEval c lam))
  have hMC : M.points ≤ Subgroup.centralizer (S.points : Set (GPoints k A)) := fun m hm =>
    Subgroup.mem_centralizer_iff.2 fun s hs => hSM s hs m hm
  -- adjoining `S` to a `G`-cr subgroup of `M`
  have hadj : ∀ Y : Subgroup (GPoints k A), Y ≤ M.points → GroupScheme.IsGCR Y →
      GroupScheme.IsGCR (S.points ⊔ Y) := by
    intro Y hY hcr
    have h := isGCompletelyReducible_closure_union_of_isTorus_commute _ hcr _ hS (by
      rintro s hs _ ⟨y, hy, rfl⟩
      exact Commute.map (hSM s ((mem_killSubgroup_iff _ s).2 hs) y (hY hy))
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)
    rw [closure_eq] at h
    exact h
  have hSgcr : GroupScheme.IsGCR S.points := by
    have h := hadj ⊥ bot_le (by
      unfold GroupScheme.IsGCR
      rw [Subgroup.map_bot]
      exact fun d _ => ⟨_, ⟨d, rfl, rfl⟩, bot_le⟩)
    rwa [sup_bot_eq] at h
  have hXM : X.map M.incl ≤ M.points := M.range_incl ▸ Subgroup.map_le_range M.incl X
  change GroupScheme.IsGCR X ↔ GroupScheme.IsGCR (X.map M.incl)
  refine Iff.trans (isCRIn_map_incl (H := M) (Y := X)).symm ?_
  constructor
  · intro h
    have h1 := isGCR_sup_of_isCRIn hG hM hSgcr hCM
      (hMC.trans fun m hm => Subgroup.mem_normalizer_iff.2 fun s => by
        have hc := Subgroup.mem_centralizer_iff.1 hm
        constructor
        · intro hs
          rw [← hc s hs, mul_inv_cancel_right]; exact hs
        · intro hs
          have h3 := hc _ hs
          have h4 : m * s * m⁻¹ = s := by
            have : m * s = m * (m * s * m⁻¹) := by rw [← h3]; group
            exact (mul_left_cancel this).symm
          rwa [h4] at hs) hXM h
    refine isGCompletelyReducible_of_closure_union_of_isTorus_commute hN hG _ _ hS ?_ ?_
    · rintro s hs _ ⟨y, hy, rfl⟩
      exact Commute.map (hSM s ((mem_killSubgroup_iff _ s).2 hs) y (hXM hy))
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom
    · rw [closure_eq]
      exact h1
  · intro h
    exact isCRIn_of_isGCR_sup hG hCM hMC hXM (hadj _ hXM h)
end AuditCheck
#print axioms AuditCheck.leviSubgroupCR_of_normal
