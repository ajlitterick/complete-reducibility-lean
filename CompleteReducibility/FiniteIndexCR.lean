/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.FiniteIndex
import CompleteReducibility.KempfConsequences

/-!
# Complete reducibility and subgroups of finite index

Let `G = Spec A` be a reductive group over `k = k̄`, possibly disconnected, and `H = Spec (A ⧸ K)` a reduced closed subgroup with `[G(k) : H(k)]` finite.
Then `H` contains `G°`, it is reductive, and it has the same cocharacters and the same groups `U_λ` as `G`.

* `le_identityComponentIdeal_of_index_ne_zero`: a closed subgroup of finite index contains `G°`.
* `isReductive_quotient_of_index_ne_zero`: it is reductive.
* `isGCompletelyReducible_map_pull_iff_of_index_ne_zero`: a subgroup `X ≤ H(k)` is `H`-completely reducible iff it is `G`-completely reducible
  (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621 (2008), Proposition 2.12). `X` need not be closed.
* `gcrIffFiniteIndexSubgroupCR`: the named proposition `GCRIffFiniteIndexSubgroupCR k A` holds.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  (K : Ideal A) [K.IsHopfIdeal k]

local notation "pull" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) K)

/-- **Complete reducibility in a subgroup of finite index** (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew.
Math. 621 (2008), Proposition 2.12). Let `G = Spec A` be reductive, possibly disconnected, and `H = Spec (A ⧸ K)` a reduced closed subgroup of finite
index. A subgroup `X ≤ H(k)` is `G`-completely reducible iff it is `H`-completely reducible. -/
theorem isGCompletelyReducible_map_pull_iff_of_index_ne_zero (hred : IsReductive k (Spec[k] A)) [_root_.IsReduced (A ⧸ K)]
    (h : (killSubgroup (k := k) K).index ≠ 0) (X : Subgroup (WithConv ((A ⧸ K) →ₐ[k] k))) :
    IsGCompletelyReducible k A ((X.map pull).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k (A ⧸ K) (X.map (Spec.mapMulEquiv (R := k) (S := A ⧸ K) (T := k)).toMonoidHom) := by
  have _ := isReduced_of_isReductive hred
  have hKJ := le_identityComponentIdeal_of_index_ne_zero K h
  constructor
  · intro hX
    refine isGCompletelyReducible_quotient_of_forall_conj_le_leviSubgroup K X fun c _ hXc => ?_
    obtain ⟨u, hu, huX⟩ := exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible hred c hXc hX
    have _ : IsDomain (A ⧸ dynamicUnipotentIdeal k A c) := isDomain_dynamicUnipotent _
    have hu' := (killsIdeal_unipotent_iff k _).mpr (inv_mem hu)
    refine ⟨u⁻¹, (CommutingCocharacters.killsIdeal_sup_iff _ _ _).mpr ⟨fun a ha => hu' a (le_of_index_ne_zero h _ ha), hu'⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    simpa using huX x hx
  · refine isGCompletelyReducible_map_pull_of_cochar_normalises K (isReductive_quotient_of_index_ne_zero K hred h) (fun c t x hx => ?_) X
    have hc : cocharEval (k := k) c t ∈ killSubgroup (k := k) K := (mem_killSubgroup_iff _ _).2 fun a ha =>
      (cocharFactorsThrough_iff_forall_cocharEval _ c).1 (cocharFactorsThrough_identityComponentIdeal' c) t a (hKJ ha)
    exact mul_mem (mul_mem hc hx) (inv_mem hc)

variable (k A) in
/-- **The proposition `GCRIffFiniteIndexSubgroupCR k A` holds** (Bate–Martin–Röhrle, J. reine angew. Math. 621 (2008), Proposition 2.12). -/
theorem gcrIffFiniteIndexSubgroupCR : GCRIffFiniteIndexSubgroupCR k A := fun hred K _ _ h K' _ =>
  isGCompletelyReducible_map_pull_iff_of_index_ne_zero K hred h (killSubgroup (k := k) K')

end GroupScheme
end AlgebraicGeometry
