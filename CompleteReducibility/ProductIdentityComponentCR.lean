/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.CitedCommuting
import CompleteReducibility.LinearlyReductiveExtension

/-!
# Products of commuting completely reducible subgroups and identity components

* `isGCompletelyReducible_iff_of_vanishingIdeal_eq`: complete reducibility depends only on the Zariski closure.
* `gcrProductIffIdentityComponent`: the named proposition `GCRProductIffIdentityComponent k A` holds: if `X° Y°` has index prime to the characteristic
  in `XY` then `XY` is `G`-completely reducible iff `X° Y°` is (Bate–Martin–Röhrle, *Complete reducibility and commuting subgroups*, J. reine angew. Math. 621
  (2008), Proposition 5.6, first assertion).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

/-- Complete reducibility depends only on the Zariski closure. -/
theorem isGCompletelyReducible_iff_of_vanishingIdeal_eq {X Y : Subgroup (WithConv (A →ₐ[k] k))} (h : vanishingIdeal k A X = vanishingIdeal k A Y) :
    IsGCompletelyReducible k A (X.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducible k A (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have h1 : killSubgroup (k := k) (vanishingIdeal k A X) = killSubgroup (k := k) (vanishingIdeal k A Y) := by
    ext x
    rw [mem_killSubgroup_iff, mem_killSubgroup_iff, h]
  rw [isGCompletelyReducible_map_iff_closure X, isGCompletelyReducible_map_iff_closure Y, h1]

variable (k A) in
/-- The named proposition `GCRProductIffIdentityComponent k A` holds. -/
theorem gcrProductIffIdentityComponent : GCRProductIffIdentityComponent k A := by
  intro hred K₁ K₂ K₁' K₂' _ _ _ _ _ _ h1 h2 _ _ _ _ _ _ hidx
  set Γ := killSubgroup (k := k) K₁ ⊔ killSubgroup (k := k) K₂
  set Δ := killSubgroup (k := k) K₁' ⊔ killSubgroup (k := k) K₂'
  have hΔΓ : Δ ≤ Γ := sup_le_sup h1 h2
  have h0 : Δ.relIndex Γ ≠ 0 := fun h => hidx (by rw [h, Nat.cast_zero])
  obtain ⟨S, -, hS⟩ := exists_finset_cover_of_relIndex_ne_zero h0
  have hJ := closureIdentityIdeal_eq_of_finset_cover hΔΓ S hS
  -- `X° Y°` lies in the identity component of its closure
  have hΔJ : Δ ≤ killSubgroup (k := k) (closureIdentityIdeal Δ) := by
    refine sup_le (fun x hx => ?_) fun x hx => ?_
    · rw [mem_killSubgroup_iff] at hx ⊢
      exact fun a ha => hx a (closureIdentityIdeal_killSubgroup (k := k) K₁' ▸ closureIdentityIdeal_anti (le_sup_left : _ ≤ Δ) ha)
    · rw [mem_killSubgroup_iff] at hx ⊢
      exact fun a ha => hx a (closureIdentityIdeal_killSubgroup (k := k) K₂' ▸ closureIdentityIdeal_anti (le_sup_right : _ ≤ Δ) ha)
  let N := killSubgroup (k := k) (closureIdentityIdeal Δ) ⊓ Γ
  have hΔN : Δ ≤ N := le_inf hΔJ hΔΓ
  have hv : vanishingIdeal k A Δ = vanishingIdeal k A N := by
    refine le_antisymm (fun a ha => (mem_vanishingIdeal_iff k A _ a).2 fun x hx => ?_) fun a ha =>
      (mem_vanishingIdeal_iff k A _ a).2 fun x hx => (mem_vanishingIdeal_iff k A _ a).1 ha x (hΔN hx)
    exact (mem_killSubgroup_iff _ x).1 hx.1 a (vanishingIdeal_le_closureIdentityIdeal Δ ha)
  have hN : ∀ x ∈ Γ, ∀ n ∈ N, x * n * x⁻¹ ∈ N := fun x hx n hn => by
    obtain ⟨h3, h4⟩ := Subgroup.mem_inf.1 hn
    refine Subgroup.mem_inf.2 ⟨?_, mul_mem (mul_mem hx h4) (inv_mem hx)⟩
    rw [mem_killSubgroup_iff, ← hJ, ← mem_killSubgroup_iff] at h3 ⊢
    exact conj_mem_killSubgroup_closureIdentityIdeal (fun s hs => mul_mem (mul_mem hx hs) (inv_mem hx)) h3
  have hNi : ((N.relIndex Γ : ℕ) : k) ≠ 0 := fun h => by
    obtain ⟨m, hm⟩ := Subgroup.relIndex_dvd_of_le_left Γ hΔN
    exact hidx (by rw [hm, Nat.cast_mul, h, zero_mul])
  rw [isGCompletelyReducible_iff_of_vanishingIdeal_eq hv]
  exact ⟨isGCompletelyReducible_of_normalises hred inf_le_right hN, isGCompletelyReducible_of_relIndex_ne_zero hred inf_le_right hN hNi⟩

end GroupScheme
end AlgebraicGeometry
