/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Lie.TwoRootFixed

/-!
# Commuting root subgroups and normalised subgroups of reductive groups

`k = k̄`, `G = Spec A` connected affine algebraic group.

* `isReductive_of_normalised`: a connected closed subgroup `K` of `G` normalised by a connected
  reductive subgroup `J ≥ K` is reductive (`R_u(K)` is normalised by `J`).
* `zsmul_add_zsmul_notMem_rootSet_of_orthogonal`: if `⟨α, δ^∨⟩ = 0` and `α + δ` is not a root, then
  no `i α + j δ` with `i, j > 0` is a root (descend along the `δ`-string).
* `commute_rootPt_of_orthogonal`, `commute_rootPt_neg_of_orthogonal`: hence `U_α` commutes with
  `U_{±δ}` if moreover `α - δ` is not a root.

The product of two commuting connected reductive subgroups is treated in
`CompleteReducibility/CommutingReductive.lean`. The characteristic is arbitrary.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]

/-- **A connected normal subgroup of a connected reductive group is reductive**, for closed
subgroups `K = Spec (A ⧸ K) ≤ J = Spec (A ⧸ J)` of `G = Spec A`. -/
theorem isReductive_of_normalised (J K : Ideal A) [J.IsHopfIdeal k] [K.IsHopfIdeal k]
    [IsDomain (A ⧸ J)] [IsDomain (A ⧸ K)] (hJK : J ≤ K)
    (hJ : IsReductive k (Spec[k] (A ⧸ J)))
    (hnorm : ∀ h ∈ killSubgroup (k := k) J, ∀ x ∈ killSubgroup (k := k) K,
      h * x * h⁻¹ ∈ killSubgroup (k := k) K) :
    IsReductive k (Spec[k] (A ⧸ K)) := by
  set R := unipotentRadicalIdealOf (k := k) K with hR
  have hRdom : IsDomain (A ⧸ R) := isDomain_quotient_unipotentRadicalIdealOf K
  have hN : ∀ h x : WithConv (A →ₐ[k] k), KillsIdeal k A J h → KillsIdeal k A R x →
      KillsIdeal k A R (h * x * h⁻¹) := by
    intro h x hh hx
    have hval : ∀ (y : WithConv (A →ₐ[k] k)) (a : A),
        y.ofConv (conjAlgEquiv h a) = (h * y * h⁻¹).ofConv a := fun y a =>
      AlgHom.congr_fun (comp_conjAlgEquiv y h) a
    have hle : K ≤ Ideal.comap (conjAlgEquiv h).toRingHom K := by
      intro a ha
      have h1 : conjAlgEquiv h a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          rw [hval]
          exact (mem_killSubgroup_iff K _).mp
            (hnorm h ((mem_killSubgroup_iff J h).mpr hh) y hy) a ha
      rw [vanishingIdeal_killSubgroup] at h1
      exact h1
    have hge : Ideal.comap (conjAlgEquiv h).toRingHom K ≤ K := by
      intro a ha
      have h1 : a ∈ vanishingIdeal k A (killSubgroup (k := k) K) :=
        (mem_vanishingIdeal_iff k A _ _).mpr fun y hy => by
          have h2 := hnorm h⁻¹ (inv_mem ((mem_killSubgroup_iff J h).mpr hh)) y hy
          have h3 := (mem_killSubgroup_iff K _).mp h2 _ (show conjAlgEquiv h a ∈ K from ha)
          rw [hval] at h3
          have e : h * (h⁻¹ * y * h⁻¹⁻¹) * h⁻¹ = y := by group
          rwa [e] at h3
      rwa [vanishingIdeal_killSubgroup] at h1
    have heq : Ideal.comap (conjAlgEquiv h).toRingHom K = K := le_antisymm hge hle
    have hi : (Ideal.comap (conjAlgEquiv h).toRingHom K).IsHopfIdeal k := by
      rw [heq]; infer_instance
    have hrd : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv h).toRingHom K) := by
      rw [heq]; infer_instance
    have hc := unipotentRadicalIdealOf_comap_conjAlgEquiv (k := k) h K
    rw [unipotentRadicalIdealOf_congr (k := k) heq] at hc
    intro a ha
    rw [← hval]
    exact hx _ (hc.le ha)
  have hle := unipotentRadicalIdealOf_le (hJK.trans (le_unipotentRadicalIdealOf K))
    (isUnipotent_unipotentRadicalIdealOf (k := k) K) hN
  rw [(isReductive_iff_unipotentRadicalIdealOf_eq (k := k) J).mp hJ] at hle
  exact (isReductive_iff_unipotentRadicalIdealOf_eq (k := k) K).mpr
    (le_antisymm (fun a ha => killsIdeal_one (k := k) R a ha) hle)

section Orthogonal

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- If `γ ≠ δ` are roots with `⟨γ, δ^∨⟩ > 0`, then `γ - δ` is a root. -/
theorem sub_mem_rootSet_of_coroot_pos {γ δ : CharLattice k I} (hγ : γ ∈ rootSet I hT.isTorus)
    (hδ : δ ∈ rootSet I hT.isTorus) (hne : γ ≠ δ)
    (hpos : 0 < (weylRootDatum I hred hT).coroot δ γ) : γ - δ ∈ rootSet I hT.isTorus := by
  have : Module.Finite ℤ (CharLattice k I) := moduleFinite_charLattice I hT.isTorus
  let D := weylRootDatum I hred hT
  have : Module.Free ℤ (CharLattice k I) := free_charLattice I hT.isTorus
  have : Finite (WeylGroup k I) := finite_weylGroup I hT.isTorus
  have : Finite D.Φ := D.finite
  let P := D.toRootDatum
  let i : D.Φ := ⟨γ, hγ⟩
  let j : D.Φ := ⟨δ, hδ⟩
  have hp : 0 < P.pairingIn ℤ i j := by
    have h := P.algebraMap_pairingIn ℤ i j
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_id] at h
    rw [h]; exact hpos
  obtain ⟨l, hl⟩ := P.root_sub_root_mem_of_pairingIn_pos hp
    (fun h => hne (congrArg Subtype.val h))
  have : l.1 = γ - δ := hl
  exact this ▸ l.2

/-- If `⟨α, δ^∨⟩ = 0` and `α + δ` is not a root, no `i α + j δ` (`i, j > 0`) is a root. -/
theorem zsmul_add_zsmul_notMem_rootSet_of_orthogonal {α δ : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (hδ : δ ∈ rootSet I hT.isTorus)
    (horth : (weylRootDatum I hred hT).coroot δ α = 0) (hsum : α + δ ∉ rootSet I hT.isTorus)
    {i : ℕ} (hi : 0 < i) (j : ℕ) :
    (i : ℤ) • α + ((j + 1 : ℕ) : ℤ) • δ ∉ rootSet I hT.isTorus := by
  have h2 : (weylRootDatum I hred hT).coroot δ δ = 2 := (weylRootDatum I hred hT).coroot_self hδ
  have h2' : (weylRootDatum I hred hT).coroot α α = 2 := (weylRootDatum I hred hT).coroot_self hα
  have hstep : ∀ j : ℕ, (i : ℤ) • α + ((j + 1 : ℕ) : ℤ) • δ ∈ rootSet I hT.isTorus →
      (i : ℤ) • α + (j : ℤ) • δ ∈ rootSet I hT.isTorus := by
    intro j h
    have hc : (weylRootDatum I hred hT).coroot δ ((i : ℤ) • α + ((j + 1 : ℕ) : ℤ) • δ) =
        2 * (j + 1) := by
      rw [map_add, map_zsmul, map_zsmul, horth, h2]; push_cast; simp; ring
    have hne : (i : ℤ) • α + ((j + 1 : ℕ) : ℤ) • δ ≠ δ := by
      intro e
      rw [e, h2] at hc
      have hj : j = 0 := by omega
      subst hj
      have e' : (i : ℤ) • α = 0 := by simpa using e
      have := congrArg ((weylRootDatum I hred hT).coroot α) e'
      rw [map_zsmul, h2', map_zero, smul_eq_mul] at this
      omega
    have := sub_mem_rootSet_of_coroot_pos I hred hT h hδ hne (by rw [hc]; omega)
    convert this using 1
    push_cast
    module
  induction j with
  | zero =>
    intro h
    have h0 := hstep 0 h
    have h0' : (i : ℤ) • α ∈ rootSet I hT.isTorus := by simpa using h0
    have hi1 : i = 1 := by
      rcases eq_or_eq_neg_of_mem_rootSet_of_zsmul_eq' I hred hT hα h0' one_ne_zero
        (one_zsmul _) with e | e
      all_goals
        have := congrArg ((weylRootDatum I hred hT).coroot α) e
        simp only [map_zsmul, map_neg, h2', smul_eq_mul] at this
        omega
    subst hi1
    exact hsum (by simpa using h)
  | succ j ih => exact fun h => ih (hstep _ h)

/-- **Orthogonal roots whose sum is not a root have commuting root subgroups.** -/
theorem commute_rootPt_of_orthogonal {α δ : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (hδ : δ ∈ rootSet I hT.isTorus)
    (horth : (weylRootDatum I hred hT).coroot δ α = 0) (hsum : α + δ ∉ rootSet I hT.isTorus)
    (a b : k) : Commute (rootPt I hred hT hα a) (rootPt I hred hT hδ b) := by
  have h2 : (weylRootDatum I hred hT).coroot δ δ = 2 := (weylRootDatum I hred hT).coroot_self hδ
  have h := commutator_rootPt_eq_one I hred hT hα hδ
    (by rintro rfl; omega)
    (fun e => by
      have := congrArg ((weylRootDatum I hred hT).coroot δ) e
      rw [map_neg, h2, horth] at this
      omega)
    (fun i j hi hj => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      exact zsmul_add_zsmul_notMem_rootSet_of_orthogonal I hred hT hα hδ horth hsum hi j) a b
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- **Orthogonal roots whose difference is not a root**: `U_α` commutes with `U_{-δ}`. -/
theorem commute_rootPt_neg_of_orthogonal {α δ : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (hδ : δ ∈ rootSet I hT.isTorus)
    (horth : (weylRootDatum I hred hT).coroot δ α = 0) (hsub : α - δ ∉ rootSet I hT.isTorus)
    (a b : k) :
    Commute (rootPt I hred hT hα a) (rootPt I hred hT (neg_mem_rootSet I hred hT hδ) b) := by
  have h2 : (weylRootDatum I hred hT).coroot δ δ = 2 := (weylRootDatum I hred hT).coroot_self hδ
  have hα' := neg_mem_rootSet I hred hT hα
  have horth' : (weylRootDatum I hred hT).coroot δ (-α) = 0 := by rw [map_neg, horth, neg_zero]
  have hsum' : -α + δ ∉ rootSet I hT.isTorus := fun h => hsub (by
    have := neg_mem_rootSet I hred hT h
    rwa [show -(-α + δ) = α - δ by abel] at this)
  have h := commutator_rootPt_eq_one I hred hT hα (neg_mem_rootSet I hred hT hδ)
    (fun e => by
      have := congrArg ((weylRootDatum I hred hT).coroot δ) e
      rw [map_neg, h2, horth] at this
      omega)
    (fun e => by
      have := congrArg ((weylRootDatum I hred hT).coroot δ) e
      rw [map_neg, map_neg, h2, horth] at this
      omega)
    (fun i j hi hj hm => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      refine zsmul_add_zsmul_notMem_rootSet_of_orthogonal I hred hT hα' hδ horth' hsum' hi j ?_
      have := neg_mem_rootSet I hred hT hm
      convert this using 1
      push_cast
      module) a b
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

end Orthogonal

end GroupScheme
end AlgebraicGeometry
