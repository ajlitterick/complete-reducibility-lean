/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Subgroups.AffineClosedSubgroup
import CompleteReducibility.Hereditary
import CompleteReducibility.NormaliserProduct

/-!
# Complete reducibility of closed subgroups

The notions of `CompleteReducibility.GCR` and `CompleteReducibility.Hereditary` for the bundled closed subgroups
of `AlgGroups.Structure.Subgroups.AffineClosedSubgroup`.

* `H.IsGCR`: a closed subgroup `H` of `G` is `G`-completely reducible.
* `H.IsCRIn X`: a subgroup `X ≤ H(k)` of `G(k)` is `H`-completely reducible. Statements about subgroups of `H` can
  then be made inside `G(k)`, without changing the ambient group.
* `isCRIn_of_isReductivePair`, `isGCR_sup_of_isCRIn`, `isCRIn_of_isGCR_sup`: the results of `ReductivePair` and
  `NormaliserProduct` in this form.
* `H.IsGHereditary`, and `isGHereditary_iff`: `H` is `G`-hereditary iff it is reductive and every connected closed
  subgroup `X` of `H` is `H`-completely reducible exactly when it is `G`-completely reducible.
  `isGHereditary_iff_le` is the same with `X` a closed subgroup of `G` contained in `H`.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

namespace AffineClosedSubgroup

/-- The closed subgroup `H` of `G` is `G`-completely reducible. -/
def IsGCR (H : AffineClosedSubgroup k A) : Prop := GroupScheme.IsGCR H.points

/-- For `X ≤ H(k)`, a subgroup of `G(k)`: `X` is `H`-completely reducible. (If `X` is not contained in `H(k)` this is a
statement about `X ∩ H(k)`.) -/
def IsCRIn (H : AffineClosedSubgroup k A) (X : Subgroup (GPoints k A)) : Prop :=
  GroupScheme.IsGCR (X.comap H.incl)

lemma map_comap_incl {H : AffineClosedSubgroup k A} {X : Subgroup (GPoints k A)} (hX : X ≤ H.points) :
    (X.comap H.incl).map H.incl = X :=
  Subgroup.map_comap_eq_self (H.range_incl ▸ hX)

lemma isCRIn_map_incl {H : AffineClosedSubgroup k A} {Y : Subgroup (GPoints k (A ⧸ H.ideal))} :
    H.IsCRIn (Y.map H.incl) ↔ GroupScheme.IsGCR Y := by
  unfold IsCRIn
  rw [Subgroup.comap_map_eq_self_of_injective H.incl_injective]

/-- The closed subgroup `H` of `G` is `G`-hereditary. -/
def IsGHereditary (H : AffineClosedSubgroup k A) : Prop := GroupScheme.IsGHereditary k H.ideal

/-- `H` is `G`-hereditary iff it is reductive and, for every connected closed subgroup `X` of `H`, `X` is
`H`-completely reducible iff it is `G`-completely reducible. -/
theorem isGHereditary_iff [IsAlgClosed k] [Algebra.FiniteType k A] {H : AffineClosedSubgroup k A} :
    H.IsGHereditary ↔ H.IsReductive ∧
      ∀ X : AffineClosedSubgroup k (A ⧸ H.ideal), X.IsConnected → (X.IsGCR ↔ (H.mapIncl X).IsGCR) := by
  refine (GroupScheme.isGHereditary_iff k H.ideal).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h X hX
    have h1 := h X.points hX.isConnectedClosedPoints
    unfold IsGCR GroupScheme.IsGCR
    rw [points_mapIncl]
    exact h1
  · intro h X hX
    have h1 := h (closure X) (isConnected_closure hX)
    unfold IsGCR GroupScheme.IsGCR at h1
    rw [points_mapIncl, points_closure hX.1] at h1
    exact h1

/-- `H` is `G`-hereditary iff it is reductive and, for every connected closed subgroup `X` of `G` contained in `H`, `X`
is `H`-completely reducible iff it is `G`-completely reducible. -/
theorem isGHereditary_iff_le [IsAlgClosed k] [Algebra.FiniteType k A] {H : AffineClosedSubgroup k A} :
    H.IsGHereditary ↔ H.IsReductive ∧
      ∀ X : AffineClosedSubgroup k A, X ≤ H → X.IsConnected → (H.IsCRIn X.points ↔ X.IsGCR) := by
  refine (GroupScheme.isGHereditary_iff k H.ideal).trans (and_congr_right fun _ => ?_)
  constructor
  · intro h X hXH hX
    have hmap := map_comap_incl (points_mono hXH)
    have hc : IsConnectedClosedPoints (X.points.comap H.incl) := by
      refine (isConnectedClosedPoints_map_pull_iff H.ideal _).1 ?_
      change IsConnectedClosedPoints ((X.points.comap H.incl).map H.incl)
      rw [hmap]
      exact hX.isConnectedClosedPoints
    have h1 : GroupScheme.IsGCR (X.points.comap H.incl) ↔
        GroupScheme.IsGCR ((X.points.comap H.incl).map H.incl) := h _ hc
    rw [hmap] at h1
    exact h1
  · intro h Y hY
    have hc : IsConnectedClosedPoints (Y.map H.incl) :=
      (isConnectedClosedPoints_map_pull_iff H.ideal Y).2 hY
    have hcon := isConnected_closure hc
    have hpts : (closure (Y.map H.incl)).points = Y.map H.incl := points_closure hc.1
    have : IsDomain (A ⧸ (closure (Y.map H.incl)).ideal) := hcon
    have hle : closure (Y.map H.incl) ≤ H := by
      rw [le_iff_points_le, hpts, ← H.range_incl]
      exact Subgroup.map_le_range H.incl Y
    have h1 := h _ hle hcon
    unfold IsGCR at h1
    rw [hpts, isCRIn_map_incl] at h1
    exact h1

section Results

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- The closed connected subgroup `C_G(X)°`. -/
noncomputable def centraliserIdentity (X : Subgroup (GPoints k A)) : AffineClosedSubgroup k A :=
  of (centraliserIdentityIdeal k A (X : Set (GPoints k A)))

/-- `isGCompletelyReducible_of_isReductivePair`: for a reductive pair `(G, H)` and a subgroup `X ≤ H(k)`, if `X` is
`G`-completely reducible then it is `H`-completely reducible, assuming the dimension equality `UnipotentFixedDimEqLieFixed`. That
assumption cannot be dropped: it fails for `G₂` in characteristic `2` (see `GCRFiniteNotCRInReductivePairG2`). -/
theorem isCRIn_of_isReductivePair {H : AffineClosedSubgroup k A} {X : Subgroup (GPoints k A)}
    (hfix : UnipotentFixedDimEqLieFixed k A) (hG : GroupScheme.IsReductive k (Spec[k] A))
    [_root_.IsReduced (A ⧸ H.ideal)] (hpair : IsReductivePair (k := k) H.ideal)
    (hXH : X ≤ H.points) (hX : GroupScheme.IsGCR X) : H.IsCRIn X := by
  rw [← map_comap_incl hXH] at hX
  exact isGCompletelyReducible_of_isReductivePair H.ideal hfix hG hpair _ hX

/-- `isGCompletelyReducible_sup_of_normaliser`: let `X` be `G`-completely reducible and `M` reductive with
`C_G(X)° ≤ M ≤ N_G(X)`. If `Y ≤ M(k)` is `M`-completely reducible then `XY` is `G`-completely reducible. -/
theorem isGCR_sup_of_isCRIn {M : AffineClosedSubgroup k A} {X Y : Subgroup (GPoints k A)}
    (hG : GroupScheme.IsReductive k (Spec[k] A)) (hM : M.IsReductive)
    (hX : GroupScheme.IsGCR X) (hCM : centraliserIdentity X ≤ M)
    (hMN : M.points ≤ Subgroup.normalizer (X : Set (GPoints k A))) (hYM : Y ≤ M.points)
    (hY : M.IsCRIn Y) : GroupScheme.IsGCR (X ⊔ Y) := by
  rw [← map_comap_incl hYM]
  refine isGCompletelyReducible_sup_of_normaliser M.ideal hG hM X hX hCM (fun m x hx => ?_) _ hY
  have hm : M.incl m ∈ M.points := M.range_incl ▸ ⟨m, rfl⟩
  exact (Subgroup.mem_normalizer_iff.mp (hMN hm) x).mp hx

/-- `isGCompletelyReducible_of_sup_of_le_centraliser`: if `C_G(X)° ≤ M ≤ C_G(X)` and `XY` is `G`-completely reducible
for some `Y ≤ M(k)`, then `Y` is `M`-completely reducible. -/
theorem isCRIn_of_isGCR_sup {M : AffineClosedSubgroup k A} {X Y : Subgroup (GPoints k A)}
    (hG : GroupScheme.IsReductive k (Spec[k] A)) (hCM : centraliserIdentity X ≤ M)
    (hMC : M.points ≤ Subgroup.centralizer (X : Set (GPoints k A))) (hYM : Y ≤ M.points)
    (hXY : GroupScheme.IsGCR (X ⊔ Y)) : M.IsCRIn Y := by
  rw [← map_comap_incl hYM] at hXY
  refine isGCompletelyReducible_of_sup_of_le_centraliser M.ideal hG X hCM (fun m x hx => ?_) _ hXY
  have hm : M.incl m ∈ M.points := M.range_incl ▸ ⟨m, rfl⟩
  exact (Subgroup.mem_centralizer_iff.mp (hMC hm) x hx).symm

end Results

end AffineClosedSubgroup

end GroupScheme
end AlgebraicGeometry
