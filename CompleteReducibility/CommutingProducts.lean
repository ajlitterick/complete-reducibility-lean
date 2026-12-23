/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.UnipotentCentraliser

/-!
# Products of commuting `G`-completely reducible subgroups

Let `G = Spec A` be a connected reductive group over an algebraically closed field `k`. Write `(∗)` for the assertion that products of commuting closed
`G`-cr subgroups are `G`-cr (`CommutingProductGCR`; `CommutingConnectedProductGCR` for connected subgroups).

* `commutingProductGCR_of_connected`: `(∗)` for connected subgroups implies `(∗)`.
  With `A = C_G(C_G(X))` and `B = C_G(C_G(Y))`, the subgroup `N = A°B°` is closed, normal in `AB`,
  `G`-cr by `(∗)` for connected subgroups, and `[AB : N]` divides `[A : A°][B : B°]`, which is
  prime to `p`; every parabolic containing `XY` contains `AB`.
* `isReductive_quotient_vanishingIdeal_centraliser`: `C_G(X)` is reductive for `G`-cr `X`.
* `isGCompletelyReducible_map_pull_of_centraliser`: `C_G(X)`-cr implies `G`-cr.
* `isGCompletelyReducible_quotient_of_commutingProductGCR`: if `(∗)` holds for `G` and `X` is
  `G`-cr, then a closed subgroup `Y ≤ C_G(X)` that is `G`-cr is `C_G(X)`-cr.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

section Commuting

variable [IsDomain A]

/-- **From connected to arbitrary commuting subgroups**. Let `G = Spec A` be connected reductive and suppose that the product of any
two commuting connected closed `G`-cr subgroups is `G`-cr. Then the product of any two commuting
closed `G`-cr subgroups is `G`-cr. The proof uses BMR 2005, Thm. 3.10 and Cor. 3.17, BMR 2008, Cor. 3.7(ii), and
`cast_relIndex_doubleCentraliser_ne_zero`. -/
theorem commutingProductGCR_of_connected (hred : IsReductive k (Spec[k] A))
    (hconn : CommutingConnectedProductGCR k A) : CommutingProductGCR k A := by
  intro KX KY _ _ hXY hX hY
  set φ := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  set X := killSubgroup (k := k) KX
  set Y := killSubgroup (k := k) KY
  set Xc := Subgroup.centralizer (X : Set (WithConv (A →ₐ[k] k)))
  set Yc := Subgroup.centralizer (Y : Set (WithConv (A →ₐ[k] k)))
  set DA := Subgroup.centralizer (Xc : Set (WithConv (A →ₐ[k] k)))
  set DB := Subgroup.centralizer (Yc : Set (WithConv (A →ₐ[k] k)))
  set IA := centraliserIdentityIdeal k A (Xc : Set (WithConv (A →ₐ[k] k)))
  set IB := centraliserIdentityIdeal k A (Yc : Set (WithConv (A →ₐ[k] k)))
  set A0 := killSubgroup (k := k) IA
  set B0 := killSubgroup (k := k) IB
  -- `A` and `B` commute
  have hYXc : Y ≤ Xc := fun y hy =>
    Subgroup.mem_centralizer_iff.2 fun x hx => (hXY x hx y hy).eq
  have hAYc : DA ≤ Yc := fun a ha =>
    Subgroup.mem_centralizer_iff.2 fun y hy => (Subgroup.mem_centralizer_iff.1 ha y (hYXc hy))
  have hAB : ∀ a ∈ DA, ∀ b ∈ DB, Commute a b := fun a ha b hb =>
    Subgroup.mem_centralizer_iff.1 hb a (hAYc ha)
  have hA0 : A0 ≤ DA := fun x hx =>
    mem_centraliser_of_killsIdeal_centraliserIdentityIdeal ((mem_killSubgroup_iff _ _).1 hx)
  have hB0 : B0 ≤ DB := fun x hx =>
    mem_centraliser_of_killsIdeal_centraliserIdentityIdeal ((mem_killSubgroup_iff _ _).1 hx)
  -- `A°` and `B°` are `G`-cr
  have hDA := isGCompletelyReducible_doubleCentraliser hred KX hX
  have hDB := isGCompletelyReducible_doubleCentraliser hred KY hY
  have hA0cr : IsGCompletelyReducible k A (A0.map φ.toMonoidHom) := by
    have hDA' := hDA
    rw [← killSubgroup_centraliserSetIdeal] at hDA'
    refine normalSubgroupGCROfGCR hred _ IA ?_ ?_ hDA'
    · rw [killSubgroup_centraliserSetIdeal]; exact hA0
    · intro h hh n hn
      rw [killSubgroup_centraliserSetIdeal] at hh
      exact conj_mem_killSubgroup_centraliserIdentityIdeal hh hn
  have hB0cr : IsGCompletelyReducible k A (B0.map φ.toMonoidHom) := by
    have hDB' := hDB
    rw [← killSubgroup_centraliserSetIdeal] at hDB'
    refine normalSubgroupGCROfGCR hred _ IB ?_ ?_ hDB'
    · rw [killSubgroup_centraliserSetIdeal]; exact hB0
    · intro h hh n hn
      rw [killSubgroup_centraliserSetIdeal] at hh
      exact conj_mem_killSubgroup_centraliserIdentityIdeal hh hn
  -- `N = A°B°` is `G`-cr and closed
  have hNcr : IsGCompletelyReducible k A ((A0 ⊔ B0).map φ.toMonoidHom) :=
    hconn IA IB (fun x hx y hy => hAB x (hA0 hx) y (hB0 hy)) hA0cr hB0cr
  have hNcl : killSubgroup (k := k) (vanishingIdeal k A (A0 ⊔ B0)) = A0 ⊔ B0 :=
    le_antisymm (killSubgroup_vanishingIdeal_sup_le IA IB) (le_killSubgroup_vanishingIdeal _)
  -- the index `[AB : N]` is a unit in `k`
  have hidxA := cast_relIndex_doubleCentraliser_ne_zero hred KX hX
  have hidxB := cast_relIndex_doubleCentraliser_ne_zero hred KY hY
  have hdvd : (A0 ⊔ B0).relIndex (DA ⊔ DB) ∣ A0.relIndex DA * B0.relIndex DB :=
    relIndex_sup_dvd_mul_of_commute hAB
  have hidx : (((A0 ⊔ B0).relIndex (DA ⊔ DB) : ℕ) : k) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hdvd
    have : ((A0.relIndex DA * B0.relIndex DB : ℕ) : k) = 0 := by
      rw [hm, Nat.cast_mul, h0, zero_mul]
    rw [Nat.cast_mul] at this
    exact mul_ne_zero hidxA hidxB this
  have hidx0 : (A0 ⊔ B0).relIndex (DA ⊔ DB) ≠ 0 := fun h => hidx (by rw [h, Nat.cast_zero])
  have hNH : A0 ⊔ B0 ≤ DA ⊔ DB := sup_le_sup hA0 hB0
  -- `AB` is closed
  have hHcl : killSubgroup (k := k) (vanishingIdeal k A (DA ⊔ DB)) = DA ⊔ DB := by
    refine le_antisymm ?_ (le_killSubgroup_vanishingIdeal _)
    refine killSubgroup_vanishingIdeal_le_of_relIndex_ne_zero (vanishingIdeal k A (A0 ⊔ B0)) ?_ ?_
    · rw [hNcl]; exact hNH
    · rw [hNcl]; exact hidx0
  -- `N` is normal in `AB`
  have hnorm : ∀ h ∈ DA ⊔ DB, ∀ n ∈ A0 ⊔ B0, h * n * h⁻¹ ∈ A0 ⊔ B0 := by
    have hconj : ∀ g ∈ (DA : Set (WithConv (A →ₐ[k] k))) ∪ DB,
        A0 ⊔ B0 ≤ (A0 ⊔ B0).comap (MulAut.conj g).toMonoidHom := by
      intro g hg
      refine sup_le ?_ ?_ <;> intro x hx <;> rw [Subgroup.mem_comap] <;>
        change g * x * g⁻¹ ∈ A0 ⊔ B0
      · rcases hg with hg | hg
        · exact Subgroup.mem_sup_left (conj_mem_killSubgroup_centraliserIdentityIdeal hg hx)
        · rw [((hAB x (hA0 hx) g hg).symm).eq, mul_inv_cancel_right]
          exact Subgroup.mem_sup_left hx
      · rcases hg with hg | hg
        · rw [(hAB g hg x (hB0 hx)).eq, mul_inv_cancel_right]
          exact Subgroup.mem_sup_right hx
        · exact Subgroup.mem_sup_right (conj_mem_killSubgroup_centraliserIdentityIdeal hg hx)
    intro h hh
    rw [Subgroup.sup_eq_closure] at hh
    refine Subgroup.closure_induction'' (p := fun g _ => ∀ n ∈ A0 ⊔ B0, g * n * g⁻¹ ∈ A0 ⊔ B0)
      (fun g hg n hn => hconj g hg hn) (fun g hg n hn => ?_) (fun n hn => ?_)
      (fun a b _ _ ha hb n hn => ?_) hh
    · have hg' : g⁻¹ ∈ (DA : Set (WithConv (A →ₐ[k] k))) ∪ DB := by
        rcases hg with hg | hg
        · exact Or.inl (inv_mem hg)
        · exact Or.inr (inv_mem hg)
      exact hconj g⁻¹ hg' hn
    · rwa [one_mul, inv_one, mul_one]
    · rw [show a * b * n * (a * b)⁻¹ = a * (b * n * b⁻¹) * a⁻¹ by group]
      exact ha _ (hb n hn)
  -- `AB` is `G`-cr
  have hHcr : IsGCompletelyReducible k A ((DA ⊔ DB).map φ.toMonoidHom) := by
    have h := gcrOfNormalGCRFiniteQuotient k A hred (vanishingIdeal k A (DA ⊔ DB)) (vanishingIdeal k A (A0 ⊔ B0))
      (by rw [hNcl, hHcl]; exact hNH) (by rw [hNcl, hHcl]; exact hnorm)
      (by rw [hNcl, hHcl]; exact hidx) (by rw [hNcl]; exact hNcr)
    rwa [hHcl] at h
  -- every parabolic containing `XY` contains `AB`
  intro c hc
  have hXYP : X ⊔ Y ≤ parSubgroup k k c := fun z hz =>
    (mem_dynamicParabolic_mapMulEquiv_iff k A c z).1 (hc ⟨z, hz, rfl⟩)
  have hAP := doubleCentraliser_le_parSubgroup hred hX c (le_sup_left.trans hXYP)
  have hBP := doubleCentraliser_le_parSubgroup hred hY c (le_sup_right.trans hXYP)
  obtain ⟨L, hL, hHL⟩ := hHcr c (by
    rintro _ ⟨z, hz, rfl⟩
    exact (mem_dynamicParabolic_mapMulEquiv_iff k A c z).2 (sup_le hAP hBP hz))
  refine ⟨L, hL, le_trans (Subgroup.map_mono ?_) hHL⟩
  refine sup_le (fun x hx => Subgroup.mem_sup_left ?_) (fun y hy => Subgroup.mem_sup_right ?_)
  · exact Subgroup.mem_centralizer_iff.2 fun z hz => (Subgroup.mem_centralizer_iff.1 hz x hx).symm
  · exact Subgroup.mem_centralizer_iff.2 fun z hz => (Subgroup.mem_centralizer_iff.1 hz y hy).symm

end Commuting

section Centraliser

attribute [local instance] isHopfIdeal_comap_mk

variable (K_X : Ideal A) [K_X.IsHopfIdeal k]

local notation "IM" => vanishingIdeal k A
  (Subgroup.centralizer (killSubgroup (k := k) K_X : Set (WithConv (A →ₐ[k] k))))
local notation "pullM" => kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k)
  (vanishingIdeal k A
    (Subgroup.centralizer (killSubgroup (k := k) K_X : Set (WithConv (A →ₐ[k] k))))))

/-- **`C_G(X)` is reductive for `G`-cr `X`** (BMR 2005, Cor. 3.17 and §2.4). Let `G` be reductive
and `X = killSubgroup K_X` be `G`-cr. Then `M = C_G(X) = Spec (A ⧸ I(C_G(X)))` is reductive: its
identity component `C_G(X)°` is reductive (`isReductive_centraliserIdentity`). -/
theorem isReductive_quotient_vanishingIdeal_centraliser
    (hred : IsReductive k (Spec[k] A))
    (hX : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K_X).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsReductive k (Spec[k] (A ⧸ IM)) := by
  have h := isReductive_centraliserIdentity hred hX
  have key : ∀ (I I' : Ideal A) [I.IsHopfIdeal k] [I'.IsHopfIdeal k], I = I' →
      IsReductive k (Spec[k] (A ⧸ I)) →
        IsReductive k (Spec[k] (A ⧸ I')) := by
    intro I I' _ _ e hI
    subst e
    exact hI
  exact isReductive_quotient_of_isReductive_identityComponent _
    (key _ _ (centraliserIdentityIdeal_eq_closureIdentityIdeal _ _ _) h)

/-- **`C_G(X)`-cr implies `G`-cr** (Bate–Martin–Röhrle 2008, Cor. 3.10, proved here from
`CompleteReducibility.NormaliserProduct` and BMR 2005, Thm. 3.10). Let `G` be reductive,
`X = killSubgroup K_X` `G`-cr, and `M = C_G(X) = Spec (A ⧸ I(C_G(X)))`, assumed reductive. If
`Y ≤ M(k)` is `M`-completely reducible then `Y` is `G`-completely reducible. -/
theorem isGCompletelyReducible_map_pull_of_centraliser (hred : IsReductive k (Spec[k] A))
    (hM : IsReductive k (Spec[k] (A ⧸ IM)))
    (hX : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K_X).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (Y : Subgroup (WithConv ((A ⧸ IM) →ₐ[k] k)))
    (hY : IsGCompletelyReducible k (A ⧸ IM)
      (Y.map (Spec.mapMulEquiv (R := k) (S := A ⧸ IM) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Y.map pullM).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
  have hXY := isGCompletelyReducible_sup_of_normaliser IM hred hM _ hX
    (vanishingIdeal_centraliser_le_centraliserIdentityIdeal K_X)
    (fun m x hx => by rw [(commute_pull_centraliser K_X m x hx).eq, mul_inv_cancel_right]; exact hx)
    Y hY
  refine isGCompletelyReducible_of_normalises hred le_sup_right ?_ hXY
  intro z hz n hn
  exact conj_mem_of_mem_sup_of_commute (fun x hx y hy => by
    obtain ⟨m, -, rfl⟩ := hy
    exact (commute_pull_centraliser K_X m x hx).symm) hz hn

/-- **`G`-cr implies `C_G(X)`-cr under `(∗)`**. Let `G` be
reductive and assume `(∗)`: products of commuting closed `G`-cr subgroups are `G`-cr. Let
`X = killSubgroup K_X` be `G`-cr and `M = C_G(X)`. If a closed subgroup `Y = killSubgroup K'` of
`M` is `G`-completely reducible, then it is `M`-completely reducible. -/
theorem isGCompletelyReducible_quotient_of_commutingProductGCR (hstar : CommutingProductGCR k A)
    (hred : IsReductive k (Spec[k] A))
    (hX : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K_X).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (K' : Ideal (A ⧸ IM)) [K'.IsHopfIdeal k]
    (hY : IsGCompletelyReducible k A
      (((killSubgroup (k := k) K').map pullM).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k (A ⧸ IM)
      ((killSubgroup (k := k) K').map (Spec.mapMulEquiv (R := k) (S := A ⧸ IM) (T := k)).toMonoidHom) := by
  refine isGCompletelyReducible_of_sup_of_le_centraliser IM hred _
    (vanishingIdeal_centraliser_le_centraliserIdentityIdeal K_X)
    (fun m x hx => commute_pull_centraliser K_X m x hx) _ ?_
  rw [map_pull_killSubgroup] at hY ⊢
  refine hstar K_X _ (fun x hx y hy => ?_) hX hY
  rw [← map_pull_killSubgroup] at hy
  obtain ⟨m, -, rfl⟩ := hy
  exact (commute_pull_centraliser K_X m x hx).symm

end Centraliser

end GroupScheme
end AlgebraicGeometry
