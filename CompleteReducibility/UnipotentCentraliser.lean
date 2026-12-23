/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.BorelTits
import CompleteReducibility.DisconnectedKempf
import AlgGroups.Structure.Borel.BorelCover

/-!
# Unipotent elements of the centraliser of a `G`-completely reducible subgroup

Let `G = Spec A` be a connected reductive group over `k = k̄` of characteristic `p ≥ 0`, and let `H`
be a `G`-completely reducible subgroup of `G(k)`. Then
every unipotent element of `C_G(H)` lies in `C_G(H)°`, and if `p > 0` then `p ∤ [C_G(H) : C_G(H)°]`.

* `killsIdeal_centraliserIdentityIdeal_of_isUnipotentPoint`: a unipotent `u ∈ C_G(H)` lies in
  `C_G(H)°`. Proof: `u` lies in a Borel subgroup `B` (`malleTestermanBorelCover`), so the closure `U` of
  `⟨u⟩` is a closed subgroup of `B_u`, hence unipotent; `H` normalises `U`, so Borel–Tits (`malleTestermanBorelTits`)
  gives `λ` with `U ≤ U_λ` and `H ≤ P_λ`; as `H` is `G`-cr we may take `H ≤ L_λ`, so `λ` centralises
  `H` and `u ∈ U_λ ∩ C_G(H) ⊆ C_G(H)°` (`killsIdeal_centraliserIdentityIdeal_of_mem_uniSubgroup`).
* `unipotent_mem_centraliserIdentity_and_not_dvd_relIndex`: both statements together.
* `isGCompletelyReducible_doubleCentraliser`: `C_G(C_G(H))` is `G`-completely reducible.
* `not_dvd_relIndex_doubleCentraliser`: `p ∤ [D : D°]` for `D = C_G(C_G(H))`.
-/

open CategoryTheory AlgebraicGeometry WithConv Polynomial
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry
namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

/-! ### Unipotent elements of `C_G(H)` and the index of `C_G(H)°` -/

section UnipotentIndex

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]

omit [Algebra.FiniteType k A] in
/-- Unipotence of a point of a closed subgroup `Spec (A ⧸ I)` may be checked in `G`. -/
private lemma isUnipotentPoint_of_kPointsPullHom_mk (I : Ideal A) [I.IsHopfIdeal k]
    {z : WithConv ((A ⧸ I) →ₐ[k] k)}
    (hz : IsUnipotentPoint (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z)) :
    IsUnipotentPoint z := by
  apply kPointsPullHom_mk_injective I
  have h := (jordan_map_bialgHom (Bialgebra.Quotient.mkBialgHom (R := k) I) z).2
  change kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z =
    jordanUnipotent (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I) z) at hz
  rw [hz]
  exact h

variable [IsDomain A]

/-- **Unipotent elements of `C_G(H)` lie in `C_G(H)°`**. Here `G = Spec A` is connected reductive and `H ≤ G(k)` is
`G`-completely reducible. -/
theorem killsIdeal_centraliserIdentityIdeal_of_isUnipotentPoint
    (hred : IsReductive k (Spec[k] A))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    {u : WithConv (A →ₐ[k] k)} (huH : u ∈ Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k))))
    (hu : IsUnipotentPoint u) :
    KillsIdeal k A (centraliserIdentityIdeal k A (H : Set (WithConv (A →ₐ[k] k)))) u := by
  classical
  -- `u` lies in a Borel subgroup `B` (Malle–Testerman 6.10)
  obtain ⟨I₀, hB₀, -⟩ := exists_borelIdeal_and_conjugate_le (k := k) (A := A)
  obtain ⟨x, hx⟩ := malleTestermanBorelCover k A I₀ hB₀ u
  set I_B : Ideal A := I₀.comap (conjAlgEquiv x⁻¹).toRingHom
  have hkB : ∀ y, KillsIdeal k A I_B y ↔ KillsIdeal k A I₀ (x * y * x⁻¹) := fun y => by
    rw [killsIdeal_comap_conjAlgEquiv_iff, inv_inv]
  have hBB : IsBorelIdeal k A I_B := hB₀.comap_bialgEquiv (conjBialgEquiv x⁻¹)
  obtain ⟨_, _, hBs, -⟩ := id hBB
  have huB : KillsIdeal k A I_B u := (hkB u).2 hx
  -- the unipotent points of `B` form a closed subgroup `B_u = Spec (A ⧸ I_u)`
  obtain ⟨_, -, hUk, -⟩ := unipotentPartIdeal_properties_of_solvable (k := k) (A := A ⧸ I_B) hBs
  set I_u : Ideal A := (unipotentPartIdeal k (A ⧸ I_B)).comap (Ideal.Quotient.mk I_B)
  have _ : I_u.IsHopfIdeal k := isHopfIdeal_comap_mk (k := k) I_B _
  have hBu : I_B ≤ I_u := fun a ha => Ideal.mem_comap.2 (by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 ha]
    exact Ideal.zero_mem _)
  have hu_unip : ∀ y, KillsIdeal k A I_u y → IsUnipotentPoint y := by
    intro y hy
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq I_B (fun a ha => hy a (hBu ha))
    exact isUnipotentPoint_kPointsPullHom _
      ((hUk z).1 ((killsIdeal_comap_mk_iff_pull I_B _ z).1 hy))
  have huu : KillsIdeal k A I_u u := by
    obtain ⟨z, rfl⟩ := exists_kPointsPullHom_mk_eq I_B huB
    exact (killsIdeal_comap_mk_iff_pull I_B _ z).2
      ((hUk z).2 (isUnipotentPoint_of_kPointsPullHom_mk I_B hu))
  -- `U` = closure of `⟨u⟩`: closed, unipotent, in `B`, normalised by `H`
  set Γ := Subgroup.zpowers u
  set J := vanishingIdeal k A Γ
  have hΓ : Γ ≤ killSubgroup (k := k) I_u :=
    Subgroup.zpowers_le.2 ((mem_killSubgroup_iff _ u).2 huu)
  have hJu : ∀ y, KillsIdeal k A J y → KillsIdeal k A I_u y := fun y hy =>
    (mem_killSubgroup_iff _ y).1
      (killSubgroup_vanishingIdeal_le hΓ ((mem_killSubgroup_iff _ y).2 hy))
  have huJ : KillsIdeal k A J u :=
    (mem_killSubgroup_iff _ u).1 (le_killSubgroup_vanishingIdeal Γ (Subgroup.mem_zpowers u))
  have hconj : ∀ g : WithConv (A →ₐ[k] k), Commute g u → ∀ y, KillsIdeal k A J y →
      KillsIdeal k A J (g * y * g⁻¹) := by
    intro g hg y hy
    have hΓg : ∀ z ∈ Γ, g * z * g⁻¹ ∈ Γ := by
      intro z hz
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
      have he : g * u ^ n * g⁻¹ = u ^ n := by
        rw [(hg.zpow_right n).eq, mul_inv_cancel_right]
      rw [he]
      exact hz
    exact CentreQuotient.killsIdeal_vanishingIdeal_conj _ _ hΓg _ hy
  have hHN : ∀ h ∈ H, ∀ y, KillsIdeal k A J y →
      KillsIdeal k A J (h * y * h⁻¹) ∧ KillsIdeal k A J (h⁻¹ * y * h) := by
    intro h hh y hy
    have hc : Commute h u := Subgroup.mem_centralizer_iff.1 huH h hh
    refine ⟨hconj h hc y hy, ?_⟩
    have h2 := hconj h⁻¹ hc.inv_left y hy
    rwa [inv_inv] at h2
  -- Borel–Tits (Malle–Testerman 17.10)
  obtain ⟨c, hcU, hcN⟩ := malleTestermanBorelTits k A hred J inferInstance (fun y hy => hu_unip y (hJu y hy))
    ⟨I_B, hBB, fun y hy a ha => hJu y hy a (hBu ha)⟩
  have hHP : H ≤ parSubgroup k k c := fun h hh => hcN h (hHN h hh)
  have huc : u ∈ uniSubgroup k k c := hcU u huJ
  -- `H` is `G`-cr: conjugate `c` by `v ∈ U_c` to get `H ≤ L_d`
  obtain ⟨v, hv, hvx⟩ := exists_uniSubgroup_conj_eq_limitMapPoints c hred hHP hH
  set d := cocharConj v⁻¹ c
  have hHL : H ≤ leviSubgroup k k d := fun y hy => by
    rw [mem_leviSubgroup_conj_iff, inv_inv, ← hvx y hy]
    exact limitMapPoints_mem_leviSubgroup c _
  have hud : u ∈ uniSubgroup k k d := by
    rw [mem_uniSubgroup_conj_iff, inv_inv]
    exact mul_mem (mul_mem hv huc) (inv_mem hv)
  have hcom := commute_cocharEval_of_le_leviSubgroup hHL
  exact killsIdeal_centraliserIdentityIdeal_of_mem_uniSubgroup (H : Set (WithConv (A →ₐ[k] k))) d
    (fun lam => Subgroup.mem_centralizer_iff.2 fun y hy => (hcom lam y hy).eq) hud huH

/-- **The index of `C_G(H)°` in `C_G(H)` is prime to `p`**, for
`G = Spec A` connected reductive and `H ≤ G(k)` `G`-completely reducible, `p = char k > 0`. -/
theorem not_dvd_relIndex_centraliserIdentity
    (hred : IsReductive k (Spec[k] A))
    {H : Subgroup (WithConv (A →ₐ[k] k))}
    (hH : IsGCompletelyReducible k A
      (H.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))
    (hp : ringChar k ≠ 0) :
    ¬ ringChar k ∣ (killSubgroup (k := k) (centraliserIdentityIdeal k A
        (H : Set (WithConv (A →ₐ[k] k))))).relIndex
      (Subgroup.centralizer (H : Set (WithConv (A →ₐ[k] k)))) := by
  set S := (H : Set (WithConv (A →ₐ[k] k)))
  set I := centraliserSetIdeal k A S
  rw [relIndex_centraliserIdentity_eq_index]
  refine not_dvd_index_identityComponent (B := A ⧸ I) hp fun y hy => ?_
  set pull := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hyC : pull y ∈ Subgroup.centralizer S := by
    rw [← killSubgroup_centraliserSetIdeal, mem_killSubgroup_iff]
    intro a ha
    change y.ofConv (Ideal.Quotient.mk I a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  exact (killsIdeal_comap_mk_iff_pull I _ y).1
    (killsIdeal_centraliserIdentityIdeal_of_isUnipotentPoint hred hH hyC
      (isUnipotentPoint_kPointsPullHom _ hy))

/-- **Unipotent elements of `C_G(H)` and the index of `C_G(H)°`.** Let `G = Spec A` be connected reductive and
`H = killSubgroup K` a closed `G`-completely reducible subgroup. Then every unipotent element of
`C_G(H)` lies in `C_G(H)°`, and if `p > 0` then `p ∤ [C_G(H) : C_G(H)°]`. -/
theorem unipotent_mem_centraliserIdentity_and_not_dvd_relIndex
    (hred : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (∀ g ∈ Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))),
        IsUnipotentPoint g →
        g ∈ killSubgroup (k := k)
          (centraliserIdentityIdeal k A (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))) ∧
      (ringChar k ≠ 0 →
        ¬ ringChar k ∣ (killSubgroup (k := k) (centraliserIdentityIdeal k A
            (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))).relIndex
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))))) :=
  ⟨fun _ hg hgu => (mem_killSubgroup_iff _ _).2
      (killsIdeal_centraliserIdentityIdeal_of_isUnipotentPoint hred hH hg hgu),
    not_dvd_relIndex_centraliserIdentity hred hH⟩

/-! ### The index of the double centraliser -/

omit [IsDomain A] in
/-- The double centraliser of a `G`-completely reducible subgroup is `G`-completely reducible. -/
theorem isGCompletelyReducible_doubleCentraliser
    (hred : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    IsGCompletelyReducible k A
      ((Subgroup.centralizer (Subgroup.centralizer
        (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) : Set (WithConv (A →ₐ[k] k)))).map
        (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) :=
  isGCompletelyReducible_centraliser hred (isGCompletelyReducible_centraliser hred hH)

/-- **`p ∤ [D : D°]`** for the double centraliser `D = C_G(C_G(H))` of a closed `G`-cr subgroup `H`: the previous result applied to `C_G(H)`, which is
`G`-cr. -/
theorem not_dvd_relIndex_doubleCentraliser
    (hred : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ringChar k ≠ 0 →
      ¬ ringChar k ∣ (killSubgroup (k := k) (centraliserIdentityIdeal k A
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k))))).relIndex
        (Subgroup.centralizer (Subgroup.centralizer
          (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) : Set (WithConv (A →ₐ[k] k)))) := by
  have h1 := isGCompletelyReducible_centraliser hred hH
  set S := (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k)))
  rw [← killSubgroup_centraliserSetIdeal S] at h1 ⊢
  exact not_dvd_relIndex_centraliserIdentity hred h1

/-- `[D : D°]` is a unit in `k`: finite, and prime to `p` if `p > 0`. -/
theorem cast_relIndex_doubleCentraliser_ne_zero
    (hred : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
    (hH : IsGCompletelyReducible k A
      ((killSubgroup (k := k) K).map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    (((killSubgroup (k := k) (centraliserIdentityIdeal k A
          (Subgroup.centralizer (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k))))).relIndex
        (Subgroup.centralizer (Subgroup.centralizer
          (killSubgroup (k := k) K : Set (WithConv (A →ₐ[k] k))) :
            Set (WithConv (A →ₐ[k] k)))) : ℕ) : k) ≠ 0 := by
  rw [Ne, ringChar.spec]
  by_cases hp : ringChar k = 0
  · rw [hp, zero_dvd_iff]
    exact relIndex_centraliserIdentity_ne_zero _
  · exact not_dvd_relIndex_doubleCentraliser hred K hH hp

end UnipotentIndex

end GroupScheme
end AlgebraicGeometry
