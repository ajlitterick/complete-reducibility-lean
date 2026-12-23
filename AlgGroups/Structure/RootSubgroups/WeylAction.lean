/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.RootSubgroups.WeylConj
import AlgGroups.Structure.Tori.CocharImage

/-!
# The action of `N_G(T)(k)` on the root subgroups

`k` is an algebraically closed field, `G = Spec A` a connected reductive group and
`T = Spec (A ⧸ I)` a maximal torus. For `n ∈ N_G(T)(k)` with Weyl class `w` and a root `α`
(here `w • α` is the root `n⁻¹`-twisted action of `W(G, T)` on `X(T)`):

* `comap_conjAlgEquiv_rootLeviIdeal`: `n C_α n⁻¹ = C_{w α}`.
* `comap_conjAlgEquiv_rootSubgroupIdeal_smul`: **`n U_α n⁻¹ = U_{w α}`** as closed subgroups.
* `exists_conj_rootPt_smul`: **`n x_α(u) n⁻¹ = x_{wα}(c u)`** for some `c ∈ kˣ`.
* `map_Ad_pdWeightSpace_smul`: **`Ad(n) 𝔤_α = 𝔤_{wα}`**.

These generalise `comap_conjAlgEquiv_rootSubgroupIdeal` and `exists_conj_rootPt_eq` (the case
`w α = -α`, `n ∈ C_α`).
-/

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

namespace GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k]

section WeylAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]

/-- `n C_α n⁻¹ = C_{w α}`: in the convention of `comap_conjAlgEquiv_rootSubgroupIdeal`,
`comap conj_n C_α = C_{w α}`. -/
theorem comap_conjAlgEquiv_rootLeviIdeal (hT : IsMaxTorusIdeal k A I) (α : CharLattice k I)
    (n : normaliserPoints k I) :
    Ideal.comap (conjAlgEquiv n.1).toRingHom (rootLeviIdeal I hT α) =
      rootLeviIdeal I hT ((QuotientGroup.mk n : WeylGroup k I) • α) := by
  have _ : IsDomain (A ⧸ I) := hT.isDomain
  obtain ⟨hc₁, -, hroot₁, -⟩ := rootLeviCochar_spec I hT ((QuotientGroup.mk n : WeylGroup k I) • α)
  obtain ⟨hc₂, -, hroot₂, -⟩ := rootLeviCochar_spec I hT α
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT n _ hc₂
  rw [rootLeviIdeal, rootLeviIdeal, ← dynamicLeviIdeal_cocharConj]
  refine (dynamicLeviIdeal_eq_dynamicLeviIdeal_iff I hT.isTorus _ _ hσ hc₁).mpr ?_
  intro β hβ
  rw [hroot₁ β hβ, hσeq, weylGroup_smul_cocharLattice_apply]
  have hβ' : (QuotientGroup.mk n : WeylGroup k I)⁻¹ • β ∈ rootSet I hT.isTorus :=
    smul_mem_rootSet I hT.isTorus _ hβ
  rw [hroot₂ _ hβ']
  set w : WeylGroup k I := QuotientGroup.mk n
  constructor
  · rintro ⟨m, l, hm, h⟩
    refine ⟨m, l, hm, ?_⟩
    have := congrArg (DistribSMul.toAddMonoidHom (CharLattice k I) w) h
    simpa only [map_zsmul, DistribSMul.toAddMonoidHom_apply, smul_inv_smul] using this
  · rintro ⟨m, l, hm, h⟩
    refine ⟨m, l, hm, ?_⟩
    have := congrArg (DistribSMul.toAddMonoidHom (CharLattice k I) w⁻¹) h
    simpa only [map_zsmul, DistribSMul.toAddMonoidHom_apply, inv_smul_smul] using this

variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)
include hred

/-- **`n U_α n⁻¹ = U_{w α}`** for any `n ∈ N_G(T)(k)` with Weyl class `w`: in the convention of
`comap_conjAlgEquiv_rootSubgroupIdeal`, `comap conj_n I_{U_α} = I_{U_{wα}}`. -/
theorem comap_conjAlgEquiv_rootSubgroupIdeal_smul {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (n : normaliserPoints k I) :
    Ideal.comap (conjAlgEquiv n.1).toRingHom (rootSubgroupIdeal I hT α) =
      rootSubgroupIdeal I hT ((QuotientGroup.mk n : WeylGroup k I) • α) := by
  set w : WeylGroup k I := QuotientGroup.mk n with hw
  have hα' : w • α ∈ rootSet I hT.isTorus := smul_mem_rootSet I hT.isTorus w hα
  set J := rootLeviIdeal I hT α with hJ
  set J' := rootLeviIdeal I hT (w • α) with hJ'
  have hJred : IsReductive k (Spec[k] (A ⧸ J)) :=
    (isReductive_dynamicLevi hred (rootLeviCochar I hT α)).2
  have hJ'red : IsReductive k (Spec[k] (A ⧸ J')) :=
    (isReductive_dynamicLevi hred (rootLeviCochar I hT (w • α))).2
  set lam := rootCochar I hT α
  have hlam := rootCochar_factors I hT α
  have hlamJ := cocharFactorsThrough_rootLeviIdeal I hT α hlam
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT n lam hlam
  set σl := cocharConj n.1 lam
  have hσJ := cocharFactorsThrough_rootLeviIdeal I hT (w • α) hσ
  have hcomap : Ideal.comap (conjAlgEquiv n.1).toRingHom (J ⊔ dynamicParabolicIdeal k A lam) =
      J' ⊔ dynamicParabolicIdeal k A σl := by
    rw [comap_conjAlgEquiv_sup, hJ, comap_conjAlgEquiv_rootLeviIdeal, dynamicParabolicIdeal_cocharConj]
  obtain ⟨hH₁, hR₁, e₁⟩ := sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf J hJred lam hlamJ
  obtain ⟨hH₂, hR₂, e₂⟩ := sup_dynamicUnipotentIdeal_eq_unipotentRadicalIdealOf J' hJ'red σl hσJ
  have hH₃ : (Ideal.comap (conjAlgEquiv n.1).toRingHom
      (J ⊔ dynamicParabolicIdeal k A lam)).IsHopfIdeal k := hcomap ▸ hH₂
  have hR₃ : _root_.IsReduced (A ⧸ Ideal.comap (conjAlgEquiv n.1).toRingHom
      (J ⊔ dynamicParabolicIdeal k A lam)) := hcomap ▸ hR₂
  have hpos : 0 < cocharLatticeOf I σl hσ (w • α) := by
    rw [hσeq, weylGroup_smul_cocharLattice_apply, inv_smul_smul]
    exact rootCochar_pos I hT hα.1
  calc Ideal.comap (conjAlgEquiv n.1).toRingHom (rootSubgroupIdeal I hT α)
      = Ideal.comap (conjAlgEquiv n.1).toRingHom
          (unipotentRadicalIdealOf (k := k) (J ⊔ dynamicParabolicIdeal k A lam)) := by
        rw [← e₁]; rfl
    _ = unipotentRadicalIdealOf (k := k) (Ideal.comap (conjAlgEquiv n.1).toRingHom
          (J ⊔ dynamicParabolicIdeal k A lam)) :=
        (unipotentRadicalIdealOf_comap_conjAlgEquiv n.1 _).symm
    _ = unipotentRadicalIdealOf (k := k) (J' ⊔ dynamicParabolicIdeal k A σl) :=
        unipotentRadicalIdealOf_congr hcomap
    _ = J' ⊔ dynamicUnipotentIdeal k A σl := e₂.symm
    _ = rootSubgroupIdeal I hT (w • α) :=
        rootSubgroupIdealOf_eq_rootSubgroupIdeal I hred hT hα' σl hσ hpos

/-- **`Ad(n) 𝔤_α = 𝔤_{wα}`.** -/
theorem map_Ad_pdWeightSpace_smul {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (n : normaliserPoints k I) :
    (pdWeightSpace I hT.isTorus α).map (Ad n.1).toLinearMap =
      pdWeightSpace I hT.isTorus ((QuotientGroup.mk n : WeylGroup k I) • α) := by
  have hα' := smul_mem_rootSet I hT.isTorus (QuotientGroup.mk n : WeylGroup k I) hα
  rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hα,
    map_Ad_pointDerivationKill, comap_conjAlgEquiv_rootSubgroupIdeal_smul I hred hT hα n,
    pointDerivationKill_rootSubgroupIdeal I hred hT hα']

/-- Points version: `n U_α(k) n⁻¹ ⊆ U_{wα}(k)`. -/
theorem killsIdeal_conj_rootSubgroupIdeal_smul {α : CharLattice k I}
    (hα : α ∈ rootSet I hT.isTorus) (n : normaliserPoints k I) {x : WithConv (A →ₐ[k] k)}
    (hx : KillsIdeal k A (rootSubgroupIdeal I hT α) x) :
    KillsIdeal k A (rootSubgroupIdeal I hT ((QuotientGroup.mk n : WeylGroup k I) • α))
      (n.1 * x * n.1⁻¹) := by
  rw [← comap_conjAlgEquiv_rootSubgroupIdeal_smul I hred hT hα n,
    killsIdeal_comap_conjAlgEquiv_iff]
  have e : n.1⁻¹ * (n.1 * x * n.1⁻¹) * n.1 = x := by group
  rwa [e]

/-- **`n x_α(u) n⁻¹ = x_{wα}(c u)`** for some `c ∈ kˣ` (depending on `n`, `α`). -/
theorem exists_conj_rootPt_smul {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus)
    (n : normaliserPoints k I) :
    ∃ c : k, c ≠ 0 ∧ ∀ u : k, n.1 * rootPt I hred hT hα u * n.1⁻¹ =
      rootPt I hred hT (smul_mem_rootSet I hT.isTorus (QuotientGroup.mk n : WeylGroup k I) hα)
        (c * u) := by
  set w : WeylGroup k I := QuotientGroup.mk n with hw
  have hα' : w • α ∈ rootSet I hT.isTorus := smul_mem_rootSet I hT.isTorus w hα
  set lam := rootCochar I hT α
  have hlam := rootCochar_factors I hT α
  obtain ⟨hσ, hσeq⟩ := exists_cocharConj_cocharLatticeOf I hT n lam hlam
  set σl := cocharConj n.1 lam
  set m := cocharLatticeOf I lam hlam α with hm
  have hmpos : 0 < m := rootCochar_pos I hT hα.1
  have hm' : cocharLatticeOf I σl hσ (w • α) = m := by
    rw [hσeq, weylGroup_smul_cocharLattice_apply, inv_smul_smul]
  have hU : ∀ u : k, KillsIdeal k A (rootSubgroupIdeal I hT (w • α))
      (n.1 * rootPt I hred hT hα u * n.1⁻¹) := fun u =>
    killsIdeal_conj_rootSubgroupIdeal_smul I hred hT hα n (killsIdeal_rootPt I hred hT hα u)
  choose f hf using fun u => exists_rootPt_eq_of_killsIdeal I hred hT hα' (hU u)
  have hhom : ∀ (r : kˣ) (u : k), f ((r : k) ^ m * u) = (r : k) ^ m * f u := by
    intro r u
    apply rootPt_injective I hred hT hα'
    have e1 : rootPt I hred hT hα ((r : k) ^ m * u) =
        cocharEval (k := k) lam r * rootPt I hred hT hα u * (cocharEval (k := k) lam r)⁻¹ := by
      rw [torusPt_mul_rootPt_mul_inv I hred hT hα _ (cocharEval_kills I lam hlam r),
        torusPtChar_cocharEval I lam hlam r α]
    have e2 : cocharEval (k := k) σl r * rootPt I hred hT hα' (f u) *
        (cocharEval (k := k) σl r)⁻¹ = rootPt I hred hT hα' ((r : k) ^ m * f u) := by
      rw [torusPt_mul_rootPt_mul_inv I hred hT hα' _ (cocharEval_kills I σl hσ r),
        torusPtChar_cocharEval I σl hσ r (w • α), hm']
    have e3 : cocharEval (k := k) σl r = n.1 * cocharEval (k := k) lam r * n.1⁻¹ :=
      cocharEval_cocharConj _ _ _
    rw [← hf, ← e2, e3, ← hf, e1]
    group
  have hf0 : f 0 = 0 := by
    apply rootPt_injective I hred hT hα'
    rw [← hf, rootPt_zero, rootPt_zero, mul_one, mul_inv_cancel]
  have hf1 : f 1 ≠ 0 := by
    intro h0
    have h1 := hf 1
    rw [h0, rootPt_zero] at h1
    have h2 : rootPt I hred hT hα 1 = rootPt I hred hT hα 0 := by
      rw [rootPt_zero]
      calc rootPt I hred hT hα 1 = n.1⁻¹ * (n.1 * rootPt I hred hT hα 1 * n.1⁻¹) * n.1 := by
            group
        _ = 1 := by rw [h1]; group
    exact one_ne_zero (rootPt_injective I hred hT hα h2)
  refine ⟨f 1, hf1, fun u => ?_⟩
  rw [hf]
  congr 1
  by_cases hu : u = 0
  · rw [hu, hf0, mul_zero]
  · obtain ⟨r, hr⟩ := exists_units_zpow_eq hmpos (Units.mk0 u hu)
    have h := hhom r 1
    rw [hr, Units.val_mk0, mul_one] at h
    rw [h, mul_comm]

end WeylAction

end GroupScheme

end AlgebraicGeometry
