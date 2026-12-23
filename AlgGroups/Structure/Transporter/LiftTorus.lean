/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Transporter.Lift
import AlgGroups.Structure.Lie.SubtorusWeights

/-!
# The lifting lemma in a Levi subgroup, with weights of a torus

`mem_lieCentraliserRed_of_subtorus_weight_gap`: the lifting lemma `mem_lieCentraliserRed_of_weight_gap`
(`AlgGroups.Structure.Transporter.Lift`) applied in the Levi subgroup `M = L_G(γ₁)` of a cocharacter
`γ₁`, with the gap hypothesis phrased through the weights of a torus `S` through which `γ₁` and `c`
factor.
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
variable {I_T I_S : Ideal A} [I_T.IsHopfIdeal k] [I_S.IsHopfIdeal k] [IsDomain (A ⧸ I_S)]

/-- **Lifting lemma in the Levi `M = L_G(γ₁)`, torus form**.
Let `G = Spec A` be reductive, possibly disconnected. Let `γ₁`, `c` factor through the torus
`S ≤ T`, `J ≤ L_G(c) ∩ L_G(γ₁)`, and `v ∈ Lie(G)^J` of `S`-weight `χ'` with `⟨χ', γ₁⟩ = 0` and
`⟨χ', c⟩ = s > 0`. If no weight `ψ` of `S` with `⟨ψ, γ₁⟩ = 0` has `⟨ψ, c⟩ = j s` with `j ≥ p`,
then `v ∈ Lie(C_G(J)_red)`. -/
theorem mem_lieCentraliserRed_of_subtorus_weight_gap (p : ℕ) [CharP k p] (hp : 0 < p)
    (hred : IsReductive k (Spec[k] A))
    (hT : IsTorus k (Spec[k] (A ⧸ I_T))) (hle : I_T ≤ I_S)
    (hS : IsTorus k (Spec[k] (A ⧸ I_S)))
    (γ₁ c : Cocharacter k (Spec[k] A))
    (hγ₁ : CocharFactorsThrough I_S γ₁) (hc : CocharFactorsThrough I_S c)
    (J : Subgroup (WithConv (A →ₐ[k] k))) (hJ : J ≤ leviSubgroup k k c)
    (hJ1 : J ≤ leviSubgroup k k γ₁) {χ' : CharLattice k I_S} (s : ℕ) (hs : 0 < s)
    (hχ'1 : cocharLatticeOf I_S γ₁ hγ₁ χ' = 0) (hχ'c : cocharLatticeOf I_S c hc χ' = s)
    (hgap : ∀ ψ : CharLattice k I_S, cocharLatticeOf I_S γ₁ hγ₁ ψ = 0 → ∀ j : ℕ, p ≤ j →
      cocharLatticeOf I_S c hc ψ = ((j * s : ℕ) : ℤ) → pdWeightSpace I_S hS ψ = ⊥)
    {v : PointDerivation k A} (hv : v ∈ lieFixed J ⊓ pdWeightSpace I_S hS χ') :
    v ∈ lieCentraliserRed J := by
  obtain ⟨hvJ, hvS⟩ := hv
  have : _root_.IsReduced A := isReduced_of_isReductive hred
  have : _root_.IsReduced (A ⧸ dynamicLeviIdeal k A γ₁) :=
    isReduced_of_isReductive (isReductive_dynamicLevi_of_isReductive hred γ₁)
  have hvc : v ∈ dynWeightSpace c s := by
    simpa [hχ'c] using mem_dynWeightSpace_of_mem_pdWeightSpace I_S hS c hc hvS
  have hv1 : v ∈ dynWeightSpace γ₁ 0 := by
    simpa [hχ'1] using mem_dynWeightSpace_of_mem_pdWeightSpace I_S hS γ₁ hγ₁ hvS
  refine mem_lieCentraliserRed_of_weight_gap c p hp (dynamicLeviIdeal k A γ₁)
    (cocharFactorsThrough_dynamicLeviIdeal_of_torus I_S hS hγ₁ hc) J hJ
    (fun g hg => (killsIdeal_levi_iff k g).mpr (hJ1 hg)) s hs
    ⟨⟨hvJ, ?_⟩, hvc⟩ ?_
  · rw [pointDerivationKill_sup]
    exact ⟨mem_lieLevi_of_mem_dynWeightSpace_zero hv1,
      mem_lieUni_of_mem_dynWeightSpace_pos (by exact_mod_cast hs) hvc⟩
  · intro j hj
    rw [inf_comm, pointDerivationKill_dynamicLeviIdeal_inf_dynWeightSpace_subtorus hT hle γ₁ c
      hγ₁ hc, eq_bot_iff]
    refine iSup_le fun α => iSup_le fun ⟨h1, hcα⟩ => ?_
    by_cases hα : pdWeightSpace I_T hT α = ⊥
    · rw [hα]
    have hjs : ((j * s : ℕ) : ℤ) ≠ 0 := by
      have : 0 < j * s := Nat.mul_pos (by omega) hs
      exact_mod_cast this.ne'
    have hψ0 : subtorusRes k I_T I_S hle α ≠ 0 := by
      intro h; rw [h, map_zero] at hcα; exact hjs hcα.symm
    have hα0 : α ≠ 0 := by rintro rfl; exact hψ0 (map_zero _)
    have hsub : pdWeightSpace I_T hT α ≤ pdWeightSpace I_S hS (subtorusRes k I_T I_S hle α) := by
      rw [pdWeightSpace_subtorusRes_eq_iSup I_T I_S hle hT hS hψ0]
      exact le_iSup₂_of_le α ⟨hα0, hα⟩ (le_iSup_of_le rfl le_rfl)
    rw [hgap _ h1 j hj hcα] at hsub
    exact hsub

end GroupScheme
end AlgebraicGeometry
