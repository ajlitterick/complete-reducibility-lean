/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.SimpleFactors.Factors
import AlgGroups.Structure.Lie.SubtorusWeights

/-!
# Root spaces of a component lie in the Lie algebra of its simple factor

Let `G = Spec A` be connected reductive with maximal torus `T = Spec (A ⧸ I)`, `C` a component of
`Φ(G, T)` and `H_C = ⟨U_α : α ∈ C⟩` the simple factor (`Factors.lean`).

* `simpleFactorIdeal_le_rootSubgroupIdeal`: `U_α ≤ H_C` for `α ∈ C`, as ideals.
* `pdWeightSpace_le_pointDerivationKill_simpleFactorIdeal`: `𝔤_α = Lie U_α ≤ Lie H_C` for `α ∈ C`.
* `pdWeightSpace_subtorus_le_pointDerivationKill_simpleFactorIdeal`: for a subtorus `S ≤ T` and a
  nonzero weight `ψ` of `S` all of whose `T`-roots lie in `C`, `𝔤_ψ(S) ≤ Lie H_C`. It applies
  when every root in question lies in one component.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonObj

namespace AlgebraicGeometry
namespace GroupScheme

open PointDerivation

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
variable (hred : IsReductive k (Spec[k] A)) (hT : IsMaxTorusIdeal k A I)

/-- `U_α ≤ H_C` for a root `α` in the component `C`: `I(H_C) ≤ I(U_α)`. -/
theorem simpleFactorIdeal_le_rootSubgroupIdeal (C : GroupRootComponent I hred hT)
    {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hC : rootCompOf I hred hT hα = C) :
    simpleFactorIdeal I hred hT C ≤ rootSubgroupIdeal I hT α := by
  have _ : IsDomain (A ⧸ rootSubgroupIdeal I hT α) := isDomain_rootSubgroupIdeal I hT α
  apply le_of_forall_killsIdeal (k := k)
  intro g hg a ha
  obtain ⟨v, rfl⟩ := exists_rootPt_eq_of_killsIdeal I hred hT hα hg
  subst hC
  exact ha _ (rootPt_mem_simpleFactorPoints I hred hT hα v)

/-- **`𝔤_α ≤ Lie H_C`** for a root `α` in the component `C`. -/
theorem pdWeightSpace_le_pointDerivationKill_simpleFactorIdeal (C : GroupRootComponent I hred hT)
    {α : CharLattice k I} (hα : α ∈ rootSet I hT.isTorus) (hC : rootCompOf I hred hT hα = C) :
    pdWeightSpace I hT.isTorus α ≤ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) := by
  rw [← pointDerivationKill_rootSubgroupIdeal I hred hT hα]
  exact pointDerivationKill_anti (simpleFactorIdeal_le_rootSubgroupIdeal I hred hT C hα hC)

/-- **`V_1 ≤ Lie H_C`.** Let `S = Spec (A ⧸ I_S) ≤ T` be a subtorus and `ψ ≠ 0` a character of `S`
such that every root `α ∈ Φ(G, T)` restricting to `ψ` lies in `C`. Then
`𝔤_ψ(S) = ⨁_{res α = ψ} 𝔤_α ≤ Lie H_C`. -/
theorem pdWeightSpace_subtorus_le_pointDerivationKill_simpleFactorIdeal
    (C : GroupRootComponent I hred hT) (I_S : Ideal A) [I_S.IsHopfIdeal k] (hle : I ≤ I_S)
    (hS : IsTorus k (Spec[k] (A ⧸ I_S))) {ψ : CharLattice k I_S} (hψ : ψ ≠ 0)
    (hC : ∀ (α : CharLattice k I) (hα : α ∈ rootSet I hT.isTorus),
      subtorusRes k I I_S hle α = ψ → rootCompOf I hred hT hα = C) :
    pdWeightSpace I_S hS ψ ≤ pointDerivationKill (k := k) (simpleFactorIdeal I hred hT C) := by
  rw [pdWeightSpace_subtorusRes_eq_iSup I I_S hle hT.isTorus hS hψ]
  refine iSup₂_le fun α hα => iSup_le fun hres => ?_
  exact pdWeightSpace_le_pointDerivationKill_simpleFactorIdeal I hred hT C hα (hC α hα hres)

end GroupScheme
end AlgebraicGeometry
