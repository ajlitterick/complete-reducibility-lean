import AlgGroups.LinearAlgebra.Classical.Transport
import AlgGroups.Structure.SimpleFactors.Projection

/-! # Linear groups and their connected components in the classical model -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation "L" => GLHopf k (Fin d)

variable (e : W ≃ₗ[k] (Fin d → k))

omit [IsAlgClosed k] in
/-- The full linear group on \(W\), in the chosen coordinates. -/
def coord : Pt L ≃* (W ≃ₗ[k] W) :=
  (GLHopf.pointsEquiv k k (Fin d)).trans
    ((Matrix.GeneralLinearGroup.toLin.trans
      (LinearMap.GeneralLinearGroup.generalLinearEquiv k _)).trans (rebase e.symm))

/-- The subgroup, expressed as affine points via the chosen coordinates. -/
def points (S : Subgroup (W ≃ₗ[k] W)) : Subgroup (Pt L) :=
  S.comap (coord e).toMonoidHom

/-- The identity component of the Zariski closure. -/
def component (S : Subgroup (W ≃ₗ[k] W)) : Subgroup (W ≃ₗ[k] W) :=
  (V (closureIdentityIdeal (points e S))).map (coord e).toMonoidHom

lemma mem_component {S : Subgroup (W ≃ₗ[k] W)} {g : W ≃ₗ[k] W} :
    g ∈ component e S ↔ (coord e).symm g ∈ V (closureIdentityIdeal (points e S)) := by
  refine ⟨?_, fun h => ⟨_, h, (coord e).apply_symm_apply g⟩⟩
  rintro ⟨a,ha,rfl⟩
  rw [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
  exact ha

lemma component_mono {S T : Subgroup (W ≃ₗ[k] W)} (hle : S ≤ T) :
    component e S ≤ component e T := by
  apply Subgroup.map_mono
  intro x hx
  rw [mem_killSubgroup_iff] at hx ⊢
  exact fun a ha => hx a
    (closureIdentityIdeal_anti (show points e S ≤ points e T from fun _ h => hle h) ha)

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
