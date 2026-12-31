import ReductiveReps.Weights.BlockEmbedding
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Families

/-! # Closed immersions of the one-dimensional centralisers -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

attribute [local instance] gaFinite gaDomain

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation "L" => GLHopf k (Fin d)

variable [Nontrivial W]

/-- The Gₘ parametrisation is an isomorphism onto a closed subgroup. -/
theorem torus_embedding (e : X ≃ₗ[k] (Fin d → k)) (a : (W × W) ≃ₗ[k] X) :
    ∃ f : L →ₐc[k] GmHopf k, Function.Surjective f ∧
      ∀ g, coord e (pull f g) = torus a (Gm.pointsEquiv k k g) := by
  obtain ⟨f,hf⟩ := coords_of_rational e (torus_rational a)
  rw [action_linear] at hf
  refine ⟨f,?_,hf⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hx
  have ht : LaurentPolynomial.T 1 ∈ f.toAlgHom.range := by
    refine coeff_mem e hf _ (l.comp ((LinearMap.fst k W W).comp a.symm.toLinearMap)) (a (x,0)) ?_
    intro g
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,torus_apply]
    simp [hl]
    rfl
  have hi : LaurentPolynomial.T (-1) ∈ f.toAlgHom.range := by
    refine coeff_mem e hf _ (l.comp ((LinearMap.snd k W W).comp a.symm.toLinearMap)) (a (0,x)) ?_
    intro g
    rw [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,torus_apply]
    simp only [LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply,
      LinearMap.snd_apply,map_smul,hl,smul_eq_mul,mul_one]
    rfl
  let u : f.toAlgHom.rangeˣ :=
    ⟨⟨_,ht⟩,⟨_,hi⟩,Subtype.ext (GmHopf.TUnit k).val_inv,Subtype.ext (GmHopf.TUnit k).inv_val⟩
  apply surj_range f (GmHopf.evalUnit k u)
  apply GmHopf.algHom_ext
  rw [AlgHom.comp_apply,GmHopf.evalUnit_T,zpow_one]
  rfl

/-- The additive group parametrisation is an isomorphism onto a closed subgroup. -/
theorem shear_embedding (e : (W × W) ≃ₗ[k] (Fin d → k)) :
    ∃ f : L →ₐc[k] GaHopf k, Function.Surjective f ∧
      ∀ g, coord e (pull f g) = shearHom W (Ga.pointsEquiv k k g) := by
  obtain ⟨f,hf⟩ := coords_of_rational e shear_rational
  rw [action_linear] at hf
  refine ⟨f,?_,hf⟩
  obtain ⟨x,hx⟩ := exists_ne (0 : W)
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one k hx
  have hx' : GaHopf.X k ∈ f.toAlgHom.range := by
    refine coeff_mem e hf _ (l.comp (LinearMap.snd k W W)) (x,0) ?_
    intro g
    change l (shear W (g.ofConv (GaHopf.X k)) (x,0)).2 = _
    simp [shear_apply,hl]
  apply surj_range f (GaHopf.aeval k ⟨_,hx'⟩)
  apply GaHopf.algHom_ext
  rw [AlgHom.comp_apply,GaHopf.aeval_X]
  rfl

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
