import AlgGroups.Structure.Products.CommutingDimension
import AlgGroups.Structure.SimpleFactors.ProjectionFixed

/-! # Splitting Lie algebras of central products

At a step adjoining a simple factor X, its central Lie algebra is
zero. The Lie algebra of the other factors lies in the fixed space
of X, so adding these two Lie algebras gives a direct sum. Compare
dimensions to prove surjectivity. -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "𝓘" X:max => vanishingIdeal k A X
local notation:max "𝓛" X:max => pointDerivationKill (k := k) (𝓘 X)

private theorem lie_closure_Ad (X : Subgroup (Pt A)) [hn : X.Normal] (g : Pt A)
    {D : PointDerivation k A} (hD : D ∈ 𝓛 X) : Ad g D ∈ 𝓛 X := by
  intro a ha
  rw [Ad_apply]
  apply hD
  intro x hx
  have he := AlgHom.congr_fun (comp_conjAlgEquiv x g) a
  change x.ofConv (conjAlgEquiv g a) = (g * x * g⁻¹).ofConv a at he
  exact he.trans (ha _ (hn.conj_mem x hx g))

private theorem fixed_Ad (X : Subgroup (Pt A)) [hn : X.Normal] (g : Pt A)
    {D : PointDerivation k A} (hD : D ∈ lieFixed X) : Ad g D ∈ lieFixed X := by
  intro x hx
  rw [← Ad_mul_apply',show x * g = g * (g⁻¹ * x * g⁻¹⁻¹) by group,Ad_mul_apply',
    hD _ (hn.conj_mem x hx g⁻¹)]

variable [IsAlgClosed k] [Algebra.FiniteType k A]

private theorem lie_dim (X : Subgroup (Pt A)) :
    Module.finrank k (𝓛 X) = algDim (A ⧸ 𝓘 X) := by
  rw [← (pointDerivationQuotEquiv (k := k) (𝓘 X)).finrank_eq,algDim_eq_finrank_pointDerivation]

theorem lie_finite (X : Subgroup (Pt A)) (hX : (X : Set (Pt A)).Finite) : 𝓛 X = ⊥ := by
  have : Finite X := hX.to_subtype
  have : Nontrivial (A ⧸ 𝓘 X) := (vanishingIdealLift k A X X.one_mem).toRingHom.domain_nontrivial
  let f : (A ⧸ 𝓘 X) →ₗ[k] (X → k) :=
    LinearMap.pi (fun x => (vanishingIdealLift k A X x.2).toLinearMap)
  have hi : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    exact eq_zero_of_forall_vanishingIdealLift k A X fun x hx => congrFun ha ⟨x,hx⟩
  have : Module.Finite k (A ⧸ 𝓘 X) := Module.Finite.of_injective f hi
  rw [← Submodule.finrank_eq_zero,lie_dim,algDim_eq_zero_iff_moduleFinite (k := k)]
  infer_instance

private theorem lie_sup (X Y : Subgroup (Pt A)) [IsDomain (A ⧸ 𝓘 X)] [IsDomain (A ⧸ 𝓘 Y)]
    (hc : Y ≤ centralizer X) (hd : 𝓛 X ⊓ lieFixed X = ⊥) :
    IsDomain (A ⧸ 𝓘 (X ⊔ Y)) ∧ 𝓛 X ⊔ 𝓛 Y = 𝓛 (X ⊔ Y) := by
  have hx : X ≤ centralizer Y := fun x hx => mem_centralizer_iff.mpr fun y hy =>
    (mem_centralizer_iff.mp (hc hy) x hx).symm
  obtain ⟨hdom,hbound⟩ := product_dim X Y (hx.trans (centralizer_le_normalizer _))
  have hf : 𝓛 Y ≤ lieFixed X := fun _ hD _ hg =>
    Ad_eq_self_of_forall_commute (fun _ hy => mem_centralizer_iff.mp (hc hy) _ hg) hD
  have hzero : 𝓛 X ⊓ 𝓛 Y = ⊥ := eq_bot_iff.mpr ((inf_le_inf_left _ hf).trans hd.le)
  refine ⟨hdom,Submodule.eq_of_le_of_finrank_le (sup_le ?_ ?_) ?_⟩
  · exact pointDerivationKill_anti (fun _ ha x hx => ha x (mem_sup_left hx))
  · exact pointDerivationKill_anti (fun _ ha y hy => ha y (mem_sup_right hy))
  · have he := Submodule.finrank_sup_add_finrank_inf_eq (𝓛 X) (𝓛 Y)
    rw [hzero,Submodule.finrank_eq_zero.mpr rfl,add_zero] at he
    rw [he,lie_dim,lie_dim,lie_dim]
    exact hbound

theorem lie_fixed_sup (X Y H : Subgroup (Pt A)) [X.Normal]
    [IsDomain (A ⧸ 𝓘 X)] [IsDomain (A ⧸ 𝓘 Y)]
    (hc : Y ≤ centralizer X) (hd : 𝓛 X ⊓ lieFixed X = ⊥) :
    IsDomain (A ⧸ 𝓘 (X ⊔ Y)) ∧
      𝓛 (X ⊔ Y) ⊓ lieFixed H ≤ (𝓛 X ⊓ lieFixed H) ⊔ (𝓛 Y ⊓ lieFixed H) := by
  obtain ⟨hdom,hs⟩ := lie_sup X Y hc hd
  refine ⟨hdom,?_⟩
  rw [← hs]
  rintro D ⟨hD,hfix⟩
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hD
  have hy' : y ∈ lieFixed X := fun _ hg =>
    Ad_eq_self_of_forall_commute (fun _ hz => mem_centralizer_iff.mp (hc hz) _ hg) hy
  have h : x ∈ lieFixed H := by
    intro g hg
    have he := hfix g hg
    rw [map_add] at he
    have hm : Ad g x - x ∈ 𝓛 X ⊓ lieFixed X := by
      refine ⟨Submodule.sub_mem _ (lie_closure_Ad X g hx) hx, ?_⟩
      rw [show Ad g x - x = y - Ad g y by rw [sub_eq_sub_iff_add_eq_add,he,add_comm]]
      exact Submodule.sub_mem _ hy' (fixed_Ad X g hy')
    rw [hd,Submodule.mem_bot,sub_eq_zero] at hm
    exact hm
  refine Submodule.mem_sup.mpr ⟨x,⟨hx,h⟩,y,⟨hy,?_⟩,rfl⟩
  intro g hg
  have he := hfix g hg
  rw [map_add,h g hg,add_right_inj] at he
  exact he

end AlgebraicGeometry.GroupScheme
