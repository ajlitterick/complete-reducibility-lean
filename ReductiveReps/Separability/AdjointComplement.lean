import AlgGroups.Structure.Lie.Separability.Basic
import ReductiveReps.Clifford

/-! # Extracting a reductive pair and semisimplicity of Lie K from that of Lie G -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u v w
namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {V : Type v} [AddCommGroup V] [Module k V] {G : Type w} [Group G]
local notation:max "Pt" => WithConv (A →ₐ[k] k)
local notation:max "L" => PointDerivation k A

private theorem ad_complement (ρ : Representation k G V)
    (i : G →* Pt) (H : Subgroup G) (e : V ≃ₗ[k] L)
    (he : ∀ g x, e (ρ g x) = Ad (i g) (e x))
    (hss : (ρ.restrict H).IsSemisimpleRepresentation)
    (W : Submodule k L) (hw : AdStable (H.map i) W) :
    ∃ U, IsCompl W U ∧ AdStable (H.map i) U := by
  let S : Subrepresentation (ρ.restrict H) :=
    { toSubmodule := W.comap e.toLinearMap
      apply_mem_toSubmodule := by
        intro g x hx
        change e (ρ g.val x) ∈ W
        rw [he]
        exact hw _ ⟨_,g.2,rfl⟩ _ hx }
  obtain ⟨T,h⟩ := hss.exists_isCompl S
  refine ⟨T.toSubmodule.map e.toLinearMap,?_,?_⟩
  · have h₁ : S.toSubmodule ⊓ T.toSubmodule = ⊥ :=
      congrArg Subrepresentation.toSubmodule h.inf_eq_bot
    have h₂ : S.toSubmodule ⊔ T.toSubmodule = ⊤ :=
      congrArg Subrepresentation.toSubmodule h.sup_eq_top
    have heq : S.toSubmodule.map e.toLinearMap = W :=
      Submodule.map_comap_eq_self (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top)
    rw [← heq,isCompl_iff,disjoint_iff,codisjoint_iff,
      ← Submodule.map_inf _ e.injective,← Submodule.map_sup,h₁,h₂,Submodule.map_bot,
      Submodule.map_top,LinearMap.range_eq_top.mpr e.surjective]
    exact ⟨rfl,rfl⟩
  · rintro _ ⟨g,hg,rfl⟩ _ ⟨x,hx,rfl⟩
    exact ⟨_,T.apply_mem_toSubmodule ⟨g,hg⟩ hx,he g x⟩

theorem pair_of_semisimple_ad (ρ : Representation k G V)
    (i : G →* Pt) (H : Subgroup G) (e : V ≃ₗ[k] L)
    (he : ∀ g x, e (ρ g x) = Ad (i g) (e x))
    (hss : (ρ.restrict H).IsSemisimpleRepresentation)
    (K : Ideal A) (hK : AdStable (H.map i) (pointDerivationKill (k := k) K)) :
    IsReductivePairFor K (H.map i) ∧ IsSemisimpleAd K (H.map i) := by
  have h := ad_complement ρ i H e he hss
  obtain ⟨U,hu,hs⟩ := h _ hK
  refine ⟨⟨U,hu.symm,hs⟩,?_⟩
  intro W hw hW
  obtain ⟨Y,hY,hy⟩ := h W hW
  refine ⟨Y ⊓ pointDerivationKill (k := k) K,hY.disjoint.mono_right inf_le_left,?_,?_⟩
  · rw [← sup_inf_assoc_of_le _ hw,hY.sup_eq_top,top_inf_eq]
  · exact fun g hg x hx => ⟨hy g hg x hx.1,hK g hg x hx.2⟩

end AlgebraicGeometry.GroupScheme
