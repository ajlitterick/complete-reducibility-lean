import ReductiveReps.SmallDimension.Natural
import CompleteReducibility.MathlibBridge

/-! # Completely reducible image of an abstract semisimple representation -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
  {G V : Type*} [Group G] [AddCommGroup V] [Module k V]
local notation "A" => GLHopf k (Fin n)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "σ" => natural k n
local notation "pt" => Spec.mapMulEquiv (R := k) (S := A) (T := k)

theorem realise (ρ : Representation k G V) (e : V ≃ₗ[k] (Fin n → k)) :
    ∃ f : G →* Pt, ∀ g v, σ (f g) (e v) = e (ρ g v) := by
  let a (g : G) := LinearMap.GeneralLinearGroup.generalLinearEquiv k V (ρ.asGroupHom g)
  choose f hf using fun g => exists_natural (e.symm.trans ((a g).trans e))
  have he : ∀ g v, σ (f g) (e v) = e (ρ g v) := by
    intro g v
    rw [hf,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
    rfl
  have h1 : f 1 = 1 := by
    apply natural_injective
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [he,map_one,map_one]; rfl
  have hm (g h) : f (g * h) = f g * f h := by
    apply natural_injective
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := e.surjective x
    rw [he,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,he,he]
  exact ⟨⟨⟨f,h1⟩,hm⟩,he⟩

theorem cr_natural (Y : Subgroup Pt) (hy : ((σ).restrict Y).IsSemisimpleRepresentation) :
    IsGCompletelyReducible k A (Y.map (pt).toMonoidHom) := by
  let j := (GLHopf.pointsEquiv k k (Fin n)).toMonoidHom
  have hs : (GL.representation k (Y.map j)).IsSemisimpleRepresentation := by
    refine hy.of_same_operators (fun x => ⟨⟨_,x,x.2,rfl⟩,?_⟩) ?_
    · exact LinearMap.ext fun v => (natural_mulVec x.val v).symm
    · rintro ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,LinearMap.ext (natural_mulVec x)⟩
  have hc := (GL.isGCompletelyReducible_iff_isSemisimpleRepresentation _).mpr hs
  have hj : (GL.ofMatrix k).toMonoidHom.comp j = (pt).toMonoidHom := by
    ext y
    simp [j,GL.ofMatrix]
  rwa [Subgroup.map_map,hj] at hc

theorem cr_realise {ρ : Representation k G V} (h : ρ.IsSemisimpleRepresentation)
    (e : V ≃ₗ[k] (Fin n → k)) (f : G →* Pt) (hf : ∀ g v, σ (f g) (e v) = e (ρ g v)) :
    IsGCompletelyReducible k A (f.range.map (pt).toMonoidHom) := by
  apply cr_natural
  have he : Representation.IsSemisimpleRepresentation ((σ).comp f) := by
    refine h.of_injective e.symm.toLinearMap e.symm.injective ?_
    intro g x
    obtain ⟨v,rfl⟩ := e.surjective x
    change ρ g (e.symm (e v)) = e.symm (σ (f g) (e v))
    rw [hf,LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  refine he.of_same_operators (fun g => ⟨⟨_,g,rfl⟩,rfl⟩) ?_
  rintro ⟨_,g,rfl⟩
  exact ⟨g,rfl⟩

end AlgebraicGeometry.GroupScheme.BHMR
