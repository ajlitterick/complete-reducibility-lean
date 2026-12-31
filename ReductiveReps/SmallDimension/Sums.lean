import Mathlib.RepresentationTheory.Intertwining
import ReductiveReps.Projection
import ReductiveReps.ScalarExtension

/-! # A representation spanned by two semisimple subrepresentations -/

open Representation
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k G V W E : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup E] [Module k E]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G E}

theorem semisimple_of_sum (hρ : ρ.IsSemisimpleRepresentation)
    (hσ : σ.IsSemisimpleRepresentation) (f : V →ₗ[k] E) (g : W →ₗ[k] E)
    (hf : ∀ x v, f (ρ x v) = τ x (f v)) (hg : ∀ x w, g (σ x w) = τ x (g w))
    (hs : ∀ e, ∃ v w, f v + g w = e) : τ.IsSemisimpleRepresentation := by
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule] at hρ hσ ⊢
  let a : ρ.IntertwiningMap τ := ⟨f,fun x => LinearMap.ext (hf x)⟩
  let b : σ.IntertwiningMap τ := ⟨g,fun x => LinearMap.ext (hg x)⟩
  let f' := IntertwiningMap.equivLinearMapAsModule ρ τ a
  let g' := IntertwiningMap.equivLinearMapAsModule σ τ b
  have he : LinearMap.range f' ⊔ LinearMap.range g' = ⊤ := by
    apply top_unique
    intro e _
    obtain ⟨v,w,h⟩ := hs e
    exact Submodule.mem_sup.mpr ⟨_,⟨v,rfl⟩,_,⟨w,rfl⟩,h⟩
  have hh := IsSemisimpleModule.sup (IsSemisimpleModule.range f') (IsSemisimpleModule.range g')
  rw [he] at hh
  exact Submodule.topEquiv.isSemisimpleModule_iff.mp hh

theorem semisimple_prod (hρ : ρ.IsSemisimpleRepresentation)
    (hσ : σ.IsSemisimpleRepresentation) : (ρ.prod σ).IsSemisimpleRepresentation :=
  semisimple_of_sum hρ hσ (LinearMap.inl k V W) (LinearMap.inr k V W)
    (fun x v => Prod.ext rfl (map_zero (σ x)).symm)
    (fun x w => Prod.ext (map_zero (ρ x)).symm rfl)
    (fun e => ⟨e.1,e.2,by simp⟩)

end AlgebraicGeometry.GroupScheme.BHMR
