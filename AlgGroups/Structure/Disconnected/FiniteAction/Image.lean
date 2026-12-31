import AlgGroups.Structure.Disconnected.FiniteAction.Basic

/-! # The field action on a closed image, in coordinates over the algebraic closure -/

open Subgroup
universe u v w

namespace AlgebraicGeometry.GroupScheme.FiniteOrbitAction

variable {Γ : Type v} {G : Type u} {Q : Type w} [Group Γ] [Group G] [Group Q]
  (ρ : FiniteOrbitAction Γ G) (i : Q →* G) (hi : Function.Injective i)
  (hs : ρ.Stable i.range)

include hi hs in
theorem exists_induced : ∃ σ : FiniteOrbitAction Γ Q,
    ∀ γ x, i (σ.act γ x) = ρ.act γ (i x) := by
  have h (γ : Γ) (x : Q) : ∃ y, i y = ρ.act γ (i x) := hs γ _ ⟨x,rfl⟩
  choose t ht using h
  let f (γ : Γ) : Q →* Q := {
    toFun := t γ
    map_one' := hi (by rw [ht,map_one,map_one])
    map_mul' x y := hi (by rw [ht,map_mul,map_mul,map_mul,ht,ht]) }
  refine ⟨⟨f,fun x => hi ((ht _ _).trans (ρ.one _)),?_,?_⟩,ht⟩
  · intro γ δ x
    apply hi
    change i (t (γ * δ) x) = i (t γ (t δ x))
    rw [ht,ht,ht,ρ.mul]
  · intro x
    refine ((ρ.finite (i x)).preimage (Set.injOn_of_injective hi)).subset ?_
    rintro _ ⟨γ,rfl⟩
    exact ⟨γ,(ht γ x).symm⟩

end AlgebraicGeometry.GroupScheme.FiniteOrbitAction
