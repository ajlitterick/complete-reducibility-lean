import AlgGroups.LinearAlgebra.Classical.OppositeScaling

/-! # The perfect pairing of two opposite totally isotropic summands -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

namespace SplitPair

variable {A : ClassicalForm k X} {a : (W × W) ≃ₗ[k] X} (h : SplitPair A a)

/-- The positive weight space of the scaling torus. -/
def plus (a : (W × W) ≃ₗ[k] X) : Submodule k X :=
  Submodule.orderIsoMapComap a (slope W (0 : k))

/-- The negative weight space of the scaling torus. -/
def minus (a : (W × W) ≃ₗ[k] X) : Submodule k X :=
  Submodule.orderIsoMapComap a (vertical k W W)

lemma compl (a : (W × W) ≃ₗ[k] X) : IsCompl (plus a) (minus a) :=
  (Submodule.orderIsoMapComap a).isCompl_iff.mp (slope_vertical _)

@[simp] lemma mem_plus {x : W × W} : a x ∈ plus a ↔ x.2 = 0 := by
  simp [plus, Submodule.mem_map_equiv]

@[simp] lemma mem_minus {x : W × W} : a x ∈ minus a ↔ x.1 = 0 := by
  simp [minus, Submodule.mem_map_equiv]

lemma plus_ne_bot [Nontrivial W] (a : (W × W) ≃ₗ[k] X) : plus a ≠ ⊥ :=
  by
    intro he
    obtain ⟨x,hx⟩ := exists_ne (0 : W)
    have hm : a (x,0) ∈ plus a := mem_plus.mpr rfl
    rw [he, mem_bot, map_eq_zero_iff a a.injective] at hm
    exact hx (congrArg Prod.fst hm)

/-- The pairing, oriented as a map from the second summand to the dual of the first. -/
def cross (A : ClassicalForm k X) (a : (W × W) ≃ₗ[k] X) : LinearMap.BilinForm k W :=
  (A.B.comp (a.toLinearMap.comp (LinearMap.inl k W W))
    (a.toLinearMap.comp (LinearMap.inr k W W))).flip

lemma cross_apply (x y : W) : cross A a y x = A.B (a (x,0)) (a (0,y)) := rfl

include h

lemma cross_nd : (cross A a).Nondegenerate := by
  constructor
  · intro y hy
    have he : a (0,y) = 0 := by
      apply A.regular _ (h.secondQ y)
      intro u
      obtain ⟨z,rfl⟩ := a.surjective u
      rw [decomposition a z, map_add, h.secondB, add_zero]
      exact A.refl _ _ (hy _)
    exact congrArg Prod.snd (a.injective (he.trans (map_zero _).symm))
  · intro x hx
    have he : a (x,0) = 0 := by
      apply A.regular _ (h.firstQ x)
      intro u
      obtain ⟨z,rfl⟩ := a.surjective u
      rw [decomposition a z, map_add, h.firstB, zero_add]
      exact hx _
    exact congrArg Prod.fst (a.injective (he.trans (map_zero _).symm))

lemma null_plus : A.Null (plus a) := by
  have split (x) (hx : x ∈ plus a) : ∃ y : W, x = a (y,0) := by
    obtain ⟨⟨y,z⟩,rfl⟩ := a.surjective x
    have he : z = 0 := mem_plus.mp hx
    subst z
    exact ⟨_,rfl⟩
  constructor
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := split x hx
    obtain ⟨v,rfl⟩ := split y hy
    exact h.firstB v u
  · intro x hx
    obtain ⟨u,rfl⟩ := split x hx
    exact h.firstQ u

lemma null_minus : A.Null (minus a) := by
  have split (x) (hx : x ∈ minus a) : ∃ y : W, x = a (0,y) := by
    obtain ⟨⟨y,z⟩,rfl⟩ := a.surjective x
    have he : y = 0 := mem_minus.mp hx
    subst y
    exact ⟨_,rfl⟩
  constructor
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := split x hx
    obtain ⟨v,rfl⟩ := split y hy
    exact h.secondB v u
  · intro x hx
    obtain ⟨u,rfl⟩ := split x hx
    exact h.secondQ u

lemma orthogonal_plus : A.B.orthogonal (plus a) = plus a := by
  refine le_antisymm ?_ h.null_plus.1
  intro x hx
  obtain ⟨z,rfl⟩ := a.surjective x
  refine mem_plus.mpr (h.cross_nd.1 _ fun u => ?_)
  have he := BilinForm.mem_orthogonal_iff.mp hx (a (u,0)) (mem_plus.mpr rfl)
  rwa [decomposition a z, map_add, h.firstB, zero_add] at he

lemma orthogonal_minus : A.B.orthogonal (minus a) = minus a := by
  refine le_antisymm ?_ h.null_minus.1
  intro x hx
  obtain ⟨z,rfl⟩ := a.surjective x
  refine mem_minus.mpr (h.cross_nd.2 _ fun u => A.refl _ _ ?_)
  have he := BilinForm.mem_orthogonal_iff.mp hx (a (0,u)) (mem_minus.mpr rfl)
  rwa [decomposition a z, map_add, h.secondB, add_zero] at he

end SplitPair

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
