import AlgGroups.LinearAlgebra.Classical.OppositePairing

/-! # The natural and dual actions on complementary null subspaces -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

namespace SplitPair

variable {A : ClassicalForm k X} {a : (W × W) ≃ₗ[k] X} (h : SplitPair A a)
  [FiniteDimensional k W]

/-- The contragredient, transported by the cross pairing. -/
def contra : Representation k (W ≃ₗ[k] W) W :=
  transport ((cross A a).toDual h.cross_nd).symm (linear (MonoidHom.id (W ≃ₗ[k] W))).dual

lemma contra_pair (g : W ≃ₗ[k] W) (x y : W) :
    A.B (a (g x,0)) (a (0,h.contra g y)) = A.B (a (x,0)) (a (0,y)) := by
  change cross A a (h.contra g y) (g x) = cross A a y x
  rw [contra, transport_apply, BilinForm.apply_toDual_symm_apply, LinearEquiv.symm_symm]
  change (cross A a y) (g.symm (g x)) = _
  rw [g.symm_apply_apply]

lemma contra_pair' (g : W ≃ₗ[k] W) (x y : W) :
    A.B (a (0,h.contra g y)) (a (g x,0)) = A.B (a (0,y)) (a (x,0)) := by
  have he := h.contra_pair g x y
  rcases A.kind with ⟨ha,_⟩|hq
  · rw [← ha.neg_eq, ← ha.neg_eq (a (x,0)), he]
  · rw [hq, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm,
      QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm (A.Q) (a (0,y))]
    rw [hq] at he
    exact he

/-- The homomorphism from GL of the first summand to the Levi. -/
def generalLinear : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X) :=
  action (transport a ((linear (MonoidHom.id (W ≃ₗ[k] W))).prod h.contra))

lemma generalLinear_apply (g : W ≃ₗ[k] W) (z : W × W) :
    h.generalLinear g (a z) = a (g z.1,h.contra g z.2) := by
  simp [generalLinear]

lemma generalLinear_left (g : W ≃ₗ[k] W) (x : W) :
    h.generalLinear g (a (x,0)) = a (g x,0) := by simp [generalLinear_apply]

lemma generalLinear_isometry (g : W ≃ₗ[k] W) : h.generalLinear g ∈ isometries A := by
  constructor
  · intro x y
    obtain ⟨z,rfl⟩ := a.surjective x
    obtain ⟨w,rfl⟩ := a.surjective y
    simp only [LinearEquiv.coe_toLinearMap, generalLinear_apply]
    rw [h.cross_B, h.cross_B z w, h.contra_pair, h.contra_pair']
  · intro x
    obtain ⟨z,rfl⟩ := a.surjective x
    rcases A.kind with ⟨_,hq⟩|hq
    · simp [hq]
    simp only [LinearEquiv.coe_toLinearMap, generalLinear_apply, h.cross_Q hq, h.contra_pair]

/-- An isometry preserving the second summand and inducing `g`
on the first is forced to act contragrediently. -/
lemma eq_generalLinear {f : X ≃ₗ[k] X} (hf : f ∈ isometries A) {g : W ≃ₗ[k] W}
    (hl : ∀ x, f (a (x,0)) = a (g x,0))
    (hr : ∀ y, f (a (0,y)) ∈ minus a) : f = h.generalLinear g := by
  have he (y : W) : f (a (0,y)) = a (0,h.contra g y) := by
    obtain ⟨⟨u,v⟩, hv⟩ := a.surjective (f (a (0,y)))
    have hu : u = 0 := mem_minus.mp (hv.symm ▸ hr y)
    subst u
    have hve : v = h.contra g y := by
      apply ((cross A a).toDual h.cross_nd).injective
      apply LinearMap.ext
      intro x
      obtain ⟨x,rfl⟩ := g.surjective x
      rw [BilinForm.toDual_def, BilinForm.toDual_def, cross_apply, cross_apply,
        h.contra_pair, ← hl, hv]
      exact hf.1 _ _
    rw [← hv, hve]
  apply LinearEquiv.ext
  intro x
  obtain ⟨z,rfl⟩ := a.surjective x
  rw [generalLinear_apply, decomposition a z, map_add, hl, he, ← map_add]
  simp

end SplitPair

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
