import Mathlib.RepresentationTheory.Basic
import AlgGroups.LinearAlgebra.Classical.OrthogonalSum

/-! # Linear actions and invariant null subspaces of classical spaces -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

def Stable (ρ : Representation k Γ W) (U : Submodule k W) : Prop :=
  ∀ g, ∀ x ∈ U, ρ g x ∈ U

/-- The classical test for an isometric action, with orthogonal complements
automatically stable. -/
def NullTest (D : ClassicalForm k W) (ρ : Representation k Γ W) : Prop :=
  ∀ U, D.Null U → Stable ρ U →
    ∃ U', D.Null U' ∧ Stable ρ U' ∧ IsCompl U' (D.B.orthogonal U) ∧
      IsCompl U (D.B.orthogonal U')

def NoNull (D : ClassicalForm k W) (ρ : Representation k Γ W) : Prop :=
  ∀ U, D.Null U → Stable ρ U → U = ⊥

variable {ρ : Representation k Γ W}

/-- The group homomorphism associated to a representation. -/
def action (ρ : Representation k Γ W) : Γ →* (W ≃ₗ[k] W) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv k W).toMonoidHom.comp ρ.asGroupHom

@[simp] lemma action_apply (ρ : Representation k Γ W) (g : Γ) (x : W) :
    action ρ g x = ρ g x := rfl

@[simp] lemma prod_action (ρ : Representation k Γ W) (σ : Representation k Γ X)
    (g : Γ) (z : W × X) : (ρ.prod σ) g z = (ρ g z.1, σ g z.2) := rfl

/-- Centraliser in the ambient linear group. -/
def commutant (ρ : Representation k Γ W) : Subgroup (W ≃ₗ[k] W) :=
  Subgroup.centralizer ((action ρ).range : Set (W ≃ₗ[k] W))

lemma mem_commutant {g : W ≃ₗ[k] W} :
    g ∈ commutant ρ ↔ ∀ a x, g (ρ a x) = ρ a (g x) := by
  constructor
  · intro h a x
    exact congrArg (fun f : W ≃ₗ[k] W => f x) (h _ ⟨a,rfl⟩).symm
  · rintro h _ ⟨a,rfl⟩
    exact LinearEquiv.ext fun x => (h a x).symm

/-- The linear representation associated to a homomorphism into the
group of linear automorphisms. -/
def linear (p : Γ →* (W ≃ₗ[k] W)) : Representation k Γ W where
  toFun g := (p g).toLinearMap
  map_one' := by rw [map_one]; rfl
  map_mul' g h := by rw [map_mul]; rfl

@[simp] lemma linear_apply (p : Γ →* (W ≃ₗ[k] W)) (g : Γ) (x : W) :
    linear p g x = p g x := rfl

@[simp] lemma action_linear (p : Γ →* (W ≃ₗ[k] W)) : action (linear p) = p :=
  MonoidHom.ext fun _ => LinearEquiv.ext fun _ => rfl

variable {D : ClassicalForm k W} {E : ClassicalForm k X}

lemma preserves_prod (hd : D.B.Nondegenerate) (he : E.B.Nondegenerate) (h : SameKind D E)
    {ρ : Representation k Γ W} {σ : Representation k Γ X}
    (hr : ∀ g, Preserves D (ρ g)) (hs : ∀ g, Preserves E (σ g))
    (g : Γ) : Preserves (orthSum hd he h) ((ρ.prod σ) g) :=
  ⟨fun x y => congrArg₂ (· + ·) ((hr g).1 x.1 y.1) ((hs g).1 x.2 y.2),
    fun x => congrArg₂ (· + ·) ((hr g).2 x.1) ((hs g).2 x.2)⟩

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
