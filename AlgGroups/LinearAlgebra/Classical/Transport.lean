import AlgGroups.LinearAlgebra.Classical.LinearActions

/-! # Changing coordinates on a classical module -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

variable {D : ClassicalForm k W} {ρ : Representation k Γ W} {e : W ≃ₗ[k] X}

/-- Conjugation of automorphisms by a linear equivalence. -/
def rebase (e : W ≃ₗ[k] X) : (W ≃ₗ[k] W) ≃* (X ≃ₗ[k] X) where
  toFun g := e.symm.trans (g.trans e)
  invFun g := e.trans (g.trans e.symm)
  left_inv g := by ext x; simp
  right_inv g := by ext x; simp
  map_mul' g h := by ext x; simp

@[simp] lemma rebase_apply (g : W ≃ₗ[k] W) (x : X) :
    rebase e g x = e (g (e.symm x)) := rfl

def transport (e : W ≃ₗ[k] X) (ρ : Representation k Γ W) : Representation k Γ X where
  toFun g := e.toLinearMap.comp ((ρ g).comp e.symm.toLinearMap)
  map_one' := by ext x; simp
  map_mul' g h := by ext x; simp

@[simp] lemma transport_apply (g : Γ) (x : X) :
    transport e ρ g x = e (ρ g (e.symm x)) := rfl

def pullback (D : ClassicalForm k W) (e : X ≃ₗ[k] W) : ClassicalForm k X where
  B := D.B.comp e.toLinearMap e.toLinearMap
  Q := D.Q.comp e.toLinearMap
  kind := by
    rcases D.kind with ⟨ha,hq⟩|h
    · exact .inl ⟨fun x => ha (e x), QuadraticMap.ext fun x => by simp [hq]⟩
    · right
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      change D.B (e x) (e y) = _
      simp [h, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar]
  regular := by
    intro x hx hh
    apply e.injective
    rw [map_zero]
    refine D.regular _ hx ?_
    intro y
    obtain ⟨z,rfl⟩ := e.surjective y
    exact hh z

@[simp] lemma pullback_B {e : X ≃ₗ[k] W} (x y : X) :
    (pullback D e).B x y = D.B (e x) (e y) := rfl

@[simp] lemma pullback_Q {e : X ≃ₗ[k] W} (x : X) :
    (pullback D e).Q x = D.Q (e x) := rfl

lemma pullback_inverse {e : X ≃ₗ[k] W} :
    pullback (pullback D e) e.symm = D := by
  have eqB : (pullback (pullback D e) e.symm).B = D.B := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp
  have eqQ : (pullback (pullback D e) e.symm).Q = D.Q := by
    apply QuadraticMap.ext
    intro x
    simp
  exact ClassicalForm.mk.injEq .. |>.mpr ⟨eqB,eqQ⟩

lemma isometry_rebase {f : W ≃ₗ[k] W} :
    rebase e f ∈ isometries (pullback D e.symm) ↔ f ∈ isometries D := by
  change Preserves (pullback D e.symm) (rebase e f).toLinearMap ↔ Preserves D f.toLinearMap
  simp only [Preserves, LinearEquiv.coe_toLinearMap, pullback_B, pullback_Q, rebase_apply,
    LinearEquiv.symm_apply_apply, e.symm.surjective.forall]

lemma commutant_rebase {f : W ≃ₗ[k] W} :
    rebase e f ∈ commutant (transport e ρ) ↔ f ∈ commutant ρ := by
  simp only [mem_commutant, rebase_apply, transport_apply, LinearEquiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq, e.symm.surjective.forall]

lemma stable_transport {U : Submodule k W} :
    Stable (transport e ρ) (Submodule.orderIsoMapComap e U) ↔ Stable ρ U := by
  simp only [Stable, Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, transport_apply,
    LinearEquiv.symm_apply_apply, e.symm.surjective.forall]

lemma orthogonal_transport (D : ClassicalForm k W) (e : W ≃ₗ[k] X) (U : Submodule k W) :
    (pullback D e.symm).B.orthogonal (Submodule.orderIsoMapComap e U) =
    Submodule.orderIsoMapComap e (D.B.orthogonal U) := by
  ext x
  simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv,
    BilinForm.mem_orthogonal_iff, pullback_B, e.symm.surjective.forall]

lemma null_transport {U : Submodule k W} :
    (pullback D e.symm).Null (Submodule.orderIsoMapComap e U) ↔ D.Null U := by
  rw [ClassicalForm.Null, orthogonal_transport, OrderIso.le_iff_le, ClassicalForm.Null]
  simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map_equiv, pullback_Q,
    e.symm.surjective.forall]

lemma nullTest_transport :
    NullTest (pullback D e.symm) (transport e ρ) ↔ NullTest D ρ := by
  rw [NullTest, NullTest, (Submodule.orderIsoMapComap e).surjective.forall]
  apply forall_congr'
  intro U
  rw [null_transport, stable_transport]
  apply forall_congr'
  intro _
  apply forall_congr'
  intro _
  rw [(Submodule.orderIsoMapComap e).surjective.exists]
  simp only [null_transport, stable_transport, orthogonal_transport, (Submodule.orderIsoMapComap e).isCompl_iff]

end

end AlgebraicGeometry.GroupScheme.ClassicalGroups
