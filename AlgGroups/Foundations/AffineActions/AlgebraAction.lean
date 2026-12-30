import AlgGroups.Foundations.AffineActions.GammaGroup
import AlgGroups.Foundations.AffineActions.ActionPointwise

/-! # Constructing regular affine actions from natural actions on algebra points -/

open AlgebraicGeometry AlgebraicGeometry.GroupScheme WithConv
open CategoryTheory
open scoped TensorProduct MonoidalCategory MonObj

universe u

namespace AffineDynamics

variable {F A D R S : Type u} [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]

open CartesianMonoidalCategory

structure AlgebraAction (F A D : Type u) [CommRing F] [CommRing A] [HopfAlgebra F A]
    [CommRing D] [Algebra F D] where
  run : ∀ {R : Type u} [CommRing R] [Algebra F R], WithConv (A →ₐ[F] R) → (D →ₐ[F] R) → (D →ₐ[F] R)
  one : ∀ {R : Type u} [CommRing R] [Algebra F R] (x : D →ₐ[F] R), run 1 x = x
  mul : ∀ {R : Type u} [CommRing R] [Algebra F R] (g h : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R),
    run (g*h) x = run g (run h x)
  natural : ∀ {R S : Type u} [CommRing R] [Algebra F R] [CommRing S] [Algebra F S]
    (f : R →ₐ[F] S) (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R),
    f.comp (run g x) = run (toConv (f.comp g.ofConv)) (f.comp x)

namespace AlgebraAction

variable (β : AlgebraAction F A D) {T : Over (Spec ↧F)}

noncomputable def operation : Spec[F] A ⊗ Spec[F] D ⟶ Spec[F] D :=
  gamma.symm (β.run (toConv (gamma (fst _ _))) (gamma (snd _ _)))

lemma operation_apply (g : Points (Spec[F] A) T) (x : T ⟶ Spec[F] D) :
    gamma (lift g x ≫ β.operation) = β.run (toConv (gamma g)) (gamma x) := by
  rw [operation,gamma_pull,Equiv.apply_symm_apply,β.natural,ofConv_toConv,
    ← gamma_pull,← gamma_pull,lift_fst,lift_snd]

noncomputable def action : Action (Spec[F] A) (Spec[F] D) :=
  Action.ofPointwise β.operation (by
    intro T x
    apply gamma.injective
    rw [operation_apply,gamma_one,β.one]) (by
    intro T g h x
    apply gamma.injective
    rw [operation_apply,operation_apply,operation_apply,gamma_mul,β.mul])

theorem action_apply (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R) :
    actAlg β.action g x = β.run g x := by
  apply affine.injective
  rw [affine_actAlg,← affine_conv g]
  apply gamma.injective
  change gamma (lift (affine g.ofConv) (affine x) ≫ β.operation) = _
  rw [operation_apply,gamma_affine,gamma_affine,gamma_affine,β.natural]

theorem unique (α : Action (Spec[F] A) (Spec[F] D))
    (h : ∀ {R : Type u} [CommRing R] [Algebra F R] (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R),
      actAlg α g x = β.run g x) : α.act = β.action.act := by
  let X := Spec[F] A ⊗ Spec[F] D
  have ht (g : Points (Spec[F] A) X) (x : X ⟶ Spec[F] D) :
      α.smulPoints g x = β.action.smulPoints g x := by
    obtain ⟨a,rfl⟩ := gamma.symm.surjective g
    obtain ⟨b,rfl⟩ := gamma.symm.surjective x
    rw [gamma_symm_eq,gamma_symm_eq,← Action.comp_smulPoints,← Action.comp_smulPoints]
    exact congrArg (fun f => unitMap X ≫ f) (by
      change α.smulPoints (Spec.mapMulEquiv (toConv a)) (affine b) = _
      rw [← affine_actAlg,h,← β.action_apply,affine_actAlg]
      rfl)
  have he := ht (fst _ _) (snd _ _)
  simpa only [X,Action.smulPoints,lift_fst_snd,Category.id_comp] using he

noncomputable def ofAction (α : Action (Spec[F] A) (Spec[F] D)) : AlgebraAction F A D where
  run g x := actAlg α g x
  one x := actAlg_one α x
  mul g h x := actAlg_mul α g h x
  natural f g x := actAlg_natural α g x f

lemma ext {β γ : AlgebraAction F A D}
    (h : ∀ {R : Type u} [CommRing R] [Algebra F R] (g : WithConv (A →ₐ[F] R)) (x : D →ₐ[F] R),
      β.run g x = γ.run g x) : β = γ := by
  cases β
  cases γ
  congr
  funext R _ _ g x
  exact h g x

@[simp]
theorem ofAction_action : ofAction β.action = β := ext (fun g x => β.action_apply g x)

@[simp]
theorem action_ofAction (α : Action (Spec[F] A) (Spec[F] D)) : (ofAction α).action = α := by
  have h := (ofAction α).unique α (fun _ _ => rfl)
  generalize (ofAction α).action = γ at h ⊢
  cases α
  cases γ
  congr
  exact h.symm

/-- The affine functor of points detects and constructs group scheme actions. -/
noncomputable def equiv : AlgebraAction F A D ≃ Action (Spec[F] A) (Spec[F] D) :=
  ⟨action,ofAction,ofAction_action,action_ofAction⟩

end AlgebraAction

end AffineDynamics
