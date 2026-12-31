import AlgGroups.Foundations.MatrixGroup.GLScalarEquiv
import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Disconnected.FiniteAction.ImageLift
import AlgGroups.Structure.Rationality.ClosedImmersion
import CompleteReducibility.Relative.Semisimplification.RationalImage

/-! # Reduction of the finite supplement argument to stable maximal tori -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u
namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [PerfectField F]
  [IsAlgClosed k] [Algebra.IsAlgebraic F k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A] [_root_.IsReduced (k ⊗[F] A)]
local notation:max "Geo" R:max => (k ⊗[F] R)
local notation:max "V" I:max => killSubgroup (k := k) I

theorem reps_of_stable_tori
    (ht : ∀ n : ℕ, StableTori (twistAction F k (GLHopf F (Fin n)))) :
    (twistAction F k A).HasStableReps (V (identityComponentIdeal k (Geo A))) := by
  obtain ⟨n,j,hj⟩ := exists_surjective_glHopf (k := F) A
  let B := GLHopf F (Fin n)
  have hG : IsReductive k (Spec[k] (Geo B)) := by
    let e := (GL.scalarEquiv F k (Fin n)).symm
    have h := glHopf_isReductive k n
    have := isReduced_of_isReductive h
    have : _root_.IsReduced (Geo B) := isReduced_of_injective
      e.toAlgEquiv.toRingEquiv.toRingHom e.injective
    exact isReductive_of_bialgEquiv e h
  have hm := groundImmersion_extendMap (k := k) hj
  obtain ⟨f,c,hf,hr,hu⟩ := reductive_morphism hG hm.defined
  exact lift_reps twistAction_component (ht n) _ hm.surj f (fun γ => hf.transport γ.toAlgHom)
    hr (fun x hx => isUnipotentPoint_of_mem_uniSubgroup c (hu x hx))

end AlgebraicGeometry.GroupScheme
