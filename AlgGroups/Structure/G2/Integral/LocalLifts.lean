import AlgGroups.Structure.G2.Integral.Equations
import AlgGroups.Structure.G2.Roots.RootNaturality

/-! # Lifting the form group through surjections onto local algebras -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace SplitG2

variable {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
  {U : Type u} [CommRing U] [Algebra R U]

variable (R T) in
noncomputable def elementaryPoint (d : Direction) (neg : Bool) (t : T) :
    WithConv (GLHopf R (Fin 7) →ₐ[R] T) :=
  (algebraAction R T).symm (rootOp d neg t)

lemma elementaryPoint_entry (d : Direction) (neg : Bool) (t : T) (i j : Fin 7) :
    (elementaryPoint R T d neg t).ofConv (glX R _ i j) = rootMatrix d neg t i j := by
  rw [← algebraAction_apply,elementaryPoint,MulEquiv.apply_symm_apply]
  rfl

lemma elementaryPoint_post (φ : T →ₐ[R] U) (d : Direction) (neg : Bool) (t : T) :
    convPost R _ φ (elementaryPoint R T d neg t) = elementaryPoint R U d neg (φ t) := by
  apply ofConv_injective
  apply glHopf_algHom_ext R (Fin 7)
  intro i j
  rw [convPost_ofConv_apply,elementaryPoint_entry,elementaryPoint_entry]
  exact congrFun (congrFun (map_rootMatrix φ.toRingHom d neg t) i) j

theorem algebraAction_lift (φ : T →ₐ[R] U) (hφ : Function.Surjective φ)
    (z : WithConv (GLHopf R (Fin 7) →ₐ[R] U))
    (hz : algebraAction R U z ∈ elementary U) :
    ∃ w : WithConv (GLHopf R (Fin 7) →ₐ[R] T), algebraAction R T w ∈ elementary T ∧
      convPost R _ φ w = z := by
  let H := (elementary T).comap (algebraAction R T).toMonoidHom
  let K := (H.map (convPost R _ φ)).map (algebraAction R U).toMonoidHom
  have hk : elementary U ≤ K := by
    rw [elementary,Subgroup.closure_le]
    rintro _ ⟨d,neg,u,rfl⟩
    obtain ⟨t,rfl⟩ := hφ u
    refine ⟨elementaryPoint R U d neg (φ t),
      ⟨elementaryPoint R T d neg t,?_,elementaryPoint_post φ d neg t⟩,?_⟩
    · change algebraAction R T (elementaryPoint R T d neg t) ∈ elementary T
      rw [elementaryPoint,MulEquiv.apply_symm_apply]
      exact roots_elementary _ _ _
    · exact (algebraAction R U).apply_symm_apply _
  obtain ⟨u,⟨w,hw,rfl⟩,he⟩ := hk hz
  exact ⟨w,hw,(algebraAction R U).injective he⟩

/-- There is no nilpotence condition on the kernel. Only the target
of the surjection needs to be local. -/
theorem local_point_lift [IsLocalRing U] (φ : T →ₐ[R] U) (hφ : Function.Surjective φ)
    (z : WithConv (GLHopf R (Fin 7) →ₐ[R] U))
    (hz : KillsIdeal R _ (relationIdeal R) z) :
    ∃ w : WithConv (GLHopf R (Fin 7) →ₐ[R] T),
      KillsIdeal R _ (relationIdeal R) w ∧ convPost R _ φ w = z := by
  obtain ⟨w,hw,he⟩ := algebraAction_lift φ hφ z
    ((local_generation _).mpr ((kills_relationIdeal R z).mp hz))
  exact ⟨w,(kills_relationIdeal R w).mpr (elementary_preserves hw),he⟩

end SplitG2
