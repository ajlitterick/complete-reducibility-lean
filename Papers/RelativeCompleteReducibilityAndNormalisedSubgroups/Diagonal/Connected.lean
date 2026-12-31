import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Families

/-! # Connectedness of the diagonal centralisers -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open CategoryTheory WithConv
open scoped MonoidalCategory MonObj

variable [IsAlgClosed k] {d : ℕ}

attribute [local instance] gaFinite gaDomain

lemma torus_component (e : X ≃ₗ[k] (Fin d → k)) (a : (W × W) ≃ₗ[k] X) :
    component e (torus a).range = (torus a).range :=
  parameter_connected e (Gm.pointsEquiv k k) _ (torus_rational a)

lemma shear_component (e : (W × W) ≃ₗ[k] (Fin d → k)) :
    component e (shearHom W).range = (shearHom W).range :=
  parameter_connected e (Ga.pointsEquiv k k) _ shear_rational

lemma sl_component {D : ClassicalForm k W} {hd : D.B.Nondegenerate} (F : Frame hd)
    (e : (W × W) ≃ₗ[k] (Fin d → k)) :
    component e F.slAction.range = F.slAction.range :=
  parameter_connected e (SLHopf.pointsEquiv k k (Fin 2)) _ (sl_rational F)

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
