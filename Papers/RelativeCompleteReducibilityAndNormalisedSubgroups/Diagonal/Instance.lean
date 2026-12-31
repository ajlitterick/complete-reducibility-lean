import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Axes
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Inner
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.WZero

/-! # The three actors in the comparison for Example 3.10 -/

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

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

open Subgroup

variable {D : ClassicalForm k W} {E : ClassicalForm k X}
  {m : ℕ} {b : W ≃ₗ[k] (Fin m → k)}

namespace SimpleAction

section

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {σ : Representation k (WithConv (A →ₐ[k] k)) X}
  (s : SimpleAction D ρ)

include s in
/-- A simple isometric action of a connected group witnesses simplicity
of the natural module for the full connected classical group. -/
lemma natural_simple (b : W ≃ₗ[k] (Fin m → k)) : SimpleAction D (natural D b) := by
  have he (x : Pt A) : ∃ y, action (natural D b) y = action ρ x :=
    (natural_range D b).ge (rational_le_component b s.rational s.preserves ⟨x,rfl⟩)
  refine ⟨s.nd,natural_rational D b,natural_preserves D b,?_,?_⟩
  · intro U hu
    apply s.simple
    intro x v hv
    obtain ⟨y,hy⟩ := he x
    change action ρ x v ∈ U
    rw [← hy]
    exact hu y v hv
  · obtain ⟨x,v,hv⟩ := s.moves
    obtain ⟨y,hy⟩ := he x
    exact ⟨y,v,fun h => hv ((congrArg (fun f : W ≃ₗ[k] W => f v) hy.symm).trans h)⟩

/-- The image K₀ also in the nonisomorphic case, taking the first
module to be the natural module and the second to be any permitted
simple classical module for the same group. -/
lemma paired_actor (hA : IsReductive k (Spec[k] A)) (t : SimpleAction E σ) (h : SameKind D E)
    (e : (W × X) ≃ₗ[k] (Fin d → k)) :
    Actor (orthSum s.nd t.nd h) e (action (ρ.prod σ)).range :=
  actor_of_rational hA (prod_rational s.rational t.rational)
    (prod_le e s.nd t.nd h s.rational t.rational s.preserves t.preserves)

end

lemma diagonal_actor (s : SimpleAction D (natural D b)) (e : (W × W) ≃ₗ[k] (Fin d → k)) :
    Actor s.sum e (action ((natural D b).prod (natural D b))).range :=
  s.paired_actor (reductive_natural D b s.simple) s (same D) e

end SimpleAction

namespace Summand

variable {Y : Type*} [AddCommGroup Y] [Module k Y] {J : ClassicalForm k Y}
  {a : (W × X) ≃ₗ[k] Y} (h : Summand D E J a)
  (s : SimpleAction D (natural D b)) (e : Y ≃ₗ[k] (Fin d → k))

include h s

lemma actor : Actor J e ((classical D b).map (block a)) :=
  BlockEmbedding.actor (block_embedding b a) (reductive_natural D b s.simple) (h.block_le b e)

end Summand

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
