import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ProjectionImage

/-! # The general linear Levis in both characteristics of Example 3.10 -/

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

open ClassicalGroups.SplitPair Diagonal.SplitPair

namespace SimpleAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {D : ClassicalForm k W} {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  (s : SimpleAction D ρ) (e : (W × W) ≃ₗ[k] (Fin d → k))
  [FiniteDimensional k W] [Nontrivial W]

local notation "R" => classicalRing s.sum e

/-- In any odd-characteristic isotropic splitting the diagonal group lies
in the indicated Levi, a copy of GL(W). -/
theorem odd_levi (F : OddFrame k W) :
    IsRLevi k R (inside s.sum e (F.splitPair s.nd).generalLinear.range) ∧
    inside s.sum e (action (ρ.prod ρ)).range ≤
      inside s.sum e (F.splitPair s.nd).generalLinear.range := by
  obtain ⟨c,hc⟩ := exists_scaling (F.splitPair s.nd) e
  rw [← generalLinear_levi (F.splitPair s.nd) hc]
  refine ⟨⟨c,rfl⟩,?_⟩
  rw [hc.levi, le_inf_iff, stabiliser_iff _ _ (s.diagonal_le e),
    stabiliser_iff _ _ (s.diagonal_le e)]
  constructor
  · intro g x hx
    obtain ⟨z,rfl⟩ := F.e.surjective x
    simp [F.action_e, mem_plus.mp hx]
  · intro g x hx
    obtain ⟨z,rfl⟩ := F.e.surjective x
    simp [F.action_e, mem_minus.mp hx]

/-- In characteristic two any null partner gives the specified Levi of
the unique proper parabolic, with the stated projected group. -/
theorem even_projection (h₂ : (2:k) = 0) (F : Frame s.nd) :
    ∃ c : Cocharacter k (Spec[k] R),
      dynamicParabolic k R c = stabiliser s.sum e (slope W (1:k)) ∧
      dynamicLevi k R c = inside s.sum e (F.splitPair h₂).generalLinear.range ∧
      ((inside s.sum e (action (ρ.prod ρ)).range).comap (dynamicParabolic k R c).subtype).map
        (limitMap k R c) = inside s.sum e (action (F.projected ρ)).range := by
  obtain ⟨c,hc⟩ := exists_scaling (F.splitPair h₂) e
  exact ⟨c,by rw [hc.parabolic,F.plus_eq],generalLinear_levi (F.splitPair h₂) hc,
    s.projection_image e h₂ F hc⟩

end SimpleAction

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
