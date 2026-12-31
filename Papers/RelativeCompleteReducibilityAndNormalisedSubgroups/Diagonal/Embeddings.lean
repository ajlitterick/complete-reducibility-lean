import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Absolute
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ProjectedTest

/-! # Block subgroups and the diagonal embedding into the classical group -/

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

variable {D : ClassicalForm k W} {E : ClassicalForm k X}

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {ρ : Representation k (WithConv (A →ₐ[k] k)) W}
  {σ : Representation k (WithConv (A →ₐ[k] k)) X}

variable [Algebra.FiniteType k A] [IsDomain A]

lemma prod_le (e : (W × X) ≃ₗ[k] (Fin d → k)) (hd : D.B.Nondegenerate)
    (he : E.B.Nondegenerate) (h : SameKind D E)
    (hr : IsRational ρ) (hs : IsRational σ)
    (hρ : ∀ g, Preserves D (ρ g)) (hσ : ∀ g, Preserves E (σ g)) :
    (action (ρ.prod σ)).range ≤ classical (orthSum hd he h) e :=
  rational_le_component e (prod_rational hr hs) (preserves_prod hd he h hρ hσ)

lemma projected_le (e : (W × W) ≃ₗ[k] (Fin d → k)) {hd : D.B.Nondegenerate}
    (F : Frame hd) (h₂ : (2:k) = 0)
    (hr : IsRational ρ) (hρ : ∀ g, Preserves D (ρ g)) :
    (action (F.projected ρ)).range ≤ classical (orthSum hd hd (same D)) e :=
  rational_le_component e (transport_rational _ (prod_rational hr hr)) (F.projected_preserves h₂ hρ)

omit [IsAlgClosed k] in
lemma preserves_trivial (D : ClassicalForm k W) (g : Γ) :
    Preserves D (Representation.trivial k Γ W g) := ⟨fun _ _ => rfl, fun _ => rfl⟩

lemma left_le (e : (W × X) ≃ₗ[k] (Fin d → k)) (hd : D.B.Nondegenerate)
    (he : E.B.Nondegenerate) (h : SameKind D E) (hr : IsRational ρ)
    (hρ : ∀ g, Preserves D (ρ g)) (g : Pt A) :
    (action ρ g).prodCongr (LinearEquiv.refl k X) ∈ classical (orthSum hd he h) e :=
  prod_le e hd he h hr trivial_rational hρ (preserves_trivial E) ⟨g,rfl⟩

set_option maxHeartbeats 800000 in
/-- The product of the two classical groups embeds in the ambient
classical group. -/
lemma blocks_le (e : (W × X) ≃ₗ[k] (Fin d → k)) (hd : D.B.Nondegenerate)
    (he : E.B.Nondegenerate) (h : SameKind D E) {m n : ℕ}
    (b : W ≃ₗ[k] (Fin m → k)) (c : X ≃ₗ[k] (Fin n → k))
    {x : W ≃ₗ[k] W} {y : X ≃ₗ[k] X} (hx : x ∈ classical D b) (hy : y ∈ classical E c) :
    x.prodCongr y ∈ classical (orthSum hd he h) e := by
  obtain ⟨g,rfl⟩ := (natural_range D b).ge hx
  obtain ⟨t,rfl⟩ := (natural_range E c).ge hy
  have hl := left_le e hd he h (natural_rational D b) (natural_preserves D b) g
  have hr := prod_le e hd he h trivial_rational (natural_rational E c)
    (preserves_trivial D) (natural_preserves E c) ⟨t,rfl⟩
  have hm := (classical _ _).mul_mem hl hr
  exact hm

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
