import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Reduction
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Restriction

/-! # The diagonal normaliser and its action on the isotropic diagonal -/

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

open Subgroup

variable {D : ClassicalForm k W} {ρ : Representation k Γ W}

def normaliser (D : ClassicalForm k W) (e : W ≃ₗ[k] (Fin d → k)) (ρ : Representation k Γ W) :=
  normalizer ((action ρ).range : Set _) ⊓ classical D e

lemma normaliser_le (e : W ≃ₗ[k] (Fin d → k)) :
    normaliser D e ρ ≤ classical D e := inf_le_right

lemma le_normaliser (e : W ≃ₗ[k] (Fin d → k)) (h : (action ρ).range ≤ classical D e) :
    (action ρ).range ≤ normaliser D e ρ := le_inf (Subgroup.le_normalizer) h

lemma centraliser_le_normaliser (e : W ≃ₗ[k] (Fin d → k)) :
    centraliser D e ρ ≤ normaliser D e ρ := inf_le_inf_right _ (centralizer_le_normalizer _)

namespace SimpleAction

variable {A : Type u} [CommRing A] [HopfAlgebra k A]
  {σ : Representation k (WithConv (A →ₐ[k] k)) W}
  (s : SimpleAction D σ) (e : (W × W) ≃ₗ[k] (Fin d → k))

abbrev N := normaliser s.sum e (σ.prod σ)
abbrev C := centraliser s.sum e (σ.prod σ)

variable [FiniteDimensional k W] [Nontrivial W] (h₂ : (2:k) = 0)
include h₂

lemma factor_two : ∀ n ∈ s.N e, ∃ r ∈ isometries D, ∃ t : k,
    n = repeatMap k W r * shear W t :=
  fun _ hn => normaliser_two s.nd s.simple h₂ hn.1 (classical_le s.sum e hn.2)

lemma fixes : FixesDiagonal (s.N e) := fixes_diagonal_of_factor (s.factor_two e h₂)

/-- The restriction to the invariant diagonal is an isometry of W. -/
lemma acts_by_isometry (n : s.N e) : (s.fixes e h₂).restrict n ∈ isometries D :=
  (restrict_factor (s.factor_two e h₂) n).1

/-- Exact factorisation, allowing full isometries on W in the
orthogonal case. -/
theorem decomposition (n : s.N e) :
    ∃ t : k, n.val = repeatMap k W ((s.fixes e h₂).restrict n) * shear W t :=
  (restrict_factor (s.factor_two e h₂) n).2

/-- The kernel of the action on W₀ is exactly C, so the action on W₀
realises the normaliser quotient. -/
theorem restriction_kernel :
    (s.fixes e h₂).restrict.ker = (s.C e).comap (s.N e).subtype := by
  ext n
  rw [MonoidHom.mem_ker, show s.fixes e h₂ = fixes_diagonal_of_factor (s.factor_two e h₂)
    from rfl, restrict_kernel (s.factor_two e h₂), Subgroup.mem_comap, C, even_centraliser e s.nd s.simple h₂]
  exact ⟨fun ⟨t,h⟩ => ⟨Multiplicative.ofAdd t,h.symm⟩, fun ⟨t,h⟩ => ⟨t.toAdd,h.symm⟩⟩

/-- If every isometry of W lies in the acting group (in particular
for Sp), the normaliser is the diagonal group times the shear subgroup. -/
theorem product [Algebra.FiniteType k A] [IsDomain A]
    (hall : isometries D ≤ (action σ).range) (n : (W × W) ≃ₗ[k] (W × W)) :
    n ∈ s.N e ↔ ∃ g t, n = action (σ.prod σ) g * shear W t := by
  constructor
  · intro hn
    obtain ⟨r,hr,t,ht⟩ := s.factor_two e h₂ n hn
    obtain ⟨g,rfl⟩ := hall hr
    exact ⟨g,t,ht⟩
  · rintro ⟨g,t,rfl⟩
    apply (s.N e).mul_mem (le_normaliser e (s.diagonal_le e) ⟨g,rfl⟩)
    apply centraliser_le_normaliser
    rw [sum, even_centraliser e s.nd s.simple h₂]
    exact ⟨Multiplicative.ofAdd t,rfl⟩

variable [Algebra.FiniteType k A] [IsDomain A]

lemma normaliser_unique (U : Submodule k (W × W)) (hu : s.sum.Null U)
    (hs : Stable (linear (s.N e).subtype) U) (hne : U ≠ ⊥) : U = slope W (1:k) :=
  s.even_unique h₂ U hu
    (fun g => hs ⟨_,le_normaliser e (s.diagonal_le e) ⟨g,rfl⟩⟩) hne

theorem normaliser_not_cr : ¬ ClassicalCR s.sum e (s.N e) := by
  have h : (action (linear (s.N e).subtype)).range = s.N e := by
    rw [action_linear, Subgroup.range_subtype]
  have hn : (action (linear (s.N e).subtype)).range ≤ classical s.sum e :=
    h.le.trans (normaliser_le e)
  rw [← h, classicalCR_iff_test _ _ (s.reductive e) _ hn]
  exact fails_test_of_unique (slope_one_null s.nd h₂) (s.fixes e h₂).stable (slope_ne_bot _)
    (s.normaliser_unique e h₂)

omit [Algebra.FiniteType k A] [IsDomain A] in
theorem normaliser_parabolic :
    inside s.sum e (s.N e) ≤ stabiliser s.sum e (slope W (1:k)) := by
  have h : (action (linear (s.N e).subtype)).range = s.N e := by
    rw [action_linear, Subgroup.range_subtype]
  rw [← h, stabiliser_iff _ _ (h.le.trans (normaliser_le e))]
  exact (s.fixes e h₂).stable

end SimpleAction

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
