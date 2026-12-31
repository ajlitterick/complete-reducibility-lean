import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.ActorMap
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ActorPoints

/-! # Application of Theorem 1 to the classical examples -/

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

local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "ev" Z:max => Spec.mapMulEquiv (R := k) (S := Z) (T := k)

open Subgroup

variable {E : ClassicalForm k X} {e : X ≃ₗ[k] (Fin d → k)}
  {K H : Subgroup (X ≃ₗ[k] X)}

local notation "R" => classicalRing E e
local notation "P" => actorIdeal E e K
local notation "P₀" => Ideal.comap (Ideal.Quotient.mk P) (identityComponentIdeal k (R ⧸ P))
local notation "Rₙ" => vanishingIdeal k R (normaliserPoints k P₀)
local notation "N" => normalizer (K : Set (X ≃ₗ[k] X)) ⊓ classical E e
local notation "C" => centralizer (K : Set (X ≃ₗ[k] X))
local notation "j" => action (natural E e)
local notation "Aₙ" => normaliserRing E e K
local notation "mₙ" => matrixMap E e K

variable {B : Type u} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B] [_root_.IsReduced B]

/-- The image of a normalising subgroup in an algebraic normaliser quotient. -/
abbrev quotientImage (π : B →ₐc[k] Aₙ) (H : Subgroup (X ≃ₗ[k] X)) :=
  (H.comap mₙ).map (pull π)

namespace Actor

variable (h : Actor E e K)
include h

theorem exists_projection :
    ∃ (Q : Type u) (_ : CommRing Q) (_ : HopfAlgebra k Q) (_ : Algebra.FiniteType k Q)
      (_ : _root_.IsReduced Q) (π : Q →ₐc[k] Aₙ), Function.Surjective (pull π) ∧
      (pull π).ker = (C).comap mₙ := by
  have := (comap_mk_hopfIdeal_properties (k := k) P (identityComponentIdeal k (R ⧸ P))).1
  have : IsDomain (R ⧸ P₀) := h.component_eq.symm ▸ h.domain
  obtain ⟨Q,_,_,_,_,π,hs,hk⟩ := normaliser_quotient (k := k) P₀
  exact ⟨Q,inferInstance,inferInstance,inferInstance,inferInstance,π,hs,hk.trans h.centraliser_eq⟩

lemma inclusion_preimage (hh : H ≤ N) :
    (H.comap mₙ).map (inc Rₙ) = (points e H).comap (inc (classicalIdeal E e)) := by
  change (H.comap ((j).comp (inc Rₙ))).map _ = _
  rw [← Subgroup.comap_comap,Subgroup.map_comap_eq,h.normaliser_eq,pre_eq]
  exact inf_eq_right.mpr (Subgroup.comap_mono (hh.trans inf_le_left))

set_option maxHeartbeats 500000 in
/-- Example 3.10, all three cases. The full quotient is used when an
outer automorphism can occur. -/
theorem comparison (hr : ClassicalReductive E e) (π : B →ₐc[k] Aₙ)
    (hs : Function.Surjective (pull π)) (hk : (pull π).ker = (C).comap mₙ) :
    IsReductive k (Spec[k] B) ∧ ∀ H : Subgroup (X ≃ₗ[k] X), H ≤ N →
      (Relative E e K H ↔ IsGCompletelyReducible k B
        ((quotientImage π H).map (ev B).toMonoidHom)) := by
  obtain ⟨hb,hc⟩ := comparison_points hr P h.reductive π hs (hk.trans h.centraliser_eq.symm)
  refine ⟨hb,fun H hh => ?_⟩
  have he := hc (H.comap mₙ)
  rw [h.inclusion_preimage hh] at he
  exact he

end Actor

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
