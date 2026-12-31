import AlgGroups.Structure.Subgroups.IntegralComponent
import AlgGroups.Structure.Subgroups.ReducedNormaliser
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Applications.Reductivity
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Actor

/-! # The normaliser and centraliser on the natural module -/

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
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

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

/-- Coordinate ring of the reduced normaliser. -/
abbrev normaliserRing (E : ClassicalForm k X) (e : X ≃ₗ[k] (Fin d → k))
    (K : Subgroup (X ≃ₗ[k] X)) :=
  let R' := classicalRing E e
  let P' := actorIdeal E e K
  R' ⧸ vanishingIdeal k R' (normaliserPoints k
    (Ideal.comap (Ideal.Quotient.mk P') (identityComponentIdeal k (R' ⧸ P'))))

/-- The representation of the normaliser on the ambient space. -/
def matrixMap (E : ClassicalForm k X) (e : X ≃ₗ[k] (Fin d → k))
    (K : Subgroup (X ≃ₗ[k] X)) : Pt (normaliserRing E e K) →* (X ≃ₗ[k] X) :=
  let R' := classicalRing E e
  let P' := actorIdeal E e K
  let J := vanishingIdeal k R' (normaliserPoints k
    (Ideal.comap (Ideal.Quotient.mk P') (identityComponentIdeal k (R' ⧸ P'))))
  (action (natural E e)).comp (inc J)

namespace Actor

variable (h : Actor E e K)
include h

lemma component_eq : P₀ = P := by
  have := h.domain
  exact component_comap_of_domain (k := k) P

lemma points_component (J : Ideal R) [J.IsHopfIdeal k] (hJ : J = P) :
    V J = K.comap j := by
  subst J
  exact h.points_eq

lemma normaliser_eq :
    (inc Rₙ).range = (normalizer (K : Set _)).comap j := by
  have := (comap_mk_hopfIdeal_properties (k := k) P (identityComponentIdeal k (R ⧸ P))).1
  have : IsDomain (R ⧸ P₀) := h.component_eq.symm ▸ h.domain
  rw [inc_range, (reduced_normaliser P₀).2,normaliser_points_eq,
    comap_normalizer_eq_of_le_range (h.le.trans (natural_range E e).ge)]
  congr 2
  exact h.points_component P₀ h.component_eq

lemma matrix_range : (matrixMap E e K).range = N := by
  change ((j).comp (inc Rₙ)).range = _
  rw [MonoidHom.range_comp, h.normaliser_eq, Subgroup.map_comap_eq, natural_range, inf_comm]

lemma centraliser_eq : (centraliserPoints k P₀).comap (inc Rₙ) = (C).comap (matrixMap E e K) := by
  have := (comap_mk_hopfIdeal_properties (k := k) P (identityComponentIdeal k (R ⧸ P))).1
  have he : V P₀ = K.comap j := h.points_component P₀ h.component_eq
  ext x
  rw [Subgroup.mem_comap,central_iff,he,Subgroup.mem_comap,mem_centralizer_iff]
  constructor
  · intro hc y hy
    obtain ⟨z,hz⟩ := (natural_range E e).ge (h.le hy)
    have hz' : z ∈ K.comap j := by rw [Subgroup.mem_comap,hz]; exact hy
    have ht := congrArg j (hc z hz').symm.eq
    rw [map_mul,map_mul,hz] at ht
    exact ht
  · intro hc z hz
    apply natural_injective (D := E) (e := e)
    rw [map_mul,map_mul]
    exact (hc _ hz).symm

end Actor

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
