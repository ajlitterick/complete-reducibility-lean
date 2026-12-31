import AlgGroups.Structure.Radical.ConnectedImage
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.BlockTest
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.ProjectionImage

/-! # Closed connected reductive actors in Example 3.10 -/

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
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation "L" => GLHopf k (Fin d)

open Subgroup

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [IsDomain A]
  {D : ClassicalForm k W} {E : ClassicalForm k X} {e : X ≃ₗ[k] (Fin d → k)}
  {K : Subgroup (X ≃ₗ[k] X)}

local notation "R" => classicalRing E e
local notation "I" => classicalIdeal E e

/-- The hypotheses of Theorem 1 for a connected actor in a classical group. -/
structure Actor (E : ClassicalForm k X) (e : X ≃ₗ[k] (Fin d → k))
    (K : Subgroup (X ≃ₗ[k] X)) : Prop where
  le : K ≤ classical E e
  points_eq : killSubgroup (k := k) (actorIdeal E e K) = K.comap (action (natural E e))
  domain : IsDomain (classicalRing E e ⧸ actorIdeal E e K)
  reductive : IsReductive k (Spec[k] (classicalRing E e ⧸ actorIdeal E e K))

lemma pre_eq (E : ClassicalForm k X) (e : X ≃ₗ[k] (Fin d → k)) (K : Subgroup (X ≃ₗ[k] X)) :
    (points e K).comap (inc (classicalIdeal E e)) = K.comap (action (natural E e)) := by
  ext g
  rw [Subgroup.mem_comap, Subgroup.mem_comap, natural_action]
  rfl

set_option maxHeartbeats 700000 in
lemma actor_of_image (hA : IsReductive k (Spec[k] A)) (f : L →ₐc[k] A)
    (he : points e K = (pull f).range) (hk : K ≤ classical E e) : Actor E e K := by
  have h (b : L) (hb : b ∈ I) : f b = 0 := by
    apply eq_zero_of_forall_ofConv (k := k)
    intro x
    have hx : pull f x ∈ points e (classical E e) := hk (show pull f x ∈ points e K from
      he.ge ⟨x,rfl⟩)
    rw [points_classical,mem_killSubgroup_iff] at hx
    exact hx b hb
  let q := quotLiftBialgHom I f h
  have eq : (inc I).comp (pull q) = pull f := by
    rw [← kPointsPullHom_comp,show q.comp (mkH I) = f from
      BialgHom.ext (quotLiftBialgHom_mk I f h)]
  have hq : (points e K).comap (inc I) = (pull q).range := by
    rw [he, ← eq, MonoidHom.range_comp, Subgroup.comap_map_eq_self_of_injective
      (kPointsPullHom_mk_injective (k := k) I)]
  obtain ⟨hd,hr,hp⟩ := connected_reductive_image hA q hq
  exact ⟨hk,hp.trans (pre_eq E e K),hd,hr⟩

lemma actor_of_rational (hA : IsReductive k (Spec[k] A)) {ρ : Representation k (Pt A) X}
    (hr : IsRational ρ) (hk : (action ρ).range ≤ classical E e) :
    Actor E e (action ρ).range := by
  obtain ⟨f,hf⟩ := coords_of_rational e hr
  apply actor_of_image hA f _ hk
  ext x
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨g,(coord e).injective ((hf g).trans hg)⟩
  · rintro ⟨g,rfl⟩
    exact ⟨g,(hf g).symm⟩

lemma BlockEmbedding.actor {m : ℕ} {b : W ≃ₗ[k] (Fin m → k)}
    {p : (W ≃ₗ[k] W) →* (X ≃ₗ[k] X)}
    (h : BlockEmbedding b p) (hr : ClassicalReductive D b)
    (hk : (classical D b).map p ≤ classical E e) : Actor E e ((classical D b).map p) := by
  obtain ⟨f,_,he⟩ := BlockEmbedding.actor_embedding e h D
  exact actor_of_image hr f he hk

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
