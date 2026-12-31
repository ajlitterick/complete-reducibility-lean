import AlgGroups.Structure.Subgroups.ReducedNormaliser
import ReductiveReps.GIT.TupleOrbits.QuotientDescent
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.Actors

/-! # Remark 4.13

The subspace assertion and three comparisons here are independent of the
normaliser comparison theorems. In particular the proof of (3) → (4)
uses the subspace assertion and closedness in the ambient space.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open DisconnectedKempf RelativeOrbit
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

variable (hG : IsReductive k (Spec[k] A))
  (K : Ideal A) [K.IsHopfIdeal k] (hK : IsReductive k (Spec[k] (A ⧸ K)))
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k A K
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Tₙ" => Subgroup.comap (inc Rₙ) (V K)
include hK

include hG

set_option maxHeartbeats 800000 in
/-- Relative closedness of the K°- and K-orbits, (2) ↔ (3), (1) ↔ (4),
and (3) → (4) in Theorem 4.12. -/
theorem remark_4_13 [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ))
    (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = Subgroup.comap (inc Rₙ) (centraliserPoints k I₀))
    (n : ℕ) (v : Fin n → Pt (A ⧸ Rₙ)) :
    let X := orbitFibre (inc Rₙ) (pull π) Tₙ v
    ClosedOrbitsIn ((V D₀).map (inc K)) X ∧ ClosedOrbitsIn (V K) X ∧
    (Closed ((Tₙ).map (pull π)) (pull π ∘ v) ↔ ClosedSet X) ∧
    (Closed (V K) (inc Rₙ ∘ v) ↔ ∀ w ∈ X, Closed (V K) w) ∧
    (ClosedSet X → ∀ w ∈ X, Closed (V K) w) := by
  intro X
  have := isReduced_of_isReductive hK
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K D₀
  have : IsDomain (A ⧸ I₀) := isDomain_of_bialgEquiv e
  have hc : (pull π).ker.map (inc Rₙ) ≤ centralizer (V I₀ : Set (Pt A)) := by
    rw [hk,centraliser_points_eq]
    exact map_comap_le _ _
  have hn : (Tₙ).map (inc Rₙ) ≤ normalizer (V I₀ : Set (Pt A)) := by
    rw [← normaliser_points_eq]
    exact (map_le_range _ _).trans ((inc_range Rₙ).trans (reduced_normaliser I₀).2).le
  have hs₀ : ClosedOrbitsIn (V I₀) X :=
    orbitFibre_closedIn (mkH I₀) (inc_range _) hc hn
  have ha := actor_in_normaliser K hK
  have hi : ∀ g ∈ V K, ∀ x ∈ X, conjTuples (Fin n) g x ∈ X :=
    fun g hg => orbitFibre_invariant g (ha.ge hg)
  have hj : (V D₀).index ≠ 0 := index_killSubgroup_identityComponentIdeal_ne_zero
  have hsK : ClosedOrbitsIn (V K) X := by
    rw [← inc_range K]
    apply ClosedOrbitsIn.finite_extension _ (V D₀) hj
      (fun g => hi _ ((inc_range K).le ⟨g,rfl⟩))
    rwa [← comap_points]
  rw [← comap_points K D₀]
  refine ⟨hs₀,hsK,?_,⟨?_,fun h => h _ (mem_orbitFibre _ _ _ _)⟩,fun h => hsK.closed h hi⟩
  · obtain ⟨J,_,_,hm,_,_,_,_,⟨m,_,hres⟩,_⟩ := lemma_3_1 hG K hK
    obtain ⟨_,hf,hfin⟩ := hres B π hs hk
    exact closed_projection_iff π m hm hf hfin _ (image_actor_component hG K hK π hs hk) v
  · rw [← ha]
    apply orbitFibre_closed hc hn
    intro x
    rw [ha,← inc_range K,comap_points K D₀]
    exact closed_iff_of_finite_extension (inc K) (V D₀) (mkH I₀) hj
      ((inc_range _).trans (comap_points K D₀)) x

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
