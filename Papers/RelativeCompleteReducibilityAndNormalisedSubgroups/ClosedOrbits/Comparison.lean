import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.DirectComparison
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Normaliser.Main

/-! # Theorem 4.12 on closed orbits of tuples

Gruchot, Litterick and Röhrle, Theorem 4.12.
We use the regular-function presentation of Zariski closedness from
the orbit criterion. All tuples have positive finite length.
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

theorem closed_comparison [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
  (hk : (pull π).ker = Subgroup.comap (inc Rₙ) (centraliserPoints k I₀))
    (n : ℕ) (hn : 0 < n) (v : Fin n → Pt (A ⧸ Rₙ)) :
    Closed (V K) (inc Rₙ ∘ v) ↔ Closed ⊤ (pull π ∘ v) := by
  have ht := theorem_3 hG K hK π hs hk n hn (pointEquiv k (A ⧸ Rₙ) ∘ v)
  have hp := presents_quotient (K := Kₛ) K le_rfl le_rfl
  rw [MonoidHom.range_eq_top.mpr (transport_surjective π hs),
    zariskiClosedTupleOrbit_iff,zariskiClosedTupleOrbit_iff,← hp.points,inc_range] at ht
  have he {D : Type u} [CommRing D] [HopfAlgebra k D] (f : D →ₐc[k] (A ⧸ Rₙ)) :
      raw (fun i => affinePoints f ((pointEquiv k (A ⧸ Rₙ) ∘ v) i)) = pull f ∘ v := by
    ext i : 1
    apply (pointEquiv k D).injective
    exact (congrFun (raw_apply _) i).trans (affinePoints_apply f (v i))
  rw [he,he,show rawGroup (⊤ : Subgroup (Points (Spec[k] B) (baseSpec k))) = ⊤ from
    Subgroup.comap_top _] at ht
  exact ht

/-- Theorem 4.12. X is π⁻¹(π(K·v)), embedded in Gⁿ. -/
theorem theorem_4_12 [_root_.IsReduced B] (π : B →ₐc[k] (A ⧸ Rₙ)) (hs : Function.Surjective (pull π))
  (hk : (pull π).ker = Subgroup.comap (inc Rₙ) (centraliserPoints k I₀))
    (n : ℕ) (hn : 0 < n) (v : Fin n → Pt (A ⧸ Rₙ)) :
    let X := orbitFibre (inc Rₙ) (pull π) Tₙ v
    let P := Closed (V K) (inc Rₙ ∘ v)
    (P ↔ Closed ((Tₙ).map (pull π)) (pull π ∘ v)) ∧
    (P ↔ ClosedSet X) ∧ (P ↔ ∀ w ∈ X, Closed (V K) w) := by
  obtain ⟨_,_,h₂,h₁,_⟩ := remark_4_13 hG K hK π hs hk n v
  have h := (closed_comparison hG K hK π hs hk n hn v).trans
    (closed_iff_top _ (image_actor_component hG K hK π hs hk) _).symm
  exact ⟨h,h.trans h₂,h₁⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
