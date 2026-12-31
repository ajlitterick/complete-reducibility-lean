import CompleteReducibility.Lie.AdjointClosedOrbit
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.ClosedOrbits.Actors
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.LieAlgebras.NormaliserQuotient

/-!
# The closed orbits of Lie algebra tuples, journal Theorem 6.5 and Corollary 6.6

All closedness assertions concern polynomial functions on the indicated
affine space. In particular the inverse image in 6.6 is embedded in 𝔤ⁿ.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
open VectorOrbit

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "D" f:max => PointDerivation.map (k := k) f

/-- Equivariance identifies the projected orbit with the image-group orbit. -/
theorem image_adjoint (f : B →ₐc[k] A) (S : Subgroup (Pt A)) {I : Type}
    (v : I → PointDerivation k A) :
    (D f).compLeft I '' under (adjoint k A I) S v =
      under (adjoint k B I) (S.map (pull f)) (D f ∘ v) := by
  have he (g : Pt A) : (D f).compLeft I (adjoint k A I g v) =
      adjoint k B I (pull f g) (D f ∘ v) :=
    funext fun i => PointDerivation.map_Ad f g (v i)
  ext x
  constructor
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨_,⟨g,hg,rfl⟩,(he g).symm⟩
  · rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨_,⟨g,hg,rfl⟩,he g⟩

private lemma full_orbit_eq {W : Type u} [AddCommGroup W] [Module k W]
    {ρ : Representation k (Pt B) W} {v w : W} {S : Subgroup (Pt B)} (hw : w ∈ under ρ S v) :
    under ρ ⊤ w = under ρ ⊤ v := by
  obtain ⟨g,_,rfl⟩ := hw
  ext x
  constructor
  · rintro ⟨a,_,rfl⟩
    exact ⟨a*g,mem_top _,by rw [map_mul,mul_apply_eq_comp]⟩
  · rintro ⟨a,_,rfl⟩
    exact ⟨a*g⁻¹,mem_top _,by rw [← mul_apply_eq_comp,← map_mul,inv_mul_cancel_right]⟩

variable [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B]
  (hG : IsReductive k (Spec[k] A)) (K : Ideal A) [K.IsHopfIdeal k]
  (hK : IsReductive k (Spec[k] (A ⧸ K))) [_root_.IsReduced B]
local notation "D₀" => identityComponentIdeal k (A ⧸ K)
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) D₀
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I₀)
local notation "Nₐ" => A ⧸ Rₙ
local notation "Tₙ" => Subgroup.comap (inc Rₙ) (V K)
include hG hK

/-- Theorem 6.5. The group on the right is π(N), the whole quotient. -/
theorem theorem_6_5 (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker)
    (n : ℕ) (_hn : 0 < n) (v : Fin n → PointDerivation k Nₐ) :
    Closed k (under (adjoint k A (Fin n)) (V K) (subgroupLieMap k Rₙ ∘ v)) ↔
      Closed k (under (adjoint k B (Fin n)) ⊤ (D π ∘ v)) := by
  obtain ⟨_,_,_,_,_,_,_,_,⟨_,_,hres⟩,_⟩ := lemma_3_1 hG K hK
  have hQ := (hres B π hs hk).1
  rw [adjoint_closed_actor _ _ hG hK,adjoint_closed_top _ hQ,Set.range_comp,Set.range_comp]
  exact lie_comparison hG K hK π hs hk hr (Set.range v)

set_option maxHeartbeats 800000 in
/-- Corollary 6.6. The common condition P is compared with (2), (3)
and (4) respectively. The set X is the inverse image of dπ(K · v). -/
theorem corollary_6_6 (π : B →ₐc[k] Nₐ) (hs : Function.Surjective (pull π))
    (hk : (pull π).ker = (centraliserPoints k I₀).comap (inc Rₙ))
    (hr : kerIdeal π = vanishingIdeal k Nₐ (pull π).ker)
    (n : ℕ) (hn : 0 < n) (v : Fin n → PointDerivation k Nₐ) :
    let i := (subgroupLieMap k Rₙ).compLeft (Fin n)
    let p := (D π).compLeft (Fin n)
    let X := i '' (p ⁻¹' (p '' under (adjoint k Nₐ (Fin n)) Tₙ v))
    let P := Closed k (under (adjoint k A (Fin n)) (V K) (i v))
    (P ↔ Closed k (under (adjoint k B (Fin n)) ((Tₙ).map (pull π)) (p v))) ∧
      (P ↔ Closed k X) ∧
      (P ↔ ∀ w ∈ X, Closed k (under (adjoint k A (Fin n)) (V K) w)) := by
  intro i p X P
  let Y := under (adjoint k B (Fin n)) ((Tₙ).map (pull π)) (p v)
  have he : X = i '' (p ⁻¹' Y) := by
    unfold X p
    rw [image_adjoint]
    rfl
  have hi : Function.Injective i := fun _ _ h =>
    funext fun j => subgroupLieMap_injective Rₙ (congrFun h j)
  have hp : Function.Surjective p := by
    intro w
    choose z hz using fun j => differential_surjective π hs hr (w j)
    exact ⟨z,funext hz⟩
  have hT := image_actor_component hG K hK π hs hk
  have horb := theorem_6_5 hG K hK π hs hk hr n hn
  have hP : P ↔ Closed k Y := by
    have ht := under_component (rational_adjoint (I := Fin n)) _ hT (p v)
    have hq := under_component (rational_adjoint (I := Fin n)) ⊤ le_top (p v)
    exact (horb v).trans (hq.trans ht.symm)
  refine ⟨hP,?_,?_⟩
  · rw [he,closed_image_iff i hi,closed_preimage_iff p hp]
    exact hP
  · rw [he]
    constructor
    · rintro h _ ⟨w,hw,rfl⟩
      apply (horb w).mpr
      change Closed k (under (adjoint k B (Fin n)) ⊤ (p w))
      rw [full_orbit_eq (show p w ∈ Y from hw)]
      exact (horb v).mp h
    · exact fun h => h _ ⟨v,⟨1,one_mem _,by rw [map_one,one_apply_eq_self]⟩,rfl⟩

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
