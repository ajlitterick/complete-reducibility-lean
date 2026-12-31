import AlgGroups.Structure.Rationality.GaloisConjugation
import AlgGroups.Structure.Rationality.Intersection
import AlgGroups.Structure.Rationality.SeparableDescent
import AlgGroups.Structure.Rationality.SeparableTorus

/-! # The centraliser of a defined torus in a defined subgroup -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct
universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k]
  [CommRing A] [HopfAlgebra F A]
  {D S : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}
  {c : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Sep" => (separableClosure F k)
local notation:max "Ge" => (k ⊗[Sep] (Sep ⊗[F] A))
local notation:max "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)
local notation "φ" => BialgEquiv.symm (towerEquiv F Sep k A)

private theorem twist_centralizer (γ : k ≃ₐ[F] k) (hs : IsDefinedOver F S)
    {x : Pt} (hx : Spec.mapMulEquiv x ∈ centralizer (S : Set _)) :
    Spec.mapMulEquiv (twist γ x) ∈ centralizer (S : Set _) := by
  rw [mem_centralizer_iff] at hx ⊢
  intro y hy
  obtain ⟨u,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective y
  have h := hx (Spec.mapMulEquiv (twist γ⁻¹ u)) (twist_mem γ⁻¹ hs hy)
  rw [← map_mul,← map_mul] at h
  have ht := congrArg (twist γ) (Spec.mapMulEquiv.injective h)
  rw [map_mul,map_mul,twist_mul,mul_inv_cancel,twist_one] at ht
  rw [← map_mul,← map_mul,ht]

variable [IsAlgClosed k] [Algebra.FiniteType F A]

set_option maxHeartbeats 500000 in
private theorem defined_inf_extended (hd : IsDefinedOver F D) (hr : RationalAt Sep c)
    (hc : ∀ t, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ D) :
    IsDefinedOver Sep (extendedSubgroup (F := F) (k := k) (A := A) Sep
      (D ⊓ dynamicLevi k Gr c)) := by
  rw [extendedSubgroup, Subgroup.map_inf _ _ _ (transferPoints_bijective φ).1,transfer_levi]
  apply (defined_in_tower Sep hd).inf_levi ((rationalAt_iff Sep c).mp hr)
  intro t
  rw [transferCochar, ← affinePoints_cocharEval]
  exact ⟨_,hc t,rfl⟩

/-- Intersect with C(S). Over the separable closure S supplies a
cocharacter defining this Levi. Galois invariance then gives descent. -/
theorem defined_inf_centralizer (hd : IsDefinedOver F D) (hs : IsDefinedOver F S)
    (hr : RationalAt Sep c) (hc : ∀ t, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ D)
    (he : centralizer (S : Set _) = dynamicLevi k Gr c) :
    IsDefinedOver F (D ⊓ centralizer (S : Set _)) := by
  constructor
  · rw [he]
    intro x hx
    refine ⟨hd.1 x (fun a ha => hx a fun y hy => ha y hy.1),?_⟩
    apply (killsIdeal_levi_iff_mem c x).mp
    exact fun a ha => hx a fun y hy => (killsIdeal_levi_iff_mem c y).mpr hy.2 a ha
  · apply descend_separable_ideal
    · intro γ a ha x hx
      have hm := twist_mem γ⁻¹ hd hx.1
      have ht := twist_centralizer γ⁻¹ hs (x := x) hx.2
      have eq := twist_semi γ (twist γ⁻¹ x) a
      rw [twist_mul,mul_inv_cancel,twist_one,ha _ ⟨hm,ht⟩,map_zero] at eq
      exact eq
    · obtain ⟨J,hJ⟩ := (defined_inf_extended hd hr hc).2
      rw [extendedSubgroup,transfer_vanishing] at hJ
      rw [he]
      exact ⟨J,hJ⟩

end AlgebraicGeometry.GroupScheme
