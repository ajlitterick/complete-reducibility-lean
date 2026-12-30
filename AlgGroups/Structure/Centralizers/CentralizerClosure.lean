import AlgGroups.Structure.Centralizers.CentralizerUniversal
import AlgGroups.Foundations.Centralizers.TensorSpecialization
import AlgGroups.Structure.Algebra.LocalIdealTest

/-! # The scheme centralizer is unchanged by taking the closure of a point subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
    {S T : Type u} [CommRing T] [Algebra k T] [CommRing S] [Algebra k S]
    {x : WithConv (A →ₐ[k] T)} {y : WithConv (A →ₐ[k] S)}

lemma specializeRight_left (e : S →ₐ[k] k) :
    convPost k A (specializeRight T e)
      (convPost k A (Algebra.TensorProduct.includeLeft (S := k)) x) = x := by
  rw [convPost_comp,show (specializeRight T e).comp
    (Algebra.TensorProduct.includeLeft (S := k)) = AlgHom.id k T from
      Algebra.TensorProduct.lift_comp_includeLeft _ _ _]
  obtain ⟨f⟩ := x
  rw [convPost_apply]
  rfl

lemma specializeRight_right (e : S →ₐ[k] k) :
    convPost k A (specializeRight T e)
      (convPost k A (Algebra.TensorProduct.includeRight (A := T)) y) =
      convPost k A (Algebra.ofId k T) (convPost k A e y) := by
  rw [convPost_comp,convPost_comp]
  exact congrArg (fun f => convPost k A f y)
    (Algebra.TensorProduct.lift_comp_includeRight' _ _ _)

variable (Γ : Subgroup (WithConv (A →ₐ[k] k)))

theorem commuteTensor_closure_iff :
    CommuteTensor x (toConv (Ideal.Quotient.mkₐ k (vanishingIdeal k A Γ))) ↔
      ∀ g ∈ Γ, Commute x (convPost k A (Algebra.ofId k T) g) := by
  let y := toConv (Ideal.Quotient.mkₐ k (vanishingIdeal k A Γ))
  let l := convPost k A (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := T)
    (B := A ⧸ vanishingIdeal k A Γ)) x
  let r := convPost k A (Algebra.TensorProduct.includeRight (A := T)) y
  have he (g) (hg : g ∈ Γ) : convPost k A (specializeRight T (vanishingIdealLift k A Γ hg)) r =
      convPost k A (Algebra.ofId k T) g := by
    unfold r
    rw [specializeRight_right]
    congr 1
    unfold y
    rw [convPost_apply]
    rfl
  change l * r = r * l ↔ _
  constructor
  · intro h g hg
    have hc := congrArg (convPost k A (specializeRight T (vanishingIdealLift k A Γ hg))) h
    rw [map_mul,map_mul,he] at hc
    unfold l at hc
    rw [specializeRight_left] at hc
    exact hc
  intro h
  apply WithConv.ofConv_injective
  apply AlgHom.ext
  intro a
  apply closure_tensor_ext Γ
  intro g hg
  have hc : convPost k A (specializeRight T (vanishingIdealLift k A Γ hg)) (l * r) =
      convPost k A (specializeRight T (vanishingIdealLift k A Γ hg)) (r * l) := by
    rw [map_mul,map_mul,he]
    unfold l
    rw [specializeRight_left]
    exact h g hg
  rw [← convPost_ofConv_apply,← convPost_ofConv_apply,hc]

/-- Equality of Hopf ideals over every field, for affine groups of arbitrary type. -/
theorem centraliserIdeal_closure :
    centraliserIdeal k A (vanishingIdeal k A Γ) = centraliserSetIdeal k A Γ := by
  apply (ideal_eq_iff_local_points k _ _).mpr
  intro T _ _ _ x
  rw [kills_centraliserIdeal_iff_commuteTensor,commuteTensor_closure_iff,
    killsIdeal_centraliserSetIdeal_iff]
  refine forall₂_congr fun g _ => ?_
  rw [mul_inv_eq_iff_eq_mul]
  obtain ⟨f⟩ := g
  rw [convPost_apply]
  rfl

end AlgebraicGeometry.GroupScheme
