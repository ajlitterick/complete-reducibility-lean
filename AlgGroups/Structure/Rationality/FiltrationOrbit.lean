/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.GroundSubgroup
import AlgGroups.Structure.Dynamic.CocharacterGalois

/-! # The finite orbit of a relative cocharacter filtration -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

namespace WeightFiltration

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem counit_semi (γ : k ≃ₐ[F] k) (x : (k ⊗[F] A₀)) :
    Coalgebra.counit (R := k) (semi γ x) = γ (Coalgebra.counit (R := k) x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s a =>
    rw [semi_tmul, TensorProduct.counit_tmul, TensorProduct.counit_tmul]
    simp [Algebra.smul_def]

/-- The semilinear identity for weight projections also determines
the semilinear action on the Laurent coefficients. -/
theorem coeff_conjugate {γ : k ≃ₐ[F] k}
    (hd : ∀ n x, wtProj d n (semi γ x) = semi γ (wtProj c n x)) (a : A₀) (n : ℤ) :
    (cocharAlg (A := (k ⊗[F] A₀)) k d (1 ⊗ₜ[F] a)).coeff n =
      γ ((cocharAlg (A := (k ⊗[F] A₀)) k c (1 ⊗ₜ[F] a)).coeff n) := by
  have ht := hd n (1 ⊗ₜ[F] a)
  rw [semi_tmul, map_one] at ht
  rw [← counit_wtProj, ← counit_wtProj, ht, counit_semi]

theorem factors_conjugate {γ : k ≃ₐ[F] k}
    (hd : ∀ n x, wtProj d n (semi γ x) = semi γ (wtProj c n x))
    {I : Ideal A₀} (hc : CocharFactorsThrough (extendIdeal F k I) c) :
    CocharFactorsThrough (extendIdeal F k I) d := by
  change extendIdeal F k I ≤ RingHom.ker (cocharAlg (A := (k ⊗[F] A₀)) k d).toRingHom
  apply Ideal.map_le_iff_le_comap.mpr
  intro a ha
  change cocharAlg (A := (k ⊗[F] A₀)) k d (1 ⊗ₜ[F] a) = 0
  have hm := Ideal.mem_map_of_mem (Algebra.TensorProduct.includeRight : A₀ →ₐ[F] (k ⊗[F] A₀)).toRingHom ha
  change (1 : k) ⊗ₜ[F] a ∈ extendIdeal F k I at hm
  ext n
  rw [coeff_conjugate hd, hc _ hm]
  simp

/-- Membership in an F-defined subgroup is preserved by twisting. -/
theorem mem_conjugate [IsAlgClosed k] (hH : IsDefinedOver F H)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    {γ : k ≃ₐ[F] k} (hd : ∀ n x, wtProj d n (semi γ x) = semi γ (wtProj c n x))
    (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ H := by
  obtain ⟨I, -, he⟩ := hH.exists_hopfIdeal
  have hc' : CocharFactorsThrough (extendIdeal F k I) c := by
    rw [← he, cocharFactorsThrough_iff_forall_cocharEval]
    exact fun s a ha => ha _ (hc s)
  have hd' := factors_conjugate hd hc'
  rw [← he] at hd'
  exact hH.1 _ ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd' t)

end WeightFiltration

end AlgebraicGeometry.GroupScheme
