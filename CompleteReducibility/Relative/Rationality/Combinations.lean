/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Levi

/-! # Positive combinations of commuting rational cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

/-- In the ambient group a large multiple of c plus d is rational
in K. We only need rationality of the two inputs and commutation. -/
theorem RationalIn.exists_nsmul_add [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧
      (∀ t : kˣ, cocharEval (k := k) e t =
        cocharEval (k := k) c t ^ m * cocharEval (k := k) d t) ∧
      dynamicParabolic k (k ⊗[F] A₀) e = (dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c) ⊔
        dynamicUnipotent k (k ⊗[F] A₀) c ∧ dynamicLevi k (k ⊗[F] A₀) e = dynamicLevi k (k ⊗[F] A₀) c ⊓ dynamicLevi k (k ⊗[F] A₀) d := by
  obtain ⟨a, rfl⟩ := hc.lift
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨m₀, hm⟩ := exists_relative_cocharacter_nsmul_add a b hcd
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨e, he, hp, hl⟩ := hm m h
  exact ⟨_, hc.combine hd (m := (m : ℤ)) (n := 1) (fun t => by
    rw [zpow_natCast, zpow_one, he]), he, hp, hl⟩

end AlgebraicGeometry.GroupScheme
