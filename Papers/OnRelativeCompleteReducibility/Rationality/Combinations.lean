import Papers.OnRelativeCompleteReducibility.Rationality.Levi

/-! # Sum and supporting combinations in the rational family -/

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

/-- If the larger parabolic is not a Levi, a supporting integral
combination of the defining cocharacters stays in the rational family
and produces a strict enlargement of the smaller one. -/
theorem RationalIn.exists_split (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d)
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d)
    (hn : ¬ dynamicParabolic k (k ⊗[F] A₀) d ≤ dynamicLevi k (k ⊗[F] A₀) d) :
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧ dynamicParabolic k (k ⊗[F] A₀) c < dynamicParabolic k (k ⊗[F] A₀) e ∧
      dynamicParabolic k (k ⊗[F] A₀) c = dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicParabolic k (k ⊗[F] A₀) e := by
  obtain ⟨a, rfl⟩ := hc.lift
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨e, m, n, -, -, he, hs, hi⟩ := exists_relative_parabolic_split hG a b hcd hle hn
  exact ⟨K.cocharacter k e, hc.combine hd (m := m) (n := -n)
    (fun t => by rw [he, cocharEval_zpow, cocharEval_zpow]), hs, hi⟩

theorem IsRationalParabolic.exists_strict_inf [Algebra.FiniteType F A₀]
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (hp : IsRationalParabolic F K P)
    (hq : IsRationalParabolic F K Q) (hle : P ≤ Q) (hn : ¬ IsRLevi k (k ⊗[F] A₀) Q) :
    ∃ S, IsRationalParabolic F K S ∧ P < S ∧ P = Q ⊓ S := by
  obtain ⟨c, hc, rfl⟩ := hp
  obtain ⟨d, hd, rfl, hcd⟩ := hq.align hG hc hle
  have hn' : ¬ dynamicParabolic k (k ⊗[F] A₀) d ≤ dynamicLevi k (k ⊗[F] A₀) d :=
    fun h => hn ⟨d, le_antisymm h (dynamicLevi_le_dynamicParabolic _ _ _)⟩
  obtain ⟨e, he, hlt, hi⟩ := hc.exists_split hG hd hcd hle hn'
  exact ⟨_, ⟨e, he, rfl⟩, hlt, hi⟩

end AlgebraicGeometry.GroupScheme
