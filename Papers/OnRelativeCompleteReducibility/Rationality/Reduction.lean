import Papers.OnRelativeCompleteReducibility.Rationality.Below

/-! # Projecting rational complete reducibility to a Levi -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

set_option maxHeartbeats 600000 in
/-- The rational cocharacter test inside L(c) is exactly the ambient
witness test restricted to rational members lying below P(c). -/
theorem rationalCRInLevi_iff_below (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    RationalCRInLevi F K H c ↔
      ∀ Q, IsRationalParabolic F K Q → H ≤ Q → Q ≤ dynamicParabolic k (k ⊗[F] A₀) c →
        RationalWitness F K Q H := by
  constructor
  · intro h Q hQ hq hle
    obtain ⟨d, hd, rfl, hcd, he⟩ := hQ.align_below hG hc hle
    obtain ⟨e, hr, hce, hi, hl⟩ := h d hd hcd hq
    obtain ⟨m, hm⟩ := hc.exists_nsmul_add hr hce
    obtain ⟨f, hf, -, hp, hL⟩ := hm m le_rfl
    exact ⟨f, hf, by rw [hp, ← hi]; exact he, (le_inf hh hl).trans hL.ge⟩
  · intro h d hd hcd hp
    let R := (dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c) ⊔ dynamicUnipotent k (k ⊗[F] A₀) c
    have hR : IsRationalParabolic F K R := by
      obtain ⟨m, hm⟩ := hc.exists_nsmul_add hd hcd
      obtain ⟨f, hf, -, he, -⟩ := hm m le_rfl
      exact ⟨f, hf, he.symm⟩
    have hw := h R hR ((le_inf hp hh).trans le_sup_left) (sup_le
      (inf_le_right.trans (dynamicLevi_le_dynamicParabolic k (k ⊗[F] A₀) c))
      (dynamicUnipotent_le_dynamicParabolic k (k ⊗[F] A₀) c))
    obtain ⟨e, he, hce, heq, hl⟩ := hw.project hG hc hd hcd hh
    exact ⟨e, he, hce, by rw [heq], hl⟩

/-- The forward implication of Proposition 5.5(i) for the
cocharacter formulation, for arbitrary closed geometric K. -/
theorem RelativeCocharacterCriterionOver.inLevi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RelativeCocharacterCriterionOver F K H) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) : RationalCRInLevi F K H c :=
  (rationalCRInLevi_iff_below hG hc hh).mpr fun Q hp hq _ => h Q hp hq

end AlgebraicGeometry.GroupScheme
