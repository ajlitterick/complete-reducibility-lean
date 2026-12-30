import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Product
import Papers.OnRelativeCompleteReducibility.Rationality.Defined.Family
import Papers.OnRelativeCompleteReducibility.Rationality.Levis.FullLevi

/-! # A defined Levi determines a defined opposite

The proof uses only the ambient group. The cocharacter defining the
pair need not descend, and the field need not be perfect.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

theorem RationalCochar.unipotent [_root_.IsReduced (k ⊗[F] A₀)] (hc : RationalCochar F c) :
    IsDefinedOver F (dynamicUnipotent k (k ⊗[F] A₀) c) := by
  obtain ⟨c₀, rfl⟩ := hc
  apply isDefinedOver_of_isReduced (dynamicUnipotentIdeal F A₀ c₀)
  · intro x
    rw [← dynamicUnipotentIdeal_cocharExt]
    exact (killsIdeal_unipotent_iff_mem _ _).symm
  · rw [← dynamicUnipotentIdeal_cocharExt]
    exact isReduced_dynamicUnipotent _

theorem ComponentExtension.defined_opposite (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (he : ComponentExtension k (k ⊗[F] A₀) (dynamicParabolic k (k ⊗[F] A₀) c) (dynamicParabolic k (k ⊗[F] A₀) d))
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d)
    (hl : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) (hd : RationalCochar F d) :
    IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c.neg) := by
  have := isReduced_of_isReductive hG
  have hn : RationalCochar F d.neg := by
    obtain ⟨d₀, rfl⟩ := hd
    exact ⟨d₀.neg, cocharExt_neg _⟩
  refine hl.of_mul hn.unipotent
    ((dynamicLevi_neg c).ge.trans (dynamicLevi_le_dynamicParabolic _ _ _))
    (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ (dynamicParabolic_neg_le hG hcd he.1))
    ?_ (he.opposite_decomp hG hcd)
  intro x hx
  refine (killsIdeal_parabolic_iff_mem _ _).mp fun a ha => hx _ ?_
  exact fun y hy => (killsIdeal_parabolic_iff_mem _ _).mpr hy a ha

/-- Simultaneously align a rational enlargement of P(d) with a prescribed
defined Levi in P(c). Its cocharacter commutes with every cocharacter
of the smaller Levi. -/
theorem exists_aligned_enlargement (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hl : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) d))
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d) :
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalCochar F e ∧
      ComponentExtension k (k ⊗[F] A₀) (dynamicParabolic k (k ⊗[F] A₀) d) (dynamicParabolic k (k ⊗[F] A₀) e) ∧
      dynamicLevi k (k ⊗[F] A₀) c ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  have := isReduced_of_isReductive hG
  let G := ClosedSubgroupScheme.top (Spec[k] (k ⊗[F] A₀))
  have h : IsDefinedParabolic F G (dynamicParabolic k (k ⊗[F] A₀) d) :=
    ⟨isRelativeRParabolic_top_iff.mpr ⟨_, rfl⟩, hp⟩
  have hg : IsDefinedOver F (G.pointsSubgroup (baseSpec k)) := by
    rw [ClosedSubgroupScheme.top_pointsSubgroup]
    exact definedOver_top
  obtain ⟨Q, hq, he⟩ := h.extend hG hg
  obtain ⟨a, rfl⟩ := (G.exists_cocharacter_iff_hom_mem c).mpr
    (by rw [ClosedSubgroupScheme.top_pointsSubgroup]; exact Subgroup.mem_top _)
  obtain ⟨e, hr, rfl, hL⟩ := hq.align_defined hG hl (hle.trans he.1)
  exact ⟨e, hr.1, he, hL⟩

theorem isDefinedOver_opposite (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c)) (hl : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) :
    IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) c.neg) := by
  obtain ⟨e, hr, he, hle⟩ := exists_aligned_enlargement hG hl hp le_rfl
  have hc := cocharFactorsThrough_dynamicLevi_of_le hle (cocharFactorsThrough_dynamicLeviIdeal c)
  exact he.defined_opposite hG hc.levi_symm hl hr

/-- For commuting representatives, defined Levis propagate upwards. -/
theorem isDefinedOver_levi_of_le (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hl : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) (hp : IsDefinedOver F (dynamicParabolic k (k ⊗[F] A₀) d))
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d) :
    IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) d) := by
  obtain ⟨e, hr, he, hL⟩ := exists_aligned_enlargement hG hl hp hle
  have hcomm := cocharFactorsThrough_dynamicLevi_of_le hL hcd
  have hm := he.eval (cocharFactorsThrough_dynamicLeviIdeal e).eval_mem_parabolic
  rw [← he.inf_levi hG hcomm.levi_symm]
  exact hp.inf_levi hr hm

end AlgebraicGeometry.GroupScheme
