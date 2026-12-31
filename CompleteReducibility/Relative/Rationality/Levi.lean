/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Conjugator
import CompleteReducibility.Relative.Parabolics.Nested
import CompleteReducibility.Relative.Rationality.Witnesses
import AlgGroups.Structure.Dynamic.ParabolicSums

/-! # Rational Levi witnesses and nested parabolics

In a reductive ambient group we descend the unique conjugating
unipotent. The acting subgroup may be arbitrary, and need not itself
have a ground-field model.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalWitness.mono (h : RationalWitness F K P Q) (hle : H ≤ Q) :
    RationalWitness F K P H := by
  obtain ⟨a, ha, rfl, hq⟩ := h
  exact ⟨a, ha, rfl, hle.trans hq⟩

theorem RationalIn.witness_of_conj (hd : RationalIn F K d)
    {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hg : g ∈ rationalPoints F k A₀) (hgK : g ∈ K.pointsSubgroup (baseSpec k))
    (hp : g ∈ dynamicParabolic k (k ⊗[F] A₀) d)
    (hl : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k (k ⊗[F] A₀) d) :
    RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) H :=
  ⟨_, hd.conj hg hgK, (dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) _ hp).symm,
    fun x hx => (mem_dynamicLevi_conj_iff k (k ⊗[F] A₀) _ _ x).mpr (hl x hx)⟩

variable [IsAlgClosed k]

/-- Descend a geometric witness at a rational parabolic if H is
defined over F and contains a detecting cocharacter. -/
theorem IsRationalParabolic.descend_witness (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) (hH : IsDefinedOver F H)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ P)
    (h : HasRelativeLeviContaining k (k ⊗[F] A₀) K P H) :
    RationalWitness F K P H := by
  obtain ⟨d, hd, rfl⟩ := hP
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨g, hgK, hu, hl⟩ := h.exists_conjugator hG
  have hr := mem_rationalPoints_of_conj_of_le hG hd.1 hH hc hle hu hl
  exact hd.witness_of_conj hr hgK (dynamicUnipotent_le_dynamicParabolic _ _ _ hu) hl

/-- Rational Levi subgroups of rational parabolics can be represented
over F whenever they have a geometric representative in K. -/
theorem IsRationalParabolic.descend_levi (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) (hc : c.hom ∈ K.pointsSubgroup (Gm k))
    (he : P = dynamicParabolic k (k ⊗[F] A₀) c) (hL : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) :
    RationalWitness F K P (dynamicLevi k (k ⊗[F] A₀) c) := by
  obtain ⟨a, rfl⟩ := (K.exists_cocharacter_iff_hom_mem c).mpr hc
  refine hP.descend_witness hG hL (c := K.cocharacter k a) (fun t => ?_) he.ge ⟨a, he, le_rfl⟩
  exact (killsIdeal_levi_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp (cocharFactorsThrough_dynamicLeviIdeal _) t)

theorem IsRationalParabolic.descend_pair (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) (hc : c.hom ∈ K.pointsSubgroup (Gm k))
    (he : P = dynamicParabolic k (k ⊗[F] A₀) c) (hL : IsDefinedOver F (dynamicLevi k (k ⊗[F] A₀) c)) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ P = dynamicParabolic k (k ⊗[F] A₀) d ∧
      dynamicLevi k (k ⊗[F] A₀) c = dynamicLevi k (k ⊗[F] A₀) d := by
  obtain ⟨d, hd, hp, hl⟩ := hP.descend_levi hG hc he hL
  have hcomm := cocharFactorsThrough_dynamicLevi_of_le hl (cocharFactorsThrough_dynamicLeviIdeal c)
  exact ⟨d, hd, hp, dynamicLevi_eq_of_commute_of_parabolic_eq hG hcomm.levi_symm
    (he.symm.trans hp)⟩

variable [Algebra.FiniteType F A₀]

/-- The forward implication of the cocharacter criterion needs no rationality
assumption on K. H can be any subgroup of geometric points. -/
theorem IsRelativelyGCompletelyReducibleOver.criterion (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : IsRelativelyGCompletelyReducibleOver F K H) : RelativeCocharacterCriterionOver F K H := by
  have := isReduced_of_isReductive hG
  intro P hP hp
  obtain ⟨c, he, hL, hl⟩ := h P hP.geometric hP.defined hp
  exact (hP.descend_levi hG ((K.exists_cocharacter_iff_hom_mem _).mp ⟨c, rfl⟩) he hL).mono hl

/-- With P(c) ≤ P, choose a representative of the larger member
commuting with the given rational c, still over F. -/
theorem IsRationalParabolic.align (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P) (hc : RationalIn F K c)
    (hle : dynamicParabolic k (k ⊗[F] A₀) c ≤ P) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ P = dynamicParabolic k (k ⊗[F] A₀) d ∧
      CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d := by
  have := isReduced_of_isReductive hG
  obtain ⟨a, rfl⟩ := hc.lift
  obtain ⟨b, he, hb⟩ := hP.geometric.exists_cocharacter_in_levi_of_le hle
  have hl := dynamicLevi_le_of_dynamicParabolic_le hG hb (hle.trans he.le)
  obtain ⟨d, hd, hdP, hdL⟩ := hP.descend_witness hG hc.1.levi
    (c := K.cocharacter k a) (fun t => (killsIdeal_levi_iff_mem _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (cocharFactorsThrough_dynamicLeviIdeal _) t)) hle ⟨b, he, hl⟩
  exact ⟨d, hd, hdP, (cocharFactorsThrough_dynamicLevi_of_le hdL
    (cocharFactorsThrough_dynamicLeviIdeal _)).levi_symm⟩

/-- The full unipotent conjugation version of the rational test at P(d).
Only the two representatives of that parabolic must descend. -/
theorem RationalWitness.exists_conjugator (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hd : RationalIn F K d) (h : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) H) :
    ∃ g ∈ rationalPoints F k A₀, g ∈ K.pointsSubgroup (baseSpec k) ∧
      g ∈ dynamicUnipotent k (k ⊗[F] A₀) d ∧ ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k (k ⊗[F] A₀) d := by
  have := isReduced_of_isReductive hG
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨c, hc, he, hl⟩ := h
  obtain ⟨a, rfl⟩ := hc.lift
  have hw : HasRelativeLeviContaining k (k ⊗[F] A₀) K (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k b))
      (dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k a)) := ⟨a, he, le_rfl⟩
  obtain ⟨g, hgK, hu, hgL⟩ := hw.exists_conjugator hG
  refine ⟨g, mem_rationalPoints_of_conj_of_le hG hd.1 hc.1.levi (c := K.cocharacter k a)
    (fun t => ?_) he.ge hu hgL, hgK, hu, fun x hx => hgL x (hl hx)⟩
  exact (killsIdeal_levi_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp (cocharFactorsThrough_dynamicLeviIdeal _) t)

end AlgebraicGeometry.GroupScheme
