/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.SubgroupFiltration
import CompleteReducibility.Relative.Rationality.Family
import AlgGroups.Structure.Dynamic.ParabolicSums
import AlgGroups.Structure.Dynamic.NestedLevis

/-! # Choosing a rational representative inside a subgroup

Transport one of the given rational filtrations to a geometric Levi
of its parabolic. Descend the resulting splitting inside the subgroup
where it is needed.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

open WeightFiltration

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalIn.eval_mem (hc : RationalIn F K c) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨a, rfl⟩ := hc.lift
  exact mapMulEquiv_cocharEval_mem K a t

variable [IsAlgClosed k]

theorem WeightFiltration.FilDefinedOver.conj_of_mem [_root_.IsReduced (k ⊗[F] A₀)] [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hc : FilDefinedOver F c)
    {g : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hg : g ∈ dynamicParabolic k (k ⊗[F] A₀) c) :
    FilDefinedOver (A₀ := A₀) F (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) := by
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective g
  have hu := (mem_dynamicParabolic_mapMulEquiv_iff k (k ⊗[F] A₀) c u).mp hg
  change FilDefinedOver (A₀ := A₀) F (cocharConj (A := (k ⊗[F] A₀)) u c)
  intro i
  rw [wtFil_cocharConj hu]
  exact hc i

variable [Algebra.FiniteType F A₀]

/-- Changing the splitting inside the subgroup preserves both the
associated parabolic and the incidence with the subgroup. -/
theorem IsDefinedOver.represent (hH : IsDefinedOver F H)
    (hf : FilDefinedOver F c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalCochar F d ∧ dynamicParabolic k (k ⊗[F] A₀) c = dynamicParabolic k (k ⊗[F] A₀) d ∧
      ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ H := by
  obtain ⟨g, hg, hu, hr⟩ := hH.descend_cocharacter hf hc
  refine ⟨_, hr, (dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) _
    (dynamicUnipotent_le_dynamicParabolic _ _ _ hu)).symm, fun t => ?_⟩
  obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := (k ⊗[F] A₀)) (T := k)).surjective g
  change Spec.mapMulEquiv (cocharEval (k := k) (cocharConj (A := (k ⊗[F] A₀)) u c) t) ∈ H
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hg (hc t)) (inv_mem hg)

/-- If P has a geometric representative commuting with b and K ∩ H
is defined over F with L(b) ≤ H, represent P rationally in K ∩ H.
Only the intersection needs a ground-field structure. -/
theorem IsRationalParabolic.represent_inside (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hP : IsRationalParabolic F K P)
    (hH : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ H))
    (a : Cocharacter k K.carrier) (hp : P = dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a))
    {b : Cocharacter k (Spec[k] (k ⊗[F] A₀))} (hab : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) (K.cocharacter k a)) b)
    (hb : dynamicLevi k (k ⊗[F] A₀) b ≤ H) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ P = dynamicParabolic k (k ⊗[F] A₀) d ∧
      ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ H := by
  obtain ⟨c, hc, rfl⟩ := hP
  obtain ⟨z, rfl⟩ := hc.lift
  obtain ⟨u, hu, hL⟩ := leviConjugacy_of_isReductive hG K z a hp
  have hw := dynamicUnipotent_le_dynamicParabolic _ _ _ hu
  have hcomm := (cocharFactorsThrough_dynamicLevi_of_le hL.ge hab).levi_symm
  have := isReduced_of_isReductive hG
  have hf := hc.1.fil.conj_of_mem hw
  obtain ⟨d, hd, he, hm⟩ := hH.represent hf fun t => by
    constructor
    · rw [← cocharacter_conj_point]
      exact mapMulEquiv_cocharEval_mem K _ t
    · exact hb ((killsIdeal_levi_iff_mem _ _).mp
        ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp hcomm t))
  exact ⟨d, ⟨hd, (K.exists_cocharacter_iff_hom_mem d).mp
    (K.exists_cocharacter_of_eval_mem d fun t => (hm t).1)⟩,
    (dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) _ hw).symm.trans he, fun t => (hm t).2⟩

end AlgebraicGeometry.GroupScheme
