import AlgGroups.Structure.Dynamic.Units.Centraliser
import CompleteReducibility.Relative.Descent.Conjugacy
import CompleteReducibility.Relative.Rationality.Descent.Representatives

/-! # Rational Levi witnesses under a centralizer hypothesis

A geometric witness gives a splitting of a rational filtration in
`C_K(H)`. Rationality of the centralizer lets us change that splitting
inside the centralizer, keeping both the parabolic and H fixed.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k A : Type u} [Field F] [Field k] [Algebra F k] [CommRing A] [HopfAlgebra F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {P H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}

local notation:max "Gr" => (k ⊗[F] A)

variable [IsAlgClosed k] [Algebra.FiniteType F A]

theorem descend_witness_centralizer (hG : IsReductive k (Spec[k] Gr))
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _)))
    (hP : IsRationalParabolic F K P)
    (h : HasRelativeLeviContaining k Gr K P H) : RationalWitness F K P H := by
  obtain ⟨c, hc, rfl⟩ := hP
  obtain ⟨a, rfl⟩ := hc.lift
  obtain ⟨g, hgK, hu, hl⟩ := h.exists_conjugator hG
  have hp := dynamicUnipotent_le_dynamicParabolic _ _ _ hu
  have := isReduced_of_isReductive hG
  have hd := hc.1.fil.conj_of_mem hp
  have hl' : H ≤ dynamicLevi k Gr
      (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k a)) :=
    fun x hx => (mem_dynamicLevi_conj_iff k Gr _ _ x).mpr (hl x hx)
  obtain ⟨d, hr, he, hm⟩ := hB.represent hd fun t => by
    refine ⟨?_, (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mp hl' t⟩
    obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective g
    change Spec.mapMulEquiv (cocharEval (k := k) (cocharConj u (K.cocharacter k a)) t) ∈
      K.pointsSubgroup (baseSpec k)
    rw [cocharEval_cocharConj, map_mul, map_mul, map_inv]
    exact mul_mem (mul_mem hgK (hc.eval_mem t)) (inv_mem hgK)
  refine ⟨d, ⟨hr, (K.exists_cocharacter_iff_hom_mem d).mp
    (K.exists_cocharacter_of_eval_mem d fun t => (hm t).1)⟩,
      (dynamicParabolic_conj_of_mem k Gr _ hp).symm.trans he, ?_⟩
  exact (le_dynamicLevi_iff_cocharEval_mem_centralizer _).mpr fun t => (hm t).2

/-- With rational centralizer, only the testing cocharacter needs a
rationality condition. -/
theorem rational_iff_geometric_witness (hG : IsReductive k (Spec[k] Gr))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _))) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      ∀ c : Cocharacter k (Spec[k] Gr), RationalIn F K c → H ≤ dynamicParabolic k Gr c →
        HasRelativeLeviContaining k Gr K (dynamicParabolic k Gr c) H := by
  constructor
  · intro h c hc hp
    obtain ⟨d, hd, he, hl⟩ := h.criterion hG _ ⟨c, hc, rfl⟩ hp
    obtain ⟨b, rfl⟩ := hd.lift
    exact ⟨b, he, hl⟩
  · intro h
    apply RelativeCocharacterCriterionOver.descend hG hf
    rintro _ ⟨c, hc, rfl⟩ hp
    exact descend_witness_centralizer hG hB ⟨c, hc, rfl⟩ (h c hc hp)

end AlgebraicGeometry.GroupScheme
