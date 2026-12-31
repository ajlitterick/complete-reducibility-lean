/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Descent.Enlargement
import CompleteReducibility.Relative.Rationality.Levi

/-! # Descent from rational cocharacters to relative complete reducibility -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

/-- If the enlargement has a rational witness for H, its defining
cocharacter can be moved into position without leaving P. -/
theorem RationalWitness.position (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hd : RationalIn F K d)
    (hm : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ P)
    (hu : dynamicUnipotent k (k ⊗[F] A₀) d ≤ P)
    (hw : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) d) H) :
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧
      (∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) e t) ∈ P) ∧
      dynamicParabolic k (k ⊗[F] A₀) e = dynamicParabolic k (k ⊗[F] A₀) d ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  obtain ⟨g, hg, hgK, hgu, hl⟩ := hw.exists_conjugator hG hd
  exact ⟨_, hd.conj hg hgK, cocharEval_conj_mem (hu hgu) hm,
    dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) d (dynamicUnipotent_le_dynamicParabolic _ _ _ hgu),
    fun x hx => (mem_dynamicLevi_conj_iff k (k ⊗[F] A₀) _ _ x).mpr (hl x hx)⟩

/-- Intersect with a rational Levi of the enlargement. The sum of
the defining ideals is radical because its defining cocharacter lands
in the original parabolic. -/
theorem RelativeCocharacterCriterionOver.descend (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hK : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (h : RelativeCocharacterCriterionOver F K H) :
    IsRelativelyGCompletelyReducibleOver F K H := by
  rintro _ ⟨a, rfl⟩ hp hh
  obtain ⟨d, hd, hm, hle, hu⟩ := exists_rational_enlargement hG hK a hp
  obtain ⟨e, he, hm', heq, hl⟩ := (h _ ⟨d, hd, rfl⟩ (hh.trans hle)).position hG hd hm
    (hu.ge.trans (dynamicUnipotent_le_dynamicParabolic _ _ _))
  obtain ⟨b, rfl⟩ := he.lift
  have ha : IsRelativeRParabolic k (k ⊗[F] A₀) K (dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k a)) := ⟨a, rfl⟩
  obtain ⟨z, hz, hcomm⟩ := ha.exists_cocharacter_in_levi_of_mem hm'
  have hle' := hz.ge.trans (hle.trans heq.ge)
  have hu' := (dynamicUnipotent_antitone hG hz.le).trans
    (hu.le.trans (dynamicUnipotent_antitone hG heq.le))
  have he' := inf_dynamicLevi_eq_of_unipotent_le hG hcomm.levi_symm hle' hu'
  rw [← hz] at he'
  exact ⟨z, hz, he' ▸ hp.inf_levi he.1 hm', (le_inf hh hl).trans he'.le⟩

end AlgebraicGeometry.GroupScheme
