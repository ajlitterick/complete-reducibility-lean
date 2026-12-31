/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Combinations
import AlgGroups.Structure.Dynamic.MinimalParabolic
import AlgGroups.Structure.Dynamic.SubgroupCocharacters

/-! # Rational parabolics inside a rational Levi

The tests are stated in ambient coordinates. Cocharacters of K ∩ L(c)
are required to factor through the Levi ideal. Equality of the two
parabolics is required only on L(c).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

section Definitions

variable (F) (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) (H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) (c : Cocharacter k (Spec[k] (k ⊗[F] A₀)))

def RationalIrreducibleInLevi : Prop :=
  ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d →
    CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d → H ≤ dynamicParabolic k (k ⊗[F] A₀) d →
      dynamicLevi k (k ⊗[F] A₀) c ≤ dynamicParabolic k (k ⊗[F] A₀) d

def RationalCRInLevi : Prop :=
  ∀ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d →
    CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d → H ≤ dynamicParabolic k (k ⊗[F] A₀) d →
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧ CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) e ∧
      dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c =
        dynamicParabolic k (k ⊗[F] A₀) e ⊓ dynamicLevi k (k ⊗[F] A₀) c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) e

end Definitions

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

theorem RationalIrreducibleInLevi.cr (h : RationalIrreducibleInLevi F K H c) :
    RationalCRInLevi F K H c := by
  intro d hd hcd hh
  let e := trivialCocharacter k (Spec[k] (k ⊗[F] A₀))
  refine ⟨e, rationalIn_trivial, ?_, ?_, ?_⟩
  · exact ((ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff _ _).mp
      ⟨trivialCocharacter k _, ClosedSubgroupScheme.cocharacter_trivial _ _⟩)
  · rw [inf_eq_right.mpr (h d hd hcd hh), show dynamicParabolic k (k ⊗[F] A₀) e = ⊤ from
      dynamicParabolic_trivial _ _, top_inf_eq]
  · rw [show dynamicLevi k (k ⊗[F] A₀) e = ⊤ from dynamicLevi_trivial _ _]
    exact le_top

variable [IsAlgClosed k] [Algebra.FiniteType F A₀]

set_option maxHeartbeats 450000 in
/-- Also fix the representative of the larger parabolic. The
unipotent aligning it belongs to the smaller parabolic, so its
inverse can be used on the smaller defining cocharacter. -/
theorem IsRationalParabolic.align_below (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hQ : IsRationalParabolic F K Q) (hc : RationalIn F K c)
    (hle : Q ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    ∃ d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K d ∧ Q = dynamicParabolic k (k ⊗[F] A₀) d ∧
      CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d ∧
      Q = (Q ⊓ dynamicLevi k (k ⊗[F] A₀) c) ⊔ dynamicUnipotent k (k ⊗[F] A₀) c := by
  obtain ⟨d, hd, rfl⟩ := hQ
  have hp : IsRationalParabolic F K (dynamicParabolic k (k ⊗[F] A₀) c) := ⟨_, hc, rfl⟩
  obtain ⟨e, he, hp', hde⟩ := hp.align hG hd hle
  have hw : RationalWitness F K (dynamicParabolic k (k ⊗[F] A₀) c) (dynamicLevi k (k ⊗[F] A₀) d) :=
    ⟨e, he, hp', dynamicLevi_le_of_dynamicParabolic_le hG hde (hle.trans hp'.le)⟩
  obtain ⟨g, hg, hgK, hgU, hgL⟩ := hw.exists_conjugator hG hc
  have hu := BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle
  refine ⟨_, hd.conj (inv_mem hg) (inv_mem hgK),
    (dynamicParabolic_conj_of_mem k (k ⊗[F] A₀) d (inv_mem (hu hgU))).symm, ?_,
    (inf_eq_right.mpr hle).symm.trans (dynamicParabolic_inf_of_unipotent_le _ hu)⟩
  apply cocharFactorsThrough_dynamicLevi_of_le _ (cocharFactorsThrough_dynamicLeviIdeal _)
  intro x hx
  rw [mem_dynamicLevi_conj_iff, inv_inv] at hx
  have hh := hgL _ hx
  simp only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] at hh
  exact hh

/-- Levi projection of a rational witness for (P(d) ∩ L(c)) U(c). -/
theorem RationalWitness.project (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d) (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c)
    (hw : RationalWitness F K
      ((dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c) ⊔ dynamicUnipotent k (k ⊗[F] A₀) c) H) :
    ∃ e : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K e ∧ CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) e ∧
      dynamicParabolic k (k ⊗[F] A₀) d = dynamicParabolic k (k ⊗[F] A₀) e ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) e := by
  obtain ⟨m, hm⟩ := hc.exists_nsmul_add hd hcd
  obtain ⟨f, hf, -, hp, hl⟩ := hm m le_rfl
  rw [← hp] at hw
  obtain ⟨v, hvr, hvK, hv, hvL⟩ := hw.exists_conjugator hG hf
  let R := (dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c) ⊔ dynamicUnipotent k (k ⊗[F] A₀) c
  have hvR : v ∈ R := hp.le (dynamicUnipotent_le_dynamicParabolic _ _ _ hv)
  have hle : R ≤ dynamicParabolic k (k ⊗[F] A₀) c := sup_le
    (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _))
    (dynamicUnipotent_le_dynamicParabolic _ _ _)
  let V : dynamicParabolic k (k ⊗[F] A₀) c := ⟨v, hle hvR⟩
  let g := limitMap k (k ⊗[F] A₀) c V
  have hgL : g ∈ dynamicLevi k (k ⊗[F] A₀) c := limitMap_mem_dynamicLevi k (k ⊗[F] A₀) c V
  have hgR : g ∈ R := limitMap_mem_of_unipotent_le c V le_sup_right hvR
  have hg : g ∈ dynamicParabolic k (k ⊗[F] A₀) d :=
    ((sup_dynamicUnipotent_inf_dynamicLevi c
      (show dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c ≤ _ from inf_le_right)).le.trans
        inf_le_left) ⟨hgR, hgL⟩
  have hgK : g ∈ K.pointsSubgroup (baseSpec k) := by
    apply limitMap_mem_pointsSubgroup_of_mem c V _ hvK
    obtain ⟨a, ha⟩ := hc.lift
    rw [← ha]
    exact mapMulEquiv_cocharEval_mem K a
  refine ⟨_, hd.conj (hc.1.limit V hvr) hgK, hcd.conj_in_levi hgL,
    (dynamicParabolic_conj_of_mem _ _ _ hg).symm, fun x hx => ?_⟩
  apply (mem_dynamicLevi_conj_iff _ _ _ _ _).mpr
  let X : dynamicParabolic k (k ⊗[F] A₀) c := ⟨x, dynamicLevi_le_dynamicParabolic _ _ _ (hh hx)⟩
  have hz := hl.le (hvL x hx)
  have hret := limitMap_eq_self_of_mem_dynamicLevi c (V⁻¹ * X * V) hz.1
  rw [map_mul, map_mul, map_inv, limitMap_eq_self_of_mem_dynamicLevi c X (hh hx)] at hret
  exact (show g⁻¹ * x * g = v⁻¹ * x * v from hret).symm ▸ hz.2

end AlgebraicGeometry.GroupScheme
