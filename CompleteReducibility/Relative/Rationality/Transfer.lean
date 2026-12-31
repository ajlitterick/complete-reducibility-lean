/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Rationality.Cell
import AlgGroups.Structure.Dynamic.SubgroupCell
import CompleteReducibility.Relative.Rationality.MinimalParabolic

/-! # Transferring one minimal rational witness

The only compatibility assumption concerns the parabolics being
compared. We isolate it from all the arguments with conjugators.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable (F) in
def RationallyCompatible (K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))) (P Q : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))) : Prop :=
  ∃ c d : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ RationalIn F K d ∧
    P = dynamicParabolic k (k ⊗[F] A₀) c ∧ Q = dynamicParabolic k (k ⊗[F] A₀) d ∧
    CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

/-- Each rational element of K ∩ U(c) factors inside K over F
as a product from P(d) and U(−d), if c and d commute. -/
theorem exists_rational_cell_factorization [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hc : RationalIn F K c) (hd : RationalIn F K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k (k ⊗[F] A₀) c) d)
    {u : (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))} (hr : u ∈ rationalPoints F k A₀)
    (hk : u ∈ K.pointsSubgroup (baseSpec k)) (hu : u ∈ dynamicUnipotent k (k ⊗[F] A₀) c) :
    ∃ a ∈ rationalPoints F k A₀, a ∈ K.pointsSubgroup (baseSpec k) ∧ a ∈ dynamicParabolic k (k ⊗[F] A₀) d ∧
      ∃ b ∈ rationalPoints F k A₀, b ∈ K.pointsSubgroup (baseSpec k) ∧
        b ∈ dynamicUnipotent k (k ⊗[F] A₀) d.neg ∧ u = a * b := by
  obtain ⟨a, rfl⟩ := hc.lift
  obtain ⟨b, rfl⟩ := hd.lift
  obtain ⟨p, hpk, hp, q, hqk, hq, rfl⟩ := exists_relative_cell_factorization a b hcd hk hu
  let z : dynamicParabolic k (k ⊗[F] A₀) (K.cocharacter k b).neg := ⟨q, hq⟩
  let l := limitMap k (k ⊗[F] A₀) (K.cocharacter k b).neg z
  have hlk : l ∈ K.pointsSubgroup (baseSpec k) := by
    apply limitMap_mem_pointsSubgroup_of_mem _ z _ hqk
    rw [← K.cocharacter_neg]
    exact mapMulEquiv_cocharEval_mem K b.neg
  have hl : l ∈ dynamicLevi k (k ⊗[F] A₀) (K.cocharacter k b) := by
    rw [← dynamicLevi_neg]
    exact limitMap_mem_dynamicLevi _ _ _ z
  have hpos := mul_mem hp (dynamicLevi_le_dynamicParabolic _ _ _ hl)
  have hneg : l⁻¹ * q ∈ dynamicUnipotent k (k ⊗[F] A₀) (K.cocharacter k b).neg :=
    inv_limitMap_mul_mem_dynamicUnipotent _ z
  have he : p * q = p * l * (l⁻¹ * q) := by group
  have hh := (mul_mem_rationalPoints_iff_cell hd.1 hpos hneg).mp (he ▸ hr)
  exact ⟨_, hh.1, mul_mem hpk hlk, hpos, _, hh.2, mul_mem (inv_mem hlk) hqk, hneg, he⟩

variable [Algebra.FiniteType F A₀]

/-- One minimal witness suffices for every compatible parabolic over H. -/
theorem IsMinimalRationalOvergroup.transfer (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hm : IsMinimalRationalOvergroup F K H P) (hw : RationalWitness F K P H)
    (ht : RationallyCompatible F K P Q) (hh : H ≤ Q) : RationalWitness F K Q H := by
  obtain ⟨c, d, hc, hd, rfl, rfl, hcd⟩ := ht
  have hl : dynamicLevi k (k ⊗[F] A₀) c ≤ dynamicLevi k (k ⊗[F] A₀) d := by
    rw [← dynamicLeviScheme_pointsSubgroup]
    apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _
      (isReductive_dynamicLevi_of_isReductive hG _) _ hcd
    change (dynamicLeviScheme k (k ⊗[F] A₀) c).pointsSubgroup _ ≤ _
    rw [dynamicLeviScheme_pointsSubgroup]
    exact hm.irreducible hc d hd hcd hh
  obtain ⟨u, hur, huk, hu, huL⟩ := hw.exists_conjugator hG hc
  obtain ⟨a, har, hak, ha, b, -, -, hb, rfl⟩ :=
    exists_rational_cell_factorization hc hd hcd hur huk hu
  apply hd.witness_of_conj har hak ha
  intro x hx
  rw [← dynamicParabolic_inter_neg, Subgroup.mem_inf]
  refine ⟨mul_mem (mul_mem (inv_mem ha) (hh hx)) ha, ?_⟩
  have hneg := ((le_dynamicLevi_iff _).mp hl).2 (huL x hx)
  have hbp := dynamicUnipotent_le_dynamicParabolic _ _ _ hb
  have he := mul_mem (mul_mem hbp hneg) (inv_mem hbp)
  rwa [show a⁻¹ * x * a = b * ((a * b)⁻¹ * x * (a * b)) * b⁻¹ by group]

/-- The compatibility required for ascent only concerns minimal
parabolics containing H which actually admit a witness. -/
theorem rational_criterion_of_minimal (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hm : IsMinimalRationalOvergroup F K H P) (hw : RationalWitness F K P H)
    (ht : ∀ Q, IsRationalParabolic F K Q → H ≤ Q → RationallyCompatible F K P Q) :
    RelativeCocharacterCriterionOver F K H :=
  fun Q hQ hq => hm.transfer hG hw (ht Q hQ hq) hq

theorem RationalCRInLevi.criterion_of_compatible (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalCRInLevi F K H c) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c)
    (ht : ∀ P, IsMinimalRationalOvergroup F K H P → P ≤ dynamicParabolic k (k ⊗[F] A₀) c →
      RationalWitness F K P H → ∀ Q, IsRationalParabolic F K Q → H ≤ Q →
        RationallyCompatible F K P Q) : RelativeCocharacterCriterionOver F K H := by
  obtain ⟨P, hm, hle, hw⟩ := h.exists_minimal_witness hG hc hh
  exact rational_criterion_of_minimal hG hm hw (ht P hm hle hw)

end AlgebraicGeometry.GroupScheme
