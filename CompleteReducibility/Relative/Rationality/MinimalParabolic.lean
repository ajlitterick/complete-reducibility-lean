/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Rationality.Minima
import CompleteReducibility.Relative.Rationality.Reduction

/-! # Minimal rational witnesses -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F k : Type u} [Field F] [Field k] [Algebra F k]
  {A₀ : Type u} [CommRing A₀] [HopfAlgebra F A₀]

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A₀))} {c d e : Cocharacter k (Spec[k] (k ⊗[F] A₀))}
  {P Q H : Subgroup (Points (Spec[k] (k ⊗[F] A₀)) (baseSpec k))}

variable [IsAlgClosed k]

set_option maxHeartbeats 500000 in
/-- The implication from minimality does not require H ≤ L(c).
It does not require reductivity either. -/
theorem IsMinimalRationalOvergroup.irreducible [Algebra.FiniteType k (k ⊗[F] A₀)]
    (hm : IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c))
    (hc : RationalIn F K c) : RationalIrreducibleInLevi F K H c := by
  intro d hd hcd hh
  let M := dynamicParabolic k (k ⊗[F] A₀) d ⊓ dynamicLevi k (k ⊗[F] A₀) c
  obtain ⟨m, hf⟩ := hc.exists_nsmul_add hd hcd
  obtain ⟨f, hr, -, hp, -⟩ := hf m le_rfl
  have hP : IsRationalParabolic F K (M ⊔ dynamicUnipotent k (k ⊗[F] A₀) c) := ⟨f, hr, hp.symm⟩
  have hh' : H ≤ M ⊔ dynamicUnipotent k (k ⊗[F] A₀) c :=
    (le_inf hm.prop.2 hh).trans (dynamicParabolic_inf_le_sum_of_commute c d hcd)
  have hle := hm.2 ⟨hP, hh'⟩ (sup_le (inf_le_right.trans
    (dynamicLevi_le_dynamicParabolic _ _ _)) (dynamicUnipotent_le_dynamicParabolic _ _ _))
  have he : (M ⊔ dynamicUnipotent k (k ⊗[F] A₀) c) ⊓ dynamicLevi k (k ⊗[F] A₀) c = M :=
    sup_dynamicUnipotent_inf_dynamicLevi c inf_le_right
  exact (le_inf ((dynamicLevi_le_dynamicParabolic _ _ _).trans hle) le_rfl).trans
    (he.le.trans inf_le_left)

variable [Algebra.FiniteType F A₀]

/-- One rational minimal witness exists below any prescribed Levi in
which H passes the cocharacter test. -/
theorem RationalCRInLevi.exists_minimal_witness (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (h : RationalCRInLevi F K H c) (hc : RationalIn F K c)
    (hh : H ≤ dynamicLevi k (k ⊗[F] A₀) c) :
    ∃ P, IsMinimalRationalOvergroup F K H P ∧ P ≤ dynamicParabolic k (k ⊗[F] A₀) c ∧
      RationalWitness F K P H := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  have hp : IsRationalParabolic F K (dynamicParabolic k (k ⊗[F] A₀) c) := ⟨_, hc, rfl⟩
  obtain ⟨P, hm, hle⟩ := hp.exists_minimal (hh.trans (dynamicLevi_le_dynamicParabolic _ _ _))
  exact ⟨P, hm, hle, (rationalCRInLevi_iff_below hG hc hh).mp h P hm.prop.1 hm.prop.2 hle⟩

end AlgebraicGeometry.GroupScheme
