import Papers.OnRelativeCompleteReducibility.Rationality.Minima
import Papers.OnRelativeCompleteReducibility.Rationality.Reduction

/-! # Irreducibility and minimal parabolics over F -/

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

theorem RationalIrreducibleInLevi.minimalOvergroup (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hi : RationalIrreducibleInLevi F K H c) (hc : RationalIn F K c)
    (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) := by
  refine ⟨⟨⟨c, hc, rfl⟩, hh⟩, ?_⟩
  rintro Q ⟨hQ, hq⟩ hle
  obtain ⟨d, hd, rfl, hcd, -⟩ := hQ.align_below hG hc hle
  exact (dynamicParabolic_le_iff c).mpr
    ⟨hi d hd hcd hq, BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hle⟩

/-- For H in P(c), minimality is equivalent to the irreducibility
test for its projection onto L(c), expressed directly using H. -/
theorem minimalRationalOvergroup_iff (hG : IsReductive k (Spec[k] (k ⊗[F] A₀)))
    (hc : RationalIn F K c) (hh : H ≤ dynamicParabolic k (k ⊗[F] A₀) c) :
    IsMinimalRationalOvergroup F K H (dynamicParabolic k (k ⊗[F] A₀) c) ↔
      RationalIrreducibleInLevi F K H c :=
  ⟨fun hm => hm.irreducible hc, fun hi => hi.minimalOvergroup hG hc hh⟩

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

/-- Proposition 5.5(ii) from left to right, for arbitrary K. -/
theorem RelativeCocharacterCriterionOver.irreducibleInMinimalLevi
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : RelativeCocharacterCriterionOver F K H)
    (hc : RationalIn F K c) (hm : IsMinimalRationalLevi F K H (dynamicLevi k (k ⊗[F] A₀) c)) :
    RationalIrreducibleInLevi F K H c :=
  (hm.cr_iff_irreducible hc).mp (h.inLevi hG hc hm.prop.2)

/-- Theorem 5.6(i) implies (iii) for the cocharacter formulation.
No connectedness or assumption on K is needed. -/
theorem RelativeCocharacterCriterionOver.exists_irreducibleInLevi
    (hG : IsReductive k (Spec[k] (k ⊗[F] A₀))) (h : RelativeCocharacterCriterionOver F K H) :
    ∃ c : Cocharacter k (Spec[k] (k ⊗[F] A₀)), RationalIn F K c ∧ H ≤ dynamicLevi k (k ⊗[F] A₀) c ∧ RationalIrreducibleInLevi F K H c := by
  have := Algebra.FiniteType.isNoetherianRing k (k ⊗[F] A₀)
  obtain ⟨c, hc, hm⟩ := exists_minimal_rational_levi (F := F) (K := K) (H := H)
  exact ⟨c, hc, hm.prop.2, h.irreducibleInMinimalLevi hG hc hm⟩

end AlgebraicGeometry.GroupScheme
