import Papers.OnRelativeCompleteReducibility.Opposition.Incidence.CommutingOpposite
import Papers.OnRelativeCompleteReducibility.Parabolics.Cells.CompatibleCells

/-!
# Parabolics and the unipotent radical

For a connected reduced affine group and P = P(c), the conjugates
of P by the unipotent radical can share a maximal torus with P only
when the conjugating point belongs to P. Conversely, when P contains
the unipotent radical, commuting representatives can be chosen for
P and every other parabolic, just as in the reductive quotient.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A]

/-- Inside the open cell, a conjugate of P(c) containing the
image of c is already P(c), and the conjugator belongs to P(c). -/
theorem mem_parSubgroup_of_cell (c : Cocharacter k (Spec[k] A))
    {g : WithConv (A →ₐ[k] k)}
    (hg : ∃ u ∈ uniSubgroup k k c.neg, ∃ p ∈ parSubgroup k k c, g = u * p)
    (h : ∀ t : kˣ, g⁻¹ * cocharEval (k := k) c t * g ∈ parSubgroup k k c) :
    g ∈ parSubgroup k k c := by
  obtain ⟨u, hu, p, hp, rfl⟩ := hg
  have hl : u ∈ leviSubgroup k k c := by
    rw [mem_leviSubgroup_iff_commute]
    intro t
    let x := cocharEval (k := k) c t
    have hx : Spec.mapMulEquiv x ∈ dynamicLevi k A c :=
      (mem_dynamicLevi_mapMulEquiv_iff _ _ _ _).mpr (mem_leviSubgroup_cocharEval _ t)
    have hpu : u⁻¹ * x * u ∈ parSubgroup k k c := by
      rw [← WeightFiltration.parSubgroup_cocharConj_of_mem hp, mem_parSubgroup_cocharConj_iff,
        show p⁻¹ * (u⁻¹ * x * u) * p = (u * p)⁻¹ * x * (u * p) by group]
      exact h t
    have hneg := dynamicUnipotent_le_dynamicParabolic _ _ _
      ((mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mpr hu)
    rw [← dynamicParabolic_inter_neg] at hx
    have he : Spec.mapMulEquiv x = (Spec.mapMulEquiv u)⁻¹ * Spec.mapMulEquiv x * Spec.mapMulEquiv u := by
      apply conj_eq_self_of_opposite_unipotent c hx.1
        ((mem_dynamicUnipotent_mapMulEquiv_iff _ _ _ _).mpr hu)
      rw [← dynamicParabolic_inter_neg]
      refine Subgroup.mem_inf.mpr ⟨?_, mul_mem (mul_mem (inv_mem hneg) hx.2) hneg⟩
      rw [← map_inv, ← map_mul, ← map_mul, mem_dynamicParabolic_mapMulEquiv_iff]
      exact hpu
    rw [← map_inv, ← map_mul, ← map_mul] at he
    have hxu : x = u⁻¹ * x * u := Spec.mapMulEquiv.injective he
    change x * u = u * x
    rw [mul_assoc] at hxu
    exact (eq_inv_mul_iff_mul_eq.mp hxu).symm
  exact mul_mem (leviSubgroup_le_parSubgroup c k hl) hp

variable [Algebra.FiniteType k A] [IsDomain A]

/-- A conjugate by a point of the unipotent radical cannot contain
even a P(c)-conjugate of c unless that point already lies in P(c). -/
theorem mem_parSubgroup_of_unipotentRadical_conj
    (c : Cocharacter k (Spec[k] A)) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (unipotentRadicalIdeal k A) g)
    {p : WithConv (A →ₐ[k] k)} (hp : p ∈ parSubgroup k k c)
    (h : ∀ t : kˣ, g⁻¹ * cocharEval (k := k) (cocharConj p c) t * g ∈ parSubgroup k k c) :
    g ∈ parSubgroup k k c := by
  obtain ⟨B, _, _, _, _, f, -, -, hker, -, -⟩ :=
    isReductive_quotient_unipotentRadical (k := k) (A := A)
  have hu := unipotentRadical_spec (k := k) (A := A)
  have := hu.1
  have hfg : kPointsPullHom (k := k) f g = 1 := (hker g).mpr hg
  have hmem : kPointsPullHom (k := k) f (p⁻¹ * g) ∈ parSubgroup k k (cocharPush f c) := by
    rw [map_mul, map_inv, hfg, mul_one]
    exact inv_mem (kPointsPullHom_mem_parSubgroup_cocharPush f c hp)
  have hcell := exists_cell_factors_of_mem_parabolic f (unipotentRadicalIdeal k A) hu.2.2.1
    hker c hmem
  have ht : p⁻¹ * g ∈ parSubgroup k k c := by
    apply mem_parSubgroup_of_cell c hcell
    intro t
    rw [show (p⁻¹ * g)⁻¹ * cocharEval c t * (p⁻¹ * g) =
      g⁻¹ * cocharEval (cocharConj p c) t * g by rw [cocharEval_cocharConj]; group]
    exact h t
  simpa only [mul_inv_cancel_left] using mul_mem hp ht

/-- It suffices for the first parabolic alone to contain the
unipotent radical. The second can be arbitrary. -/
theorem exists_commuting_conjugates_of_unipotentRadical_le
    (c d : Cocharacter k (Spec[k] A))
    (hle : ∀ g : WithConv (A →ₐ[k] k), KillsIdeal k A (unipotentRadicalIdeal k A) g →
      g ∈ parSubgroup k k c) :
    ∃ p ∈ parSubgroup k k c, ∃ q ∈ parSubgroup k k d,
      CocharFactorsThrough (dynamicLeviIdeal k A (cocharConj q d)) (cocharConj p c) := by
  obtain ⟨B, _, _, _, _, f, -, hf, hker, -, hred⟩ :=
    isReductive_quotient_unipotentRadical (k := k) (A := A)
  obtain ⟨y, hy, h⟩ := exists_cocharConj_mem_parSubgroup hred (cocharPush f d) (cocharPush f c)
  obtain ⟨q, hq, rfl⟩ := (map_parSubgroup_cocharPush f d).ge ⟨hy, hf y⟩
  have hd : CocharFactorsThrough (dynamicParabolicIdeal k B (cocharPush f c))
      (cocharPush f (cocharConj q d)) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [killsIdeal_parabolic_iff, ← kPointsPullHom_cocharEval,
      cocharEval_cocharConj, map_mul, map_mul, map_inv, kPointsPullHom_cocharEval,
      ← cocharEval_cocharConj]
    exact h t
  obtain ⟨p, hp, he⟩ := exists_cocharConj_commuting_in_preimage f _
    (cocharFactorsThrough_dynamicParabolicIdeal (cocharPush f c)) hd
  obtain ⟨x, hx, hpx⟩ := exists_parSubgroup_kPointsPullHom_eq f c
    ((killsIdeal_parabolic_iff k (kPointsPullHom f p)).mp hp)
  have ht : kPointsPullHom (k := k) f (x⁻¹ * p) = 1 := by
    rw [map_mul, map_inv, hpx, inv_mul_cancel]
  have hm := mul_mem hx (hle _ ((hker _).mp ht))
  rw [mul_inv_cancel_left] at hm
  exact ⟨p, hm, q, hq, he⟩

end AlgebraicGeometry.GroupScheme
