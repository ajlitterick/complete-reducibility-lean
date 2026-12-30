import Papers.OnRelativeCompleteReducibility.Parabolics.Cells.CellQuotient
import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.ConjugateLevi
import CompleteReducibility.DisconnectedKempf

/-!
# Commuting representatives across an opposite

In any connected reduced affine algebraic group move two cocharacters
to commute. The second moves within its own parabolic. The first can
be moved by a product from its parabolic and the opposite parabolic.
Use the reductive quotient to find the parabolic factors, then lift
commutation by conjugating inside the preimage of a single parabolic.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A B : Type u} [Field k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A]
  [CommRing B] [HopfAlgebra k B]

/-- Cocharacters with images in the same closed subgroup can be made
to commute by moving just the first inside the preimage. -/
theorem exists_cocharConj_commuting_in_preimage (f : B →ₐc[k] A)
    (I : Ideal B) [I.IsHopfIdeal k] {c d : Cocharacter k (Spec[k] A)}
    (hc : CocharFactorsThrough I (cocharPush f c))
    (hd : CocharFactorsThrough I (cocharPush f d)) :
    ∃ g : WithConv (A →ₐ[k] k), KillsIdeal k B I (kPointsPullHom f g) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A d) (cocharConj g c) := by
  let π := kPointsPullHom (k := k) f
  let Γ := (killSubgroup (k := k) I).comap π
  let J := vanishingIdeal k A Γ
  let D := ClosedSubgroupScheme.ofHopfIdeal k A J
  have h {a : Cocharacter k (Spec[k] A)} (ha : CocharFactorsThrough I (cocharPush f a)) :
      CocharFactorsThrough J a := by
    rw [cocharFactorsThrough_iff_forall_cocharEval] at ha ⊢
    intro s b hb
    apply (mem_vanishingIdeal_iff k A Γ b).mp hb
    apply (mem_killSubgroup_iff I (kPointsPullHom f (cocharEval a s))).mpr
    rw [kPointsPullHom_cocharEval]
    exact ha s
  obtain ⟨x, hx, he⟩ := (h hc).identityComponent.exists_conj_commuting (h hd).identityComponent
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  have hg := (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J g).mp
    (ClosedSubgroupScheme.pointsSubgroup_mono (D.identityComponent_le k A) _ hx)
  refine ⟨g, fun a ha => hg (f a) ?_, he⟩
  exact (mem_vanishingIdeal_iff k A Γ _).mpr fun y hy =>
    (mem_killSubgroup_iff I (π y)).mp hy a ha

/-- It is enough that the image of d lies in the opposite parabolic
of the image of c. Then moving c by U(c) P(−c) suffices. -/
theorem exists_commute_of_push_mem_opposite [IsDomain A]
    (f : B →ₐc[k] A) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ J)))
    (hker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) f g = 1 ↔ KillsIdeal k A J g)
    (c d : Cocharacter k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicParabolicIdeal k B (cocharPush f c.neg)) (cocharPush f d)) :
    ∃ u ∈ uniSubgroup k k c, ∃ r ∈ parSubgroup k k c.neg,
      CocharFactorsThrough (dynamicLeviIdeal k A d) (cocharConj (u * r) c) := by
  have hc : CocharFactorsThrough (dynamicParabolicIdeal k B (cocharPush f c.neg))
      (cocharPush f c) := by
    rw [cocharPush_neg, cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    apply (killsIdeal_parabolic_iff k _).mpr
    apply leviSubgroup_le_parSubgroup _ _
    rw [leviSubgroup_neg]
    exact mem_leviSubgroup_cocharEval _ t
  obtain ⟨g, hg, he⟩ := exists_cocharConj_commuting_in_preimage f _ hc hd
  obtain ⟨u, hu, r, hr, rfl⟩ := exists_cell_factors_of_mem_parabolic f J hU hker c.neg
    ((killsIdeal_parabolic_iff k (kPointsPullHom f g)).mp hg)
  rw [Cocharacter.neg_neg_eq] at hu
  exact ⟨u, hu, r, hr, he⟩

omit [IsAlgClosed k] [Algebra.FiniteType k A] in
/-- Conjugating a cocharacter preserves the parabolic membership
test after conjugating the point back. -/
theorem mem_parSubgroup_cocharConj_iff (g : WithConv (A →ₐ[k] k))
    (c : Cocharacter k (Spec[k] A)) (x : WithConv (A →ₐ[k] k)) :
    x ∈ parSubgroup k k (cocharConj g c) ↔ g⁻¹ * x * g ∈ parSubgroup k k c := by
  rw [← mem_dynamicParabolic_mapMulEquiv_iff, ← mem_dynamicParabolic_mapMulEquiv_iff,
    map_mul, map_mul, map_inv]
  exact mem_dynamicParabolic_conj_iff _ _ _ _ _

/-- Lift commuting representatives from a reductive quotient.
The first of the two conjugators may need an opposite factor. -/
theorem exists_commute_via_opposite_of_quotient [IsDomain A]
    (f : B →ₐc[k] A) (hf : Function.Surjective (kPointsPullHom (k := k) f))
    (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hU : IsUnipotent k (Spec[k] (A ⧸ J)))
    (hker : ∀ g : WithConv (A →ₐ[k] k), kPointsPullHom (k := k) f g = 1 ↔ KillsIdeal k A J g)
    (hred : IsReductive k (Spec[k] B)) (c d : Cocharacter k (Spec[k] A)) :
    ∃ p ∈ parSubgroup k k c, ∃ r ∈ parSubgroup k k c.neg, ∃ q ∈ parSubgroup k k d,
      CocharFactorsThrough (dynamicLeviIdeal k A (cocharConj q d)) (cocharConj (p * r) c) := by
  have := finiteType_of_isReductive hred
  obtain ⟨x, hx, y, hy, he⟩ := exists_commute_cocharConj hred (cocharPush f c) (cocharPush f d)
  obtain ⟨p, hp, rfl⟩ := (map_parSubgroup_cocharPush f c).ge ⟨hx, hf x⟩
  obtain ⟨q, hq, rfl⟩ := (map_parSubgroup_cocharPush f d).ge ⟨hy, hf y⟩
  have h : CocharFactorsThrough (dynamicParabolicIdeal k B (cocharPush f (cocharConj p c).neg))
      (cocharPush f (cocharConj q d)) := by
    rw [cocharPush_neg, cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    apply (killsIdeal_parabolic_iff k _).mpr
    apply leviSubgroup_le_parSubgroup _ _
    rw [leviSubgroup_neg, mem_leviSubgroup_iff_commute]
    intro s
    rw [← kPointsPullHom_cocharEval, ← kPointsPullHom_cocharEval]
    simp only [cocharEval_cocharConj, map_mul, map_inv, kPointsPullHom_cocharEval] at he ⊢
    exact he s t
  obtain ⟨u, hu, r, hr, hh⟩ := exists_commute_of_push_mem_opposite f J hU hker _ _ h
  have hu' := uniSubgroup_le_parSubgroup _ _ hu
  rw [WeightFiltration.parSubgroup_cocharConj_of_mem hp] at hu'
  rw [cocharConj_neg, mem_parSubgroup_cocharConj_iff] at hr
  refine ⟨u * p, mul_mem hu' hp, _, hr, q, hq, ?_⟩
  rw [show u * p * (p⁻¹ * r * p) = u * r * p by group, ← cocharConj_cocharConj]
  exact hh

/-- Any two cocharacters can be made to commute using P(c) P(−c)
on the first and P(d) on the second. No reductivity assumption. -/
theorem exists_commute_via_opposite [IsDomain A] (c d : Cocharacter k (Spec[k] A)) :
    ∃ p ∈ parSubgroup k k c, ∃ r ∈ parSubgroup k k c.neg, ∃ q ∈ parSubgroup k k d,
      CocharFactorsThrough (dynamicLeviIdeal k A (cocharConj q d)) (cocharConj (p * r) c) := by
  obtain ⟨B, _, _, _, _, f, -, hf, hker, -, hred⟩ :=
    isReductive_quotient_unipotentRadical (k := k) (A := A)
  have hu := unipotentRadical_spec (k := k) (A := A)
  have := hu.1
  exact exists_commute_via_opposite_of_quotient f hf (unipotentRadicalIdeal k A) hu.2.2.1
    hker hred c d

end AlgebraicGeometry.GroupScheme
