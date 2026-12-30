import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting
import AlgGroups.Structure.Levi.LeviConjugacy
import AlgGroups.Structure.Levi.LeviTorus

/-!
# Relative irreducibility and centralizers

Separate the relative complete reducibility condition from the obstruction
coming from proper ambient Levis defined by cocharacters in K.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- No proper allowed Levi contains H precisely when the second condition
on the right holds. Both signs are needed to deduce it from irreducibility
over an arbitrary ring. -/
theorem isRelativelyGIrreducible_iff_relativeCR_and_levi
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
    {K : ClosedSubgroupScheme (Spec[R] A)}
    {H : Subgroup (Points (Spec[R] A) (baseSpec R))} :
    IsRelativelyGIrreducible R A K H ↔
      IsRelativelyGCompletelyReducible R A K H ∧
      ∀ c : Cocharacter R K.carrier, H ≤ dynamicLevi R A (K.cocharacter R c) →
        dynamicLevi R A (K.cocharacter R c) = ⊤ := by
  constructor
  · intro h
    refine ⟨h.isRelativelyGCompletelyReducible, fun c hc => ?_⟩
    obtain ⟨hp, hn⟩ := (le_dynamicLevi_iff _).mp hc
    rw [← dynamicParabolic_inter_neg, h c hp, ← K.cocharacter_neg, h c.neg hn, inf_top_eq]
  · rintro ⟨h, hl⟩ c hc
    obtain ⟨d, he, hd⟩ := h c hc
    exact he.trans (top_unique ((hl d hd).ge.trans (dynamicLevi_le_dynamicParabolic R A _)))

variable {k : Type u} [Field k] [Infinite k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

omit [Infinite k] in
theorem evalUnitAlgHom_eq_laurentEvalT (t : kˣ) :
    evalUnitAlgHom t = laurentEvalT (k := k) k t := by
  apply AlgHom.ext
  intro f
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | single n r =>
    rw [laurentEvalT_single, smul_eq_mul, LaurentPolynomial.single_eq_C_mul_T]
    change LaurentPolynomial.eval₂ (RingHom.id k) t _ = _
    rw [LaurentPolynomial.eval₂_C_mul_T, Units.val_zpow_eq_zpow_val, RingHom.id_apply, mul_comm]

omit [Infinite k] in
theorem mapPoints_unitSection_cocharacter (t : kˣ) (c : Cocharacter k (Spec[k] A)) :
    mapPoints (Spec[k] A) (unitSection t) c.hom = Spec.mapMulEquiv (cocharEval (k := k) c t) := by
  rw [← mapMulEquiv_cocharAlg, mapPoints_unitSection_specMap, evalUnitAlgHom_eq_laurentEvalT]
  rfl

/-- Checking the image of a cocharacter on field-valued points only
requires an infinite ground field. -/
theorem cocharFactorsThrough_iff_eval_of_infinite (I : Ideal A)
    (c : Cocharacter k (Spec[k] A)) :
    CocharFactorsThrough I c ↔ ∀ t : kˣ, KillsIdeal k A I (cocharEval (k := k) c t) := by
  have := infinite_units_of_infinite_field (k := k)
  constructor
  · intro h t a ha
    rw [cocharEval_apply, h a ha, map_zero]
  · intro h a ha
    apply laurent_ext_of_units
    intro t
    rw [map_zero, evalUnitAlgHom_eq_laurentEvalT]
    exact h t a ha

/-- Over any infinite field, a cocharacter landing in K on k-points lifts to K. -/
theorem ClosedSubgroupScheme.exists_cocharacter_of_eval_mem
    (K : ClosedSubgroupScheme (Spec[k] A)) (c : Cocharacter k (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ K.pointsSubgroup (baseSpec k)) :
    ∃ d : Cocharacter k K.carrier, K.cocharacter k d = c := by
  have := infinite_units_of_infinite_field (k := k)
  apply (K.exists_cocharacter_iff_unitSections c).mpr
  simpa only [mapPoints_unitSection_cocharacter] using hc

/-- The dynamic Levi on k-points is the ordinary centralizer of the
image of the cocharacter on units. -/
theorem dynamicLevi_eq_centralizer (c : Cocharacter k (Spec[k] A)) :
    dynamicLevi k A c = Subgroup.centralizer (Set.range fun t : kˣ =>
      Spec.mapMulEquiv (cocharEval (k := k) c t)) := by
  have := infinite_units_of_infinite_field (k := k)
  simp only [dynamicLevi_eq_centralizer_units, mapPoints_unitSection_cocharacter]

/-- Each point centralizing L(c) centralizes the image of c. -/
theorem centralizer_dynamicLevi_le (c : Cocharacter k (Spec[k] A)) :
    Subgroup.centralizer (dynamicLevi k A c : Set _) ≤ dynamicLevi k A c := by
  intro x hx
  rw [dynamicLevi_eq_centralizer]
  exact Subgroup.mem_centralizer_iff.mpr (Set.forall_mem_range.mpr fun t =>
    Subgroup.mem_centralizer_iff.mp hx _ ((killsIdeal_levi_iff_mem c _).mp
      ((killsIdeal_levi_iff k _).mpr (mem_leviSubgroup_cocharEval c t))))

theorem le_dynamicLevi_iff_cocharEval_mem_centralizer (c : Cocharacter k (Spec[k] A)) :
    H ≤ dynamicLevi k A c ↔ ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈
      Subgroup.centralizer (H : Set _) := by
  rw [dynamicLevi_eq_centralizer]
  constructor
  · intro h t
    exact Subgroup.mem_centralizer_iff.mpr fun x hx =>
      (Subgroup.mem_centralizer_iff.mp (h hx) _ ⟨t, rfl⟩).symm
  · intro h x hx
    exact Subgroup.mem_centralizer_iff.mpr (Set.forall_mem_range.mpr fun t =>
      (Subgroup.mem_centralizer_iff.mp (h t) x hx).symm)

/-- A useful sufficient condition for relative CR to be equivalent to
relative irreducibility. Only the centralizer inside K matters. -/
theorem isRelativelyGIrreducible_iff_relativeCR_of_centralizer_le_center
    (hz : K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (H : Set _) ≤ Subgroup.center _) :
    IsRelativelyGIrreducible k A K H ↔ IsRelativelyGCompletelyReducible k A K H := by
  have := infinite_units_of_infinite_field (k := k)
  exact isRelativelyGIrreducible_iff_relativeCR_of_centralizer_units hz

end AlgebraicGeometry.GroupScheme
