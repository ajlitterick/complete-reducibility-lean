import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviReduction

/-!
# Relative parabolics below P(c)

For fixed c, the allowed subgroups in L(c) come from intersections
with ambient parabolics defined by commuting cocharacters. Adjoining
U(c) identifies these with the allowed parabolics below P(c).
The same comparison transports Levi witnesses for H ≤ L(c).
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The public definition of relative complete reducibility in L(c),
using the inverse image of the acting subgroup K. -/
def IsRelativelyCompletelyReducibleInLevi (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (c : Cocharacter k (Spec[k] A)) : Prop :=
  let J := dynamicLeviIdeal k A c
  IsRelativelyGCompletelyReducible k (A ⧸ J) (K.restrictToHopfIdeal J)
    (H.comap (hopfQuotientPoints (k := k) J))

/-- In the ambient coordinates, equality of the two parabolics is
required only on the given Levi. -/
theorem isRelativelyCompletelyReducibleInLevi_iff (c : Cocharacter k (Spec[k] A))
    (h : H ≤ dynamicLevi k A c) :
    IsRelativelyCompletelyReducibleInLevi k A K H c ↔
      ∀ d : Cocharacter k K.carrier,
        CocharFactorsThrough (dynamicLeviIdeal k A c) (K.cocharacter k d) →
        H ≤ dynamicParabolic k A (K.cocharacter k d) →
        ∃ e : Cocharacter k K.carrier,
          CocharFactorsThrough (dynamicLeviIdeal k A c) (K.cocharacter k e) ∧
          dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A c =
            dynamicParabolic k A (K.cocharacter k e) ⊓ dynamicLevi k A c ∧
          H ≤ dynamicLevi k A (K.cocharacter k e) := by
  rw [← dynamicLeviScheme_pointsSubgroup k A c] at h ⊢
  exact isRelativelyGCompletelyReducible_restrictToHopfIdeal_iff K (dynamicLeviIdeal k A c) h

variable [IsAlgClosed k]

/-- A representative of any allowed subgroup of P(c) can be chosen
commuting with c. Its unipotent and Levi factors here refer to the
*larger* parabolic P(c). -/
theorem IsRelativeRParabolic.exists_commuting_of_le (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k K.carrier) (hq : IsRelativeRParabolic k A K Q)
    (h : Q ≤ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ d : Cocharacter k K.carrier, Q = dynamicParabolic k A (K.cocharacter k d) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) ∧
      Q = (Q ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔ dynamicUnipotent k A (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  have hu : dynamicUnipotent k A (K.cocharacter k c) ≤ Q := by
    obtain ⟨d, rfl⟩ := hq
    exact BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ h
  obtain ⟨d, he, hd⟩ := hq.exists_cocharacter_in_levi_of_mem
    (hq.isRParabolic.cocharEval_mem_of_unipotent_le hG _ hu)
  exact ⟨d, he, hd, (inf_eq_right.mpr h).symm.trans (dynamicParabolic_inf_of_unipotent_le _ hu)⟩

/-- Bate–Martin–Röhrle–Tange Lemma 3.18, with arbitrary closed K.
All products are recorded as subgroup joins. -/
theorem isRelativeRParabolic_le_iff (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k K.carrier) :
    IsRelativeRParabolic k A K Q ∧ Q ≤ dynamicParabolic k A (K.cocharacter k c) ↔
      ∃ d : Cocharacter k K.carrier,
        CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) ∧
        Q = (dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
          dynamicUnipotent k A (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  constructor
  · rintro ⟨hq, h⟩
    obtain ⟨d, rfl, hd, he⟩ := hq.exists_commuting_of_le hG c h
    exact ⟨d, hd, he⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨isRelativeRParabolic_inf_sup_unipotent c d hd,
      sup_le (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _))
        (dynamicUnipotent_le_dynamicParabolic _ _ _)⟩

/-- Project a conjugator for the smaller parabolic to L(c). The result
centralises c and preserves the entire ambient parabolic P(d). -/
theorem HasRelativeLeviContaining.project_to_levi
    (hG : IsReductive k (Spec[k] A)) (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c))
    (hl : HasRelativeLeviContaining k A K
      ((dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
        dynamicUnipotent k A (K.cocharacter k c)) H) :
    ∃ e : Cocharacter k K.carrier,
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k e) ∧
      dynamicParabolic k A (K.cocharacter k d) = dynamicParabolic k A (K.cocharacter k e) ∧
      H ≤ dynamicLevi k A (K.cocharacter k e) := by
  have := finiteType_of_isReductive hG
  let a := K.cocharacter k c
  let b := K.cocharacter k d
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hd
  obtain ⟨f, -, hp, hL⟩ := hm m le_rfl
  rw [← hp] at hl
  obtain ⟨v, hvK, hv, hvL⟩ := hl.exists_conjugator hG
  let Q := (dynamicParabolic k A b ⊓ dynamicLevi k A a) ⊔ dynamicUnipotent k A a
  have hvQ : v ∈ Q := hp.le (dynamicUnipotent_le_dynamicParabolic _ _ _ hv)
  have hle : Q ≤ dynamicParabolic k A a := sup_le
    (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _))
    (dynamicUnipotent_le_dynamicParabolic _ _ _)
  let V : dynamicParabolic k A a := ⟨v, hle hvQ⟩
  let g := limitMap k A a V
  have hgL : g ∈ dynamicLevi k A a := limitMap_mem_dynamicLevi k A a V
  have hgQ : g ∈ Q := limitMap_mem_of_unipotent_le a V le_sup_right hvQ
  have hg : g ∈ dynamicParabolic k A b :=
    ((sup_dynamicUnipotent_inf_dynamicLevi a
      (show dynamicParabolic k A b ⊓ dynamicLevi k A a ≤ _ from inf_le_right)).le.trans
        inf_le_left) ⟨hgQ, hgL⟩
  have hgK : g ∈ K.pointsSubgroup (baseSpec k) :=
    limitMap_mem_pointsSubgroup_of_mem _ V (mapMulEquiv_cocharEval_mem K c) hvK
  obtain ⟨y, hy⟩ := hgK
  have he : y ≫ K.incl = g := hy
  refine ⟨Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ y) d, ?_, ?_, ?_⟩
  · rw [cocharacter_conj_point, he]
    exact hd.conj_in_levi hgL
  · rw [cocharacter_conj_point, he]
    exact (dynamicParabolic_conj_of_mem _ _ _ hg).symm
  · rw [cocharacter_conj_point, he]
    intro x hx
    apply (mem_dynamicLevi_conj_iff _ _ _ _ _).mpr
    let X : dynamicParabolic k A a := ⟨x, dynamicLevi_le_dynamicParabolic _ _ _ (hc hx)⟩
    have hz := hL.le (hvL x hx)
    have hret := limitMap_eq_self_of_mem_dynamicLevi a (V⁻¹ * X * V) hz.1
    rw [map_mul, map_mul, map_inv, limitMap_eq_self_of_mem_dynamicLevi a X (hc hx)] at hret
    exact (show g⁻¹ * x * g = v⁻¹ * x * v from hret).symm ▸ hz.2

/-- Relative complete reducibility in L(c) is equivalent to testing
the ambient Levi condition just below P(c). K is arbitrary. -/
theorem isRelativelyCompletelyReducibleInLevi_iff_forall_le
    (hG : IsReductive k (Spec[k] A)) (c : Cocharacter k K.carrier)
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsRelativelyCompletelyReducibleInLevi k A K H (K.cocharacter k c) ↔
      ∀ Q, IsRelativeRParabolic k A K Q → H ≤ Q → Q ≤ dynamicParabolic k A (K.cocharacter k c) →
        HasRelativeLeviContaining k A K Q H := by
  have := finiteType_of_isReductive hG
  rw [isRelativelyCompletelyReducibleInLevi_iff _ hc]
  constructor
  · intro h Q hq hh hle
    obtain ⟨d, rfl, hd, he⟩ := hq.exists_commuting_of_le hG c hle
    obtain ⟨e, hce, hi, heH⟩ := h d hd hh
    obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c e hce
    obtain ⟨f, -, hp, hl⟩ := hm m le_rfl
    refine ⟨f, ?_, ?_⟩
    · rwa [hp, ← hi]
    · rw [hl]
      exact le_inf hc heH
  · intro h d hd hh
    have hsub := isRelativeRParabolic_inf_sup_unipotent c d hd
    have htest := h _ hsub ((le_inf hh hc).trans le_sup_left)
      (sup_le (inf_le_right.trans (dynamicLevi_le_dynamicParabolic _ _ _))
        (dynamicUnipotent_le_dynamicParabolic _ _ _))
    obtain ⟨e, he, hp, hl⟩ := htest.project_to_levi hG c d hd hc
    exact ⟨e, he, congrArg (· ⊓ _) hp, hl⟩

/-- Descent to an allowed Levi does not require reductivity of K. -/
theorem IsRelativelyGCompletelyReducible.inLevi (hG : IsReductive k (Spec[k] A))
    (h : IsRelativelyGCompletelyReducible k A K H) (c : Cocharacter k K.carrier)
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsRelativelyCompletelyReducibleInLevi k A K H (K.cocharacter k c) := by
  apply (isRelativelyCompletelyReducibleInLevi_iff_forall_le hG c hc).mpr
  intro Q hq hh _
  exact (hasRelativeLeviContaining_iff_exists_partner hh).mpr
    (isRelativelyGCompletelyReducible_iff_exists_partner.mp h _ hq hh)

/-- Relative CR can be checked in any allowed Levi containing H.
This is the cocharacter case of Bate–Martin–Röhrle–Tange 3.17(i). -/
theorem isRelativelyGCompletelyReducible_iff_inLevi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) (c : Cocharacter k K.carrier)
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      IsRelativelyCompletelyReducibleInLevi k A K H (K.cocharacter k c) := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  refine ⟨fun h => h.inLevi hG c hc, ?_⟩
  intro h
  have hp : IsRelativeRParabolic k A K (dynamicParabolic k A (K.cocharacter k c)) := ⟨c, rfl⟩
  obtain ⟨Q, hq, hle⟩ := hp.exists_minimal_overgroup
    (hc.trans (dynamicLevi_le_dynamicParabolic _ _ _))
  have hl := (isRelativelyCompletelyReducibleInLevi_iff_forall_le hG c hc).mp h Q hq.1.1 hq.1.2 hle
  exact (isRelativelyGCompletelyReducible_iff_exists_minimal_partner hG hK).mpr
    ⟨Q, hq, (hasRelativeLeviContaining_iff_exists_partner hq.1.2).mp hl⟩

end AlgebraicGeometry.GroupScheme
