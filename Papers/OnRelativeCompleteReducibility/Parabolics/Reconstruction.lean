import Papers.OnRelativeCompleteReducibility.Parabolics.Chains
import Papers.OnRelativeCompleteReducibility.Parabolics.Splitting
import Papers.OnRelativeCompleteReducibility.Opposition.LeastOpposite

/-!
# Reconstruction in connected and disconnected reductive groups

Take maximal members among allowed parabolics that are not themselves
R-Levi subgroups. Together with allowed parabolics that are R-Levis,
they reconstruct every member by intersection. In the connected case
this is precisely the maximal proper family in Lemma 2.2.

The signed relative CR test needs only the first family. In particular
it works for arbitrary closed K and possibly disconnected reductive G.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- Maximality is taken after excluding every ambient R-Levi.
For reductive G this excludes exactly the parabolics containing G°. -/
def IsMaximalRelativeNonLevi (R : Type u) [CommRing R] (A : Type u) [CommRing A]
    [HopfAlgebra R A] (K : ClosedSubgroupScheme (Spec[R] A))
    (P : Subgroup (Points (Spec[R] A) (baseSpec R))) : Prop :=
  Maximal (fun Q => IsRelativeRParabolic R A K Q ∧ ¬ IsRLevi R A Q) P

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k (Spec[k] A)}

/-- If the first member of a signed pair is an R-Levi, it must be
the entire intersection. Reductivity then gives equality on both sides. -/
theorem IsRelativeParabolicPartner.eq_of_isRLevi (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) (hl : IsRLevi k A P) : P = Q := by
  obtain ⟨b, rfl, rfl⟩ := h
  let d := K.cocharacter k b
  have hle : dynamicParabolic k A d ≤ dynamicLevi k A d := by
    simpa only [inf_top_eq] using dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG d
      (Q := ⊤) (fun _ => Subgroup.mem_top _) (by rw [inf_top_eq]; exact hl)
  exact dynamicParabolic_eq_neg_of_le_levi hG hle

theorem IsRelativeParabolicPartner.isRLevi_iff (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) : IsRLevi k A P ↔ IsRLevi k A Q :=
  ⟨fun hp => h.eq_of_isRLevi hG hp ▸ hp, fun hq => h.symm.eq_of_isRLevi hG hq ▸ hq⟩

theorem IsRelativeRParabolic.self_partner_iff_isRLevi (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) :
    IsRelativeParabolicPartner k A K P P ↔ IsRLevi k A P := by
  refine ⟨fun h => by simpa only [inf_idem] using h.isRLevi, ?_⟩
  obtain ⟨b, rfl⟩ := hP
  intro hl
  have h : IsRelativeParabolicPartner k A K (dynamicParabolic k A (K.cocharacter k b))
      (dynamicParabolic k A (K.cocharacter k b).neg) := ⟨b, rfl, rfl⟩
  exact ⟨b, rfl, h.eq_of_isRLevi hG hl⟩

/-- Signed opposition preserves maximality among allowed parabolics
that are not R-Levis. -/
theorem IsRelativeParabolicPartner.isMaximalNonLevi (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) (hp : IsMaximalRelativeNonLevi k A K P) :
    IsMaximalRelativeNonLevi k A K Q := by
  refine ⟨⟨h.right, mt (h.isRLevi_iff hG).mpr hp.prop.2⟩, ?_⟩
  rintro S ⟨hS, hnl⟩ hQS
  obtain ⟨T, hST, hPT, hle, -⟩ := h.exists_overgroup hG hS hQS
  exact hle.mp (hp.2 ⟨hST.right, mt (hST.isRLevi_iff hG).mpr hnl⟩ hPT)

section Components

variable [Algebra.FiniteType k A]

/-- In a reduced affine algebraic group, containing the negative
parabolic is equivalent to containing the identity component. -/
theorem dynamicParabolic_neg_le_iff_identityComponent_le [_root_.IsReduced A]
    (c : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c.neg ≤ dynamicParabolic k A c ↔
    (identityComponent k A).pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c := by
  constructor
  · intro h
    have hu := (dynamicUnipotent_le_dynamicParabolic k A c.neg).trans h
    have hd : dynamicUnipotent k A c.neg = ⊥ :=
      (disjoint_dynamicParabolic_dynamicUnipotent_neg c).eq_bot_of_ge hu
    have hs := dynamicParabolicIdeal_le_of_disjoint (identityComponentIdeal k A) c
      (cocharFactorsThrough_identityComponentIdeal' c) (by rw [hd]; exact disjoint_bot_right)
    rw [← dynamicParabolicScheme_pointsSubgroup]
    exact ClosedSubgroupScheme.pointsSubgroup_mono
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr hs) _
  · intro h
    rw [dynamicParabolic_le_iff, dynamicLevi_neg]
    exact ⟨dynamicLevi_le_dynamicParabolic k A c, (dynamicUnipotent_le_identityComponent _).trans h⟩

theorem IsRelativeRParabolic.isRLevi_iff_identityComponent_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) :
    IsRLevi k A P ↔ (identityComponent k A).pointsSubgroup (baseSpec k) ≤ P := by
  have := isReduced_of_isReductive hG
  rw [← hP.self_partner_iff_isRLevi hG]
  constructor
  · rintro ⟨b, rfl, he⟩
    exact (dynamicParabolic_neg_le_iff_identityComponent_le _).mp he.ge
  · obtain ⟨b, rfl⟩ := hP
    intro h
    have hn := (dynamicParabolic_neg_le_iff_identityComponent_le _).mpr h
    let d := K.cocharacter k b
    have hc : CocharFactorsThrough (dynamicLeviIdeal k A d.neg) d := by
      rw [dynamicLeviIdeal_neg]
      exact cocharFactorsThrough_dynamicLeviIdeal _
    have hr := dynamicParabolic_neg_le hG hc hn
    rw [Cocharacter.neg_involutive] at hr
    exact ⟨b, rfl, le_antisymm hr hn⟩

/-- In any affine algebraic group, choose an allowed parabolic maximal
among those containing P and missing x. -/
theorem IsRelativeRParabolic.exists_maximal_excluding
    (hP : IsRelativeRParabolic k A K P) {x : Points (Spec[k] A) (baseSpec k)} (hx : x ∉ P) :
    ∃ Q, IsRelativeRParabolic k A K Q ∧ P ≤ Q ∧ x ∉ Q ∧
      ∀ S, IsRelativeRParabolic k A K S → Q < S → x ∈ S := by
  have := wellFoundedGT_rParabolic k A
  let D : Set {Q // IsRParabolic k A Q} :=
    {Q | IsRelativeRParabolic k A K Q.val ∧ P ≤ Q.val ∧ x ∉ Q.val}
  obtain ⟨Q, ⟨hQ, hPQ, hq⟩, hm⟩ := wellFounded_gt.has_min D
    ⟨⟨P, hP.isRParabolic⟩, hP, le_rfl, hx⟩
  refine ⟨Q.val, hQ, hPQ, hq, fun S hS hlt => ?_⟩
  by_contra hn
  exact hm ⟨S, hS.isRParabolic⟩ ⟨hS, hPQ.trans hlt.le, hn⟩ hlt

end Components

/-- Each point outside P can be excluded by an allowed R-Levi or by
a maximal member of the remaining family. The former is impossible
for a point of G°. -/
theorem IsRelativeRParabolic.exists_separating_overgroup (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) {x : Points (Spec[k] A) (baseSpec k)} (hx : x ∉ P) :
    ∃ Q, IsRelativeRParabolic k A K Q ∧ P ≤ Q ∧ x ∉ Q ∧
      (IsRLevi k A Q ∨ IsMaximalRelativeNonLevi k A K Q) := by
  have := finiteType_of_isReductive hG
  obtain ⟨Q, hQ, hp, hq, hm⟩ := hP.exists_maximal_excluding hx
  refine ⟨Q, hQ, hp, hq, or_iff_not_imp_left.mpr fun hn => ⟨⟨hQ, hn⟩, ?_⟩⟩
  rintro S ⟨hS, hs⟩ hle
  by_contra hrev
  obtain ⟨T, hT, hlt, he⟩ := hQ.exists_strict_inf_of_not_self_partner hG hS hle
    (mt (hS.self_partner_iff_isRLevi hG).mp hs)
  exact hq (he.ge (show x ∈ S ⊓ T from
    ⟨hm S hS (lt_of_le_not_ge hle hrev), hm T hT hlt⟩))

/-- All allowed parabolics, including those in disconnected groups, are
intersections of allowed R-Levis and maximal members among the others. -/
theorem IsRelativeRParabolic.eq_sInf_levi_or_maximalNonLevi (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) :
    P = sInf {Q | IsRelativeRParabolic k A K Q ∧ P ≤ Q ∧
      (IsRLevi k A Q ∨ IsMaximalRelativeNonLevi k A K Q)} := by
  refine le_antisymm (le_sInf fun _ h => h.2.1) ?_
  intro x hx
  by_contra hn
  obtain ⟨Q, hQ, hp, hq, hc⟩ := hP.exists_separating_overgroup hG hn
  exact hq (Subgroup.mem_sInf.mp hx Q ⟨hQ, hp, hc⟩)

/-- A form of reconstruction keeping exactly the components met by P.
Intersecting with P G° restores the component information. -/
theorem IsRelativeRParabolic.eq_inf_sInf_maximalNonLevi [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A)) (hP : IsRelativeRParabolic k A K P) :
    P = (P ⊔ (identityComponent k A).pointsSubgroup (baseSpec k)) ⊓
      sInf {Q | IsMaximalRelativeNonLevi k A K Q ∧ P ≤ Q} := by
  refine le_antisymm (le_inf le_sup_left (le_sInf fun _ h => h.2)) ?_
  rintro x ⟨hx, hx'⟩
  by_contra hn
  obtain ⟨Q, hQ, hp, hq, hc⟩ := hP.exists_separating_overgroup hG hn
  rcases hc with hl | hm
  · exact hq (sup_le hp ((hQ.isRLevi_iff_identityComponent_le hG).mp hl) hx)
  · exact hq (Subgroup.mem_sInf.mp hx' Q ⟨hm, hp⟩)

/-- The signed maximal test for reductive G, possibly disconnected.
K is any closed subgroup scheme. -/
theorem isRelativelyGCompletelyReducible_iff_maximalNonLevi_partner
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeNonLevi k A K P → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q := by
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  refine ⟨fun h P hP => h P hP.prop.1, ?_⟩
  intro h P hP hp
  apply (hasRelativeLeviContaining_iff_exists_partner hp).mp
  rw [hP.eq_sInf_levi_or_maximalNonLevi hG]
  apply HasRelativeLeviContaining.sInf_of_le hG hP
  rintro Q ⟨hQ, hle, hcase⟩
  refine ⟨(hasRelativeLeviContaining_iff_exists_partner (hp.trans hle)).mpr ?_, hle⟩
  rcases hcase with hl | hm
  · exact ⟨Q, (hQ.self_partner_iff_isRLevi hG).mpr hl, hp.trans hle⟩
  · exact h Q hm (hp.trans hle)

/-- The ambient R-Levi intersection formulation. Both parabolics
belong to the same modified maximal family. -/
theorem isRelativelyGCompletelyReducible_iff_maximalNonLevi_test
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeNonLevi k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeNonLevi k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  rw [isRelativelyGCompletelyReducible_iff_maximalNonLevi_partner hG]
  exact forall_congr' fun _ => forall_congr' fun hP => forall_congr' fun hp =>
    hP.prop.1.exists_partner_iff_exists_in_family hG hK hp
      (fun _ h => h.prop.1) (fun _ h => h.isMaximalNonLevi hG hP)

section Connected

variable [ConnectedSpace (Spec ↧A)]

/-- For connected reductive G, G is the only parabolic which is an R-Levi. -/
theorem IsRelativeRParabolic.isRLevi_iff_eq_top (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) : IsRLevi k A P ↔ P = ⊤ := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  rw [hP.isRLevi_iff_identityComponent_le hG, identityComponent_pointsSubgroup_eq_top,
    top_le_iff]

theorem isMaximalRelativeNonLevi_iff_isMaximalRelativeRParabolic
    (hG : IsReductive k (Spec[k] A)) :
    IsMaximalRelativeNonLevi k A K P ↔ IsMaximalRelativeRParabolic k A K P := by
  have he : (fun Q => IsRelativeRParabolic k A K Q ∧ ¬ IsRLevi k A Q) =
      (fun Q => IsRelativeRParabolic k A K Q ∧ Q ≠ ⊤) := by
    funext Q
    exact propext (and_congr_right fun hQ => not_congr (hQ.isRLevi_iff_eq_top hG))
  rw [IsMaximalRelativeNonLevi, IsMaximalRelativeRParabolic, he]

/-- Lemma 2.2. No reductivity of the acting subgroup K is required. -/
theorem IsRelativeRParabolic.isRelativeRParabolic'_of_connected
    (hG : IsReductive k (Spec[k] A)) (hP : IsRelativeRParabolic k A K P) :
    IsRelativeRParabolic' k A K P := by
  apply hP.isRelativeRParabolic'_iff_separates.mpr
  intro x hx
  obtain ⟨Q, hQ, hp, hq, hc⟩ := hP.exists_separating_overgroup hG hx
  rcases hc with hl | hm
  · exact (hq (((hQ.isRLevi_iff_eq_top hG).mp hl).ge (Subgroup.mem_top _))).elim
  · exact ⟨Q, ⟨(isMaximalRelativeNonLevi_iff_isMaximalRelativeRParabolic hG).mp hm, hp⟩, hq⟩

/-- Connected signed maximal criterion for arbitrary closed K. -/
theorem isRelativelyGCompletelyReducible_iff_maximal_partner
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q :=
  isRelativelyGCompletelyReducible_iff_maximal_partner_of_reconstructed hG
    fun _ h _ => h.isRelativeRParabolic'_of_connected hG

/-- Theorem 1.2(i) ↔ (ii) with the ambient R-Levi reading of opposition. -/
theorem isRelativelyGCompletelyReducible_iff_maximal_test
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) :=
  isRelativelyGCompletelyReducible_iff_maximal_test_of_reconstructed hG hK
    fun _ h _ => h.isRelativeRParabolic'_of_connected hG

end Connected

end AlgebraicGeometry.GroupScheme
