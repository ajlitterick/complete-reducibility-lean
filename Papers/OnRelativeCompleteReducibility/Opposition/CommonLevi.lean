import Papers.OnRelativeCompleteReducibility.Opposition.Intersection
import AlgGroups.Structure.Borel.Regular
import AlgGroups.Structure.Dynamic.ParabolicsInParabolic

/-!
# Opposition with a prescribed common Levi

Work on points over an algebraically closed field. Given parabolics P and Q
from K, if their intersection is a Levi of *both*, a single cocharacter of K
gives P and Q with opposite signs. An ambient Levi alone does not suffice.
The proof passes to the identity component of Q only for the inclusion
of U(d) in P(−c), where Q = P(d). It permits disconnected groups.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]

section ConnectedSubgroups

variable [Algebra.FiniteType k A]

/-- A connected reduced subgroup containing c lies in P(c) if it intersects
U(−c) trivially on points. No reductivity of the ambient group is needed. -/
theorem dynamicParabolicIdeal_le_of_disjoint (J : Ideal A) [J.IsHopfIdeal k]
    [IsDomain (A ⧸ J)] (c : Cocharacter k (Spec[k] A)) (hc : CocharFactorsThrough J c)
    (hd : Disjoint ((ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k))
      (dynamicUnipotent k A c.neg)) :
    dynamicParabolicIdeal k A c ≤ J := by
  have : Algebra.FiniteType k (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k J) Ideal.Quotient.mk_surjective
  refine dynamicParabolicIdeal_le_of_dynamicUnipotent_neg_trivial J c hc fun a ha => ?_
  have := isReduced_dynamicUnipotent (k := k) (A := A ⧸ J)
    (cocharRestrict J c.neg (CocharFactorsThrough.neg J hc))
  apply mem_of_forall_killsIdeal (k := k) (A := A ⧸ J)
  intro g hg
  rw [← map_mk_dynamicUnipotentIdeal, killsIdeal_map_mk_iff] at hg
  let x := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom J) g
  have hx : Spec.mapMulEquiv x = 1 :=
    Subgroup.disjoint_def.mp hd
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal J x).mpr (killsIdeal_kPointsPullHom_mk J g))
      ((killsIdeal_unipotent_iff_mem c.neg x).mp hg)
  have he : x = 1 := Spec.mapMulEquiv.injective (hx.trans (map_one _).symm)
  change x.ofConv a = 0
  rw [he]
  exact ha

/-- Closed connected reduced subgroups of H lie in H°, in ideal form. -/
theorem ClosedSubgroupScheme.identityComponentIdeal_le_of_domain
    (H : ClosedSubgroupScheme (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
    [IsDomain (A ⧸ I)] (h : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ H) :
    H.identityComponentIdeal k A ≤ I := by
  have : IsReduced (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
    change IsReduced (Spec ↧(A ⧸ I))
    infer_instance
  have : ConnectedSpace (ClosedSubgroupScheme.ofHopfIdeal k A I).carrier.left := by
    change ConnectedSpace (Spec ↧(A ⧸ I))
    infer_instance
  exact (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I _).mp
    (ClosedSubgroupScheme.le_identityComponent_of_connected k A h)

/-- A cocharacter factoring through a closed subgroup already factors
through its reduced identity component. -/
theorem CocharFactorsThrough.identityComponent {J : Ideal A} [J.IsHopfIdeal k]
    {c : Cocharacter k (Spec[k] A)} (hc : CocharFactorsThrough J c) :
    CocharFactorsThrough
      ((ClosedSubgroupScheme.ofHopfIdeal k A J).identityComponentIdeal k A) c := by
  let I := RingHom.ker (cocharBialgHom c).toAlgHom.toRingHom
  have hp : I.IsPrime := RingHom.ker_isPrime _
  have : IsDomain (A ⧸ I) := (Ideal.Quotient.isDomain_iff_prime I).mpr hp
  have hle : J ≤ I := by
    intro a ha
    change (cocharBialgHom c).toAlgHom a = 0
    rw [cocharBialgHom_toAlgHom]
    exact hc a ha
  intro a ha
  have he : (cocharBialgHom c).toAlgHom a = 0 :=
    ClosedSubgroupScheme.identityComponentIdeal_le_of_domain _ I
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr hle) ha
  rwa [cocharBialgHom_toAlgHom] at he

/-- If P(d) contains c and misses U(−c), its unipotent radical lies in P(c).
We can apply the connected case to P(d)° because U(d) is connected. -/
theorem dynamicUnipotent_le_dynamicParabolic_of_disjoint [_root_.IsReduced A]
    (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicParabolicIdeal k A d) c)
    (hd : Disjoint (dynamicParabolic k A d) (dynamicUnipotent k A c.neg)) :
    dynamicUnipotent k A d ≤ dynamicParabolic k A c := by
  let Q := dynamicParabolicScheme k A d
  have h₀ : (Q.identityComponent k A).pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A d := by
    rw [← dynamicParabolicScheme_pointsSubgroup]
    exact ClosedSubgroupScheme.pointsSubgroup_mono (Q.identityComponent_le k A) _
  have hP : dynamicParabolicIdeal k A c ≤ Q.identityComponentIdeal k A :=
    dynamicParabolicIdeal_le_of_disjoint _ c hc.identityComponent (hd.mono_left h₀)
  have := isDomain_dynamicUnipotent (k := k) (A := A) d
  have hU : Q.identityComponentIdeal k A ≤ dynamicUnipotentIdeal k A d :=
    Q.identityComponentIdeal_le_of_domain _ ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff
      _ _).mpr (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A d))
  rw [← dynamicUnipotentScheme_pointsSubgroup, ← dynamicParabolicScheme_pointsSubgroup]
  exact ClosedSubgroupScheme.pointsSubgroup_mono
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr (hP.trans hU)) _

end ConnectedSubgroups

variable {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- A test for inclusion in P(c) when c factors through P(d). Only the
Levi of P(d) must be checked for containment, and P(d) must miss U(−c). -/
theorem dynamicParabolic_le_iff_of_cocharFactorsThrough [Algebra.FiniteType k A]
    [_root_.IsReduced A] (c d : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicParabolicIdeal k A d) c) :
    dynamicParabolic k A d ≤ dynamicParabolic k A c ↔
      dynamicLevi k A d ≤ dynamicParabolic k A c ∧
      Disjoint (dynamicParabolic k A d) (dynamicUnipotent k A c.neg) := by
  refine ⟨fun h => ⟨(dynamicLevi_le_dynamicParabolic k A d).trans h,
      (disjoint_dynamicParabolic_dynamicUnipotent_neg c).mono_left h⟩, ?_⟩
  exact fun h => (dynamicParabolic_le_iff d).mpr
    ⟨h.1, dynamicUnipotent_le_dynamicParabolic_of_disjoint c d hc h.2⟩

/-- If L(c) is a Levi of Q, then the intersection with P(c) determines
whether Q is the opposite P(−c). This needs no connectedness assumption. -/
theorem IsRLeviOf.eq_neg_of_inf_eq (hG : IsReductive k (Spec[k] A))
    {c : Cocharacter k (Spec[k] A)} (hQ : IsRLeviOf k A (dynamicLevi k A c) Q)
    (hi : dynamicParabolic k A c ⊓ Q = dynamicLevi k A c) :
    Q = dynamicParabolic k A c.neg := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  obtain ⟨d, rfl, hL⟩ := hQ
  have hc : CocharFactorsThrough (dynamicParabolicIdeal k A d) c := by
    refine (cocharFactorsThrough_iff_forall_cocharEval _ c).mpr fun t => ?_
    rw [killsIdeal_parabolic_iff_mem]
    apply (hi.ge.trans inf_le_right)
    exact (killsIdeal_levi_iff_mem c _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (cocharFactorsThrough_dynamicLeviIdeal c) t)
  have h : dynamicParabolic k A d ≤ dynamicParabolic k A c.neg := by
    apply (dynamicParabolic_le_iff_of_cocharFactorsThrough c.neg d
      (CocharFactorsThrough.neg _ hc)).mpr
    rw [← hL, Cocharacter.neg_involutive k _, disjoint_iff, inf_comm]
    exact ⟨((le_dynamicLevi_iff c).mp le_rfl).2,
      ((dynamicParabolic_inf_le_dynamicLevi_iff c).mp hi.le).1⟩
  refine le_antisymm h ((dynamicParabolic_le_iff _).mpr ⟨?_,
    BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ h⟩)
  rw [dynamicLevi_neg]
  exact hi.ge.trans inf_le_right

/-- A particular pair in the allowed family is represented by opposite
signs in K iff the intersection is a Levi of both members. -/
theorem isRelativeParabolicPartner_iff_common_levi
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativeParabolicPartner k A K P Q ↔
      IsRLeviOf k A (P ⊓ Q) P ∧ IsRLeviOf k A (P ⊓ Q) Q := by
  refine ⟨fun h => ⟨h.isRLeviOf_left, h.isRLeviOf_right⟩, ?_⟩
  rintro ⟨hl, hr⟩
  obtain ⟨c, rfl, hi⟩ := (hP.isRLeviOf_inf_iff hQ hG hK).mp hl
  rw [hi] at hr
  exact ⟨c, rfl, hr.eq_neg_of_inf_eq hG hi⟩

end AlgebraicGeometry.GroupScheme
