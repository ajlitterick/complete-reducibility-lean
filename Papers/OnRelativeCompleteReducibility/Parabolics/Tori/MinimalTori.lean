import Papers.OnRelativeCompleteReducibility.Parabolics.Tori.ConjugateLevi
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviReduction

/-!
# A single minimal opposition test for arbitrary acting groups

Join two minimal allowed parabolics over H when their intersection
contains a maximal torus of the reduced identity component of K.
The vertices admitting a signed partner over H, if any, form one
connected component. Any two such vertices are joined by at most
three steps. This gives an exact hypothesis for Levi ascent.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section Conjugation

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For g = p u q with p,q in P(c) and u in P(−c), the conjugate
of P(−c) by p is a signed partner of P(c) and also of g P(c) g⁻¹.
If p centralises H ≤ L(c), the common partner contains H. -/
theorem exists_common_partner_of_factorization (c : Cocharacter k K.carrier)
    (hc : H ≤ dynamicLevi k A (K.cocharacter k c))
    {p u q : Points (Spec[k] A) (baseSpec k)}
    (hp : p ∈ dynamicParabolic k A (K.cocharacter k c))
    (hpk : p ∈ K.pointsSubgroup (baseSpec k)) (hph : p ∈ Subgroup.centralizer (H : Set _))
    (hu : u ∈ dynamicParabolic k A (K.cocharacter k c).neg)
    (huk : u ∈ K.pointsSubgroup (baseSpec k))
    (hq : q ∈ dynamicParabolic k A (K.cocharacter k c)) :
    ∃ R, H ≤ R ∧ IsRelativeParabolicPartner k A K (dynamicParabolic k A (K.cocharacter k c)) R ∧
      IsRelativeParabolicPartner k A K R (dynamicParabolic k A
        (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ (p * u * q)) (K.cocharacter k c))) := by
  obtain ⟨e, he⟩ := K.exists_conjugate_cocharacter c hpk
  obtain ⟨f, hf⟩ := K.exists_conjugate_cocharacter c (mul_mem hpk huk)
  refine ⟨dynamicParabolic k A (K.cocharacter k e).neg, ?_, ⟨e, ?_, rfl⟩,
    IsRelativeParabolicPartner.symm ⟨f, ?_, ?_⟩⟩
  · intro x hx
    rw [he, Cocharacter.neg_conj, mem_dynamicParabolic_conj_iff, mul_assoc,
      Subgroup.mem_centralizer_iff.mp hph x hx, inv_mul_cancel_left]
    exact ((le_dynamicLevi_iff _).mp hc).2 hx
  · rw [he, dynamicParabolic_conj_of_mem _ _ _ hp]
  · rw [hf, dynamicParabolic_conj_mul_of_mem _ _ hq]
  · rw [he, hf, Cocharacter.neg_conj, Cocharacter.neg_conj,
      dynamicParabolic_conj_mul_of_mem _ _ hu]

end Conjugation

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H L M P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For two successful tests P and Q one can pass from P by two
signed partner steps over H to an S sharing a maximal torus of K° with Q.
Neither minimality nor reductivity is needed for this direction. -/
theorem HasRelativeLeviContaining.exists_partners_to_torus
    (hp : HasRelativeLeviContaining k A K P H) (hq : HasRelativeLeviContaining k A K Q H) :
    ∃ R S, H ≤ R ∧ H ≤ S ∧ IsRelativeParabolicPartner k A K P R ∧
      IsRelativeParabolicPartner k A K R S ∧ ContainsMaxTorusOf k A K (S ⊓ Q) := by
  obtain ⟨c, rfl, hc⟩ := hp
  obtain ⟨d, rfl, hd⟩ := hq
  obtain ⟨g, hg, hgd⟩ := exists_conj_commuting_in_centralizer c d hc hd
  let C := K.centralizerOfPoints H
  have hC : (C.identityComponent k A).pointsSubgroup (baseSpec k) ≤
      K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (H : Set _) :=
    (ClosedSubgroupScheme.pointsSubgroup_mono (C.identityComponent_le k A) _).trans
      (K.centralizerOfPoints_points H).le
  obtain ⟨a, ha⟩ := (K.exists_cocharacter_centralizerOfPoints_iff H _).mpr ⟨⟨c, rfl⟩, hc⟩
  have hca : CocharFactorsThrough (C.identityComponentIdeal k A) (K.cocharacter k c) :=
    ha ▸ cocharFactorsThrough_identityComponentIdeal C a
  obtain ⟨p, hp, u, hu, q, hq, he⟩ := hca.exists_parabolic_unipotent_parabolic hg
  obtain ⟨R, hr, hpr, hrs⟩ := exists_common_partner_of_factorization c hc hp.1 (hC hp.2).1
    (hC hp.2).2 (dynamicUnipotent_le_dynamicParabolic _ _ _ hu.1) (hC hu.2).1 hq.1
  rw [← he] at hrs
  refine ⟨R, _, hr, ?_, hpr, hrs, ?_⟩
  · intro x hx
    rw [mem_dynamicParabolic_conj_iff, mul_assoc, Subgroup.mem_centralizer_iff.mp (hC hg).2 x hx,
      inv_mul_cancel_left]
    exact ((le_dynamicLevi_iff _).mp hc).1 hx
  · obtain ⟨e, he⟩ := K.exists_conjugate_cocharacter c (hC hg).1
    apply (hrs.right.containsMaxTorusOf_inf_iff_commuting ⟨d, rfl⟩).mpr
    exact ⟨e, d, congrArg (dynamicParabolic k A) he.symm, rfl, by rw [he]; exact hgd.levi_symm⟩

omit [Algebra.FiniteType k A] in
/-- A Levi witness passes to every allowed overgroup of P. -/
theorem HasRelativeLeviContaining.of_le (hG : IsReductive k (Spec[k] A))
    (hp : HasRelativeLeviContaining k A K P H)
    (hq : IsRelativeRParabolic k A K Q) (h : P ≤ Q) :
    HasRelativeLeviContaining k A K Q H := by
  obtain ⟨R, hr, hh⟩ := (hasRelativeLeviContaining_iff_exists_partner hp.le).mp hp
  obtain ⟨S, hs, hrs, -⟩ := hr.symm.exists_overgroup hG hq h
  exact (hasRelativeLeviContaining_iff_exists_partner (hp.le.trans h)).mpr ⟨S, hs, hh.trans hrs⟩

omit [Algebra.FiniteType k A] in
/-- Testing every minimal member always works, with arbitrary closed K. -/
theorem isRelativelyGCompletelyReducible_iff_forall_minimal (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMinimalRelativeOvergroup k A K H P → HasRelativeLeviContaining k A K P H := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  rw [isRelativelyGCompletelyReducible_iff_exists_partner]
  constructor
  · intro h P hp
    exact (hasRelativeLeviContaining_iff_exists_partner hp.1.2).mpr (h P hp.1.1 hp.1.2)
  · intro h Q hq hh
    obtain ⟨P, hm, hpq⟩ := hq.exists_minimal_overgroup hh
    exact (hasRelativeLeviContaining_iff_exists_partner hh).mp ((h P hm).of_le hG hq hpq)

/-- Vertices of the graph of minimal allowed parabolics above H. -/
abbrev MinimalRelativeOvergroup (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :=
  {P // IsMinimalRelativeOvergroup k A K H P}

namespace MinimalRelativeOvergroup

/-- Two vertices share a maximal torus of K°. Equivalently, they
have commuting representatives from K. Loops are allowed. -/
def SharesMaxTorus (P Q : MinimalRelativeOvergroup k A K H) : Prop :=
  ContainsMaxTorusOf k A K (P.val ⊓ Q.val)

variable {V W : MinimalRelativeOvergroup k A K H}

theorem SharesMaxTorus.symm (h : V.SharesMaxTorus W) : W.SharesMaxTorus V := by
  rwa [SharesMaxTorus, inf_comm]

/-- The vertices with Levi witnesses cannot be separated by more than
three steps. The first two steps can even be signed partner steps. -/
theorem exists_three_steps (hG : IsReductive k (Spec[k] A))
    (hv : HasRelativeLeviContaining k A K V.val H)
    (hw : HasRelativeLeviContaining k A K W.val H) :
    ∃ R S : MinimalRelativeOvergroup k A K H,
      V.SharesMaxTorus R ∧ R.SharesMaxTorus S ∧ S.SharesMaxTorus W := by
  obtain ⟨R, S, hr, hs, hpr, hrs, ht⟩ := hv.exists_partners_to_torus hw
  have hm := hpr.isMinimalOvergroup hG V.property hr
  exact ⟨⟨R, hm⟩, ⟨S, hrs.isMinimalOvergroup hG hm hs⟩,
    hpr.containsMaxTorusOf, hrs.containsMaxTorusOf, ht⟩

/-- A Levi witness propagates along an arbitrary finite path. -/
theorem transfer_of_path (hG : IsReductive k (Spec[k] A))
    (hv : HasRelativeLeviContaining k A K V.val H)
    (h : Relation.ReflTransGen SharesMaxTorus V W) :
    HasRelativeLeviContaining k A K W.val H := by
  induction h with
  | refl => exact hv
  | @tail X Y _ ht ih => exact X.property.transfer hG ih Y.property.1.1 Y.property.1.2 ht

/-- If any minimal vertex has a Levi witness then the set of all
successful vertices is precisely its connected component. -/
theorem hasLevi_iff_reachable (hG : IsReductive k (Spec[k] A))
    (hv : HasRelativeLeviContaining k A K V.val H) :
    HasRelativeLeviContaining k A K W.val H ↔ Relation.ReflTransGen SharesMaxTorus V W := by
  refine ⟨fun hw => ?_, transfer_of_path hG hv⟩
  obtain ⟨R, S, hvr, hrs, hsw⟩ := exists_three_steps hG hv hw
  exact ((Relation.ReflTransGen.single hvr).tail hrs).tail hsw

end MinimalRelativeOvergroup

/-- The exact extra condition for Theorem 1.2(iii) to give (i) without
reductivity of K is connectivity of the minimal parabolics over H
under sharing a maximal torus of K°. -/
theorem isRelativelyGCompletelyReducible_iff_irreducibleInLevi_and_connected
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      (∃ c : Cocharacter k K.carrier, H ≤ dynamicLevi k A (K.cocharacter k c) ∧
        IsRelativelyIrreducibleInLevi k A K H (K.cocharacter k c)) ∧
      ∀ V W : MinimalRelativeOvergroup k A K H,
        Relation.ReflTransGen MinimalRelativeOvergroup.SharesMaxTorus V W := by
  constructor
  · intro h
    refine ⟨h.exists_irreducibleInLevi, fun V W => ?_⟩
    have hs := (isRelativelyGCompletelyReducible_iff_forall_minimal hG).mp h
    exact (MinimalRelativeOvergroup.hasLevi_iff_reachable hG (hs _ V.property)).mp
      (hs _ W.property)
  · rintro ⟨⟨c, hc, hi⟩, h⟩
    let V : MinimalRelativeOvergroup k A K H :=
      ⟨_, (isRelativelyIrreducibleInLevi_iff_minimal hG c hc).mp hi⟩
    apply (isRelativelyGCompletelyReducible_iff_forall_minimal hG).mpr
    intro P hp
    exact MinimalRelativeOvergroup.transfer_of_path hG ⟨c, rfl, hc⟩ (h V ⟨P, hp⟩)

end AlgebraicGeometry.GroupScheme
