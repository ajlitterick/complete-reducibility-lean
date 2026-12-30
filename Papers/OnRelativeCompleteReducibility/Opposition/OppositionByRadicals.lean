import Papers.OnRelativeCompleteReducibility.Opposition.LeastOpposite
import Papers.OnRelativeCompleteReducibility.Parabolics.Restriction
import Papers.OnRelativeCompleteReducibility.Parabolics.Levis.LeviIntersections

/-!
# Testing an ambient R-Levi intersection by unipotent radicals

Two R-parabolics in a reductive group have an ambient Levi intersection
exactly when each misses the unipotent radical of the other. This
condition only sees the intersections with G°. In connected G it already
implies opposition for the specified pair.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c d : Cocharacter k (Spec[k] A)}

/-- A limit in a closed subgroup stays in it if the subgroup contains
the cocharacter. This discharges the stability clause in the ring test. -/
theorem dynamicParabolic_inf_le_dynamicLevi_iff_disjoint
    (c : Cocharacter k (Spec[k] A)) (M : ClosedSubgroupScheme (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈
      M.pointsSubgroup (baseSpec k)) :
    dynamicParabolic k A c ⊓ M.pointsSubgroup (baseSpec k) ≤ dynamicLevi k A c ↔
      Disjoint (dynamicUnipotent k A c) (M.pointsSubgroup (baseSpec k)) := by
  rw [dynamicParabolic_inf_le_dynamicLevi_iff, disjoint_iff, and_iff_left_iff_imp]
  exact fun _ x => limitMap_mem_pointsSubgroup_of_mem c x hc

/-- Membership of one cocharacter in the other's Levi puts it in
the other's parabolic. -/
theorem CocharFactorsThrough.eval_mem_parabolic
    (h : CocharFactorsThrough (dynamicLeviIdeal k A d) c) (t : kˣ) :
    Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ dynamicParabolic k A d :=
  dynamicLevi_le_dynamicParabolic k A d ((killsIdeal_levi_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp h t))

/-- Commuting representatives for ambient R-parabolics. -/
theorem IsRParabolic.exists_commuting (hG : IsReductive k (Spec[k] A))
    (hP : IsRParabolic k A P) (hQ : IsRParabolic k A Q) :
    ∃ c d : Cocharacter k (Spec[k] A), P = dynamicParabolic k A c ∧
      Q = dynamicParabolic k A d ∧ CocharFactorsThrough (dynamicLeviIdeal k A c) d := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, hp, hc⟩ := (isRelativeRParabolic_top_iff.mpr hP).exists_cocharacter_mem
    (isRelativeRParabolic_top_iff.mpr hQ) hG
  obtain ⟨d, hq, hd⟩ := (isRelativeRParabolic_top_iff.mpr hQ).exists_cocharacter_in_levi_of_mem hc
  exact ⟨_, _, hp, hq, hd⟩

/-- Under commutation, disjointness in one direction is equivalent to
containment in the corresponding Levi. -/
theorem inf_le_dynamicLevi_iff_disjoint_of_commute
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c ⊓ dynamicParabolic k A d ≤ dynamicLevi k A c ↔
      Disjoint (dynamicUnipotent k A c) (dynamicParabolic k A d) := by
  rw [← dynamicParabolicScheme_pointsSubgroup k A d]
  apply dynamicParabolic_inf_le_dynamicLevi_iff_disjoint
  rw [dynamicParabolicScheme_pointsSubgroup]
  exact hd.levi_symm.eval_mem_parabolic

/-- An ambient R-Levi intersection is detected by two tests with
unipotent radicals. Neither connectedness nor K is needed. -/
theorem IsRParabolic.isRLevi_inf_iff_disjoint (hG : IsReductive k (Spec[k] A))
    (hP : IsRParabolic k A P) (hQ : IsRParabolic k A Q) :
    IsRLevi k A (P ⊓ Q) ↔ Disjoint (unipotentRadicalOfPoints P) Q ∧
      Disjoint (unipotentRadicalOfPoints Q) P := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, d, rfl, rfl, hd⟩ := hP.exists_commuting hG hQ
  rw [unipotentRadicalOfPoints_dynamicParabolic hG, unipotentRadicalOfPoints_dynamicParabolic hG,
    ← inf_le_dynamicLevi_iff_disjoint_of_commute hd,
    ← inf_le_dynamicLevi_iff_disjoint_of_commute hd.levi_symm]
  constructor
  · intro hl
    exact ⟨dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hd.levi_symm.eval_mem_parabolic hl,
      dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG _ hd.eval_mem_parabolic
        (by rwa [inf_comm])⟩
  · rintro ⟨hc, he⟩
    obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add
      (K := ClosedSubgroupScheme.top _) c d hd
    obtain ⟨e, -, -, hL⟩ := hm m le_rfl
    refine ⟨_, Eq.trans ?_ hL.symm⟩
    exact le_antisymm (le_inf hc ((inf_comm _ _).le.trans he))
      (inf_le_inf (dynamicLevi_le_dynamicParabolic _ _ _) (dynamicLevi_le_dynamicParabolic _ _ _))

/-- With commuting representatives, the ambient R-Levi test means
precisely that Q and the opposite of P have the same connected part. -/
theorem isRLevi_inf_iff_inf_identityComponent_eq_neg [Algebra.FiniteType k A]
    (hG : IsReductive k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    IsRLevi k A (dynamicParabolic k A c ⊓ dynamicParabolic k A d) ↔
      dynamicParabolic k A d ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) =
      dynamicParabolic k A c.neg ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) := by
  have := isReduced_of_isReductive hG
  have hp : IsRParabolic k A (dynamicParabolic k A c) := ⟨c, rfl⟩
  have hq : IsRParabolic k A (dynamicParabolic k A d) := ⟨d, rfl⟩
  have hn := dynamicParabolic_neg_inf_le_iff (identityComponentIdeal k A)
    (isReductive_quotient_identityComponentIdeal hG) (cocharFactorsThrough_identityComponentIdeal' c)
    (cocharFactorsThrough_identityComponentIdeal' d.neg) (CocharFactorsThrough.neg _ hd)
  rw [Cocharacter.neg_involutive] at hn
  rw [hp.isRLevi_inf_iff_disjoint hG hq, unipotentRadicalOfPoints_dynamicParabolic hG,
    unipotentRadicalOfPoints_dynamicParabolic hG,
    hq.disjoint_iff_inf_identityComponent_le_neg c
      (CocharFactorsThrough.neg _ hd.levi_symm).eval_mem_parabolic,
    hp.disjoint_iff_inf_identityComponent_le_neg d
      (CocharFactorsThrough.neg _ hd).eval_mem_parabolic]
  exact ⟨fun h => le_antisymm (le_inf h.1 inf_le_right) (le_inf (hn.mpr h.2) inf_le_right),
    fun he => ⟨he.le.trans inf_le_left, hn.mp (he.ge.trans inf_le_left)⟩⟩

/-- For any allowed pair the intersection is relatively CR exactly
when some signed partner of P agrees with Q on the identity component.
In particular a common torus of K° is then automatic. -/
theorem IsRelativeRParabolic.relativeCR_inf_iff_partner_on_identityComponent
    [Algebra.FiniteType k A] (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativelyGCompletelyReducible k A K (P ⊓ Q) ↔
      ∃ S, IsRelativeParabolicPartner k A K P S ∧
        Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) =
        S ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) := by
  rw [hP.relativeCR_inf_iff_levi_and_maxTorus hG hQ]
  constructor
  · rintro ⟨hl, ht⟩
    obtain ⟨c, d, rfl, rfl, hd⟩ := (hP.containsMaxTorusOf_inf_iff_commuting hQ).mp ht
    exact ⟨_, ⟨c, rfl, rfl⟩, (isRLevi_inf_iff_inf_identityComponent_eq_neg hG hd).mp hl⟩
  · rintro ⟨S, ⟨c, rfl, rfl⟩, he⟩
    have hc (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k c.neg) t) ∈ Q := by
      rw [K.cocharacter_neg]
      apply (he.ge.trans inf_le_left)
      exact ⟨(killsIdeal_parabolic_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval
        _ _).mp (cocharFactorsThrough_dynamicParabolicIdeal _) t),
        (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal _ _).mpr
          ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
            (cocharFactorsThrough_identityComponentIdeal' _) t)⟩
    obtain ⟨d, rfl, hd⟩ := hQ.exists_cocharacter_in_levi_of_mem hc
    rw [K.cocharacter_neg, dynamicLeviIdeal_neg] at hd
    exact ⟨(isRLevi_inf_iff_inf_identityComponent_eq_neg hG hd).mpr he,
      (hP.containsMaxTorusOf_inf_iff_commuting hQ).mpr ⟨c, d, rfl, rfl, hd⟩⟩

/-- In connected reductive G the relative CR of the intersection by
itself detects opposition, for arbitrary closed K. -/
theorem isRelativeParabolicPartner_iff_relativeCR_inf_of_connected
    [ConnectedSpace (Spec ↧A)] (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativeParabolicPartner k A K P Q ↔ IsRelativelyGCompletelyReducible k A K (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  rw [hP.relativeCR_inf_iff_partner_on_identityComponent hG hQ,
    identityComponent_pointsSubgroup_eq_top]
  simp

/-- A torus formulation of the connected pair criterion. -/
theorem isRelativeParabolicPartner_iff_isRLevi_and_maxTorus
    [Algebra.FiniteType k A] [ConnectedSpace (Spec ↧A)] (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativeParabolicPartner k A K P Q ↔
      IsRLevi k A (P ⊓ Q) ∧ ContainsMaxTorusOf k A K (P ⊓ Q) :=
  (isRelativeParabolicPartner_iff_relativeCR_inf_of_connected hG hP hQ).trans
    (hP.relativeCR_inf_iff_levi_and_maxTorus hG hQ)

/-- The literal fixed-pair criterion for connected G and reductive K. -/
theorem isRelativeParabolicPartner_iff_isRLevi_of_connected
    [ConnectedSpace (Spec ↧A)] (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRelativeParabolicPartner k A K P Q ↔ IsRLevi k A (P ⊓ Q) :=
  (isRelativeParabolicPartner_iff_relativeCR_inf_of_connected hG hP hQ).trans
    (hP.relativeCR_inf_iff_isRLevi hG hK hQ)

end AlgebraicGeometry.GroupScheme
