import Papers.OnRelativeCompleteReducibility.Parabolics.Chains
import Papers.OnRelativeCompleteReducibility.Opposition.LeviMeets

/-!
# The least parabolic giving a prescribed Levi intersection

In a disconnected reductive group, P(c) ∩ Q = L(c) need not determine
Q uniquely. It does determine its least possible value, P(−c).
This repairs the intersection-only reading of BMR Lemma 6.11.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- The elementary intersection test is valid over every base ring,
and Q can be an arbitrary point subgroup. -/
theorem dynamicParabolic_inf_eq_dynamicLevi_iff
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
    (c : Cocharacter R (Spec[R] A)) {Q : Subgroup (Points (Spec[R] A) (baseSpec R))} :
    dynamicParabolic R A c ⊓ Q = dynamicLevi R A c ↔
      dynamicLevi R A c ≤ Q ∧ Disjoint (dynamicUnipotent R A c) Q := by
  constructor
  · intro h
    exact ⟨h.ge.trans inf_le_right, disjoint_iff.mpr
      ((dynamicParabolic_inf_le_dynamicLevi_iff c).mp h.le).1⟩
  · rintro ⟨hl, hu⟩
    exact le_antisymm ((dynamicParabolic_inf_le_dynamicLevi_iff c).mpr
      ⟨disjoint_iff.mp hu, fun x _ => hl (limitMap_mem_dynamicLevi R A c x)⟩)
      (le_inf (dynamicLevi_le_dynamicParabolic _ _ _) hl)

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {c : Cocharacter k (Spec[k] A)}

/-- Every ambient R-parabolic realising the specified intersection
contains the opposite. Connectedness of G is unnecessary. -/
theorem IsRParabolic.neg_le_of_inf_eq (hG : IsReductive k (Spec[k] A))
    (hQ : IsRParabolic k A Q)
    (hi : dynamicParabolic k A c ⊓ Q = dynamicLevi k A c) :
    dynamicParabolic k A c.neg ≤ Q := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  have hc (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q :=
    (hi.ge.trans inf_le_right) ((killsIdeal_levi_iff_mem _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ c).mp (cocharFactorsThrough_dynamicLeviIdeal c) t))
  obtain ⟨d, hq, hd⟩ : ∃ d : Cocharacter k (Spec[k] A), Q = dynamicParabolic k A d ∧
      CocharFactorsThrough (dynamicLeviIdeal k A c) d :=
    (isRelativeRParabolic_top_iff.mpr hQ).exists_cocharacter_in_levi_of_mem (c := c) hc
  subst Q
  have he : CocharFactorsThrough (dynamicParabolicIdeal k A c) d :=
    fun a ha => hd a (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c ha)
  have hl : dynamicParabolic k A d ⊓ dynamicParabolic k A c ≤ dynamicLevi k A d :=
    dynamicParabolic_inf_le_dynamicLevi_of_isRLevi hG d
      (fun t => (killsIdeal_parabolic_iff_mem _ _).mp
        ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp he t))
      ⟨c, (inf_comm _ _).trans hi⟩
  have hp : dynamicParabolic k A c ≤ dynamicParabolic k A d.neg := by
    apply (dynamicParabolic_le_iff_of_cocharFactorsThrough d.neg c
      (CocharFactorsThrough.neg _ he)).mpr
    rw [Cocharacter.neg_involutive, disjoint_iff, inf_comm]
    refine ⟨?_, ((dynamicParabolic_inf_le_dynamicLevi_iff d).mp hl).1⟩
    rw [inf_comm, hi] at hl
    exact hl.trans ((le_dynamicLevi_iff d).mp le_rfl).2
  have hn := dynamicParabolic_neg_le hG (CocharFactorsThrough.neg _ hd) hp
  rwa [Cocharacter.neg_involutive] at hn

/-- The least element formulation of the opposition lemma. -/
theorem isLeast_parabolic_inf_eq_dynamicLevi (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    IsLeast {Q | IsRParabolic k A Q ∧ dynamicParabolic k A c ⊓ Q = dynamicLevi k A c}
      (dynamicParabolic k A c.neg) :=
  ⟨⟨⟨_, rfl⟩, dynamicParabolic_inter_neg _ _ _⟩, fun _ h => h.1.neg_le_of_inf_eq hG h.2⟩

/-- The same least element is available in any allowed family
realising the pair (P,L) with one cocharacter. -/
theorem IsRelativeParabolicPartner.isLeast (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) :
    IsLeast {S | IsRelativeRParabolic k A K S ∧ P ⊓ S = P ⊓ Q} Q := by
  refine ⟨⟨h.right, rfl⟩, ?_⟩
  obtain ⟨d, rfl, rfl⟩ := h
  rintro S ⟨hS, he⟩
  rw [dynamicParabolic_inter_neg] at he
  exact hS.isRParabolic.neg_le_of_inf_eq hG he

section Components

variable [Algebra.FiniteType k A]

/-- If Q contains c, the obstruction from U(−c) tests the entire
connected part of Q. This direction needs no reductivity. -/
theorem IsRParabolic.inf_identityComponent_le_of_disjoint
    (hQ : IsRParabolic k A Q) (c : Cocharacter k (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ Q)
    (hd : Disjoint Q (dynamicUnipotent k A c.neg)) :
    Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c := by
  obtain ⟨d, rfl⟩ := hQ
  let J := identityComponentIdeal k A
  let I := dynamicParabolicIdeal k A d ⊔ J
  have : I.IsHopfIdeal k := by
    change (dynamicParabolicIdeal k A d ⊔ J).IsHopfIdeal k
    rw [← comap_map_mk_eq_sup, map_mk_dynamicParabolicIdeal J d
      (cocharFactorsThrough_identityComponentIdeal' d)]
    exact isHopfIdeal_comap_mk J _
  have : IsDomain (A ⧸ I) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr (dynamicParabolicIdeal_sup_identityComponent_isPrime d)
  have hI : CocharFactorsThrough I c := by
    change dynamicParabolicIdeal k A d ⊔ J ≤ RingHom.ker (cocharAlg k c).toRingHom
    refine sup_le ?_ (fun a => cocharFactorsThrough_identityComponentIdeal' c a)
    exact fun a => (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
      (fun t => (killsIdeal_parabolic_iff_mem _ _).mpr (hc t)) a
  have hle : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤
      dynamicParabolic k A d := by
    rw [← dynamicParabolicScheme_pointsSubgroup]
    exact ClosedSubgroupScheme.pointsSubgroup_mono
      ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr le_sup_left) _
  have hp := dynamicParabolicIdeal_le_of_disjoint I c hI (hd.mono_left hle)
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  exact (killsIdeal_parabolic_iff_mem _ _).mp fun a ha =>
    (killsIdeal_parabolic_sup_identityComponent_iff d g).mpr hx a (hp ha)

/-- The positive unipotent subgroup is connected. -/
theorem dynamicUnipotent_le_identityComponent [_root_.IsReduced A]
    (c : Cocharacter k (Spec[k] A)) :
    dynamicUnipotent k A c ≤ (identityComponent k A).pointsSubgroup (baseSpec k) := by
  have := (Ideal.Quotient.isDomain_iff_prime _).mp (isDomain_dynamicUnipotent c)
  rw [← dynamicUnipotentScheme_pointsSubgroup]
  exact ClosedSubgroupScheme.pointsSubgroup_mono
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff _ _).mpr
      (identityComponentIdeal_le_of_isPrime _)) _

/-- If Q contains −c, missing U(c) is precisely the inclusion
of Q ∩ G° in P(−c). -/
theorem IsRParabolic.disjoint_iff_inf_identityComponent_le_neg [_root_.IsReduced A]
    (hQ : IsRParabolic k A Q) (c : Cocharacter k (Spec[k] A))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c.neg t) ∈ Q) :
    Disjoint (dynamicUnipotent k A c) Q ↔
      Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c.neg := by
  constructor
  · intro hd
    apply hQ.inf_identityComponent_le_of_disjoint _ hc
    rw [Cocharacter.neg_involutive]
    exact hd.symm
  · intro hq
    have hd := disjoint_dynamicParabolic_dynamicUnipotent_neg c.neg
    rw [Cocharacter.neg_involutive] at hd
    exact Subgroup.disjoint_def.mpr fun hx hy =>
      Subgroup.disjoint_def.mp hd (hq ⟨hy, dynamicUnipotent_le_identityComponent _ hx⟩) hx

/-- The complete ambiguity in choosing Q with prescribed Levi
intersection is enlargement of the opposite without enlarging its
intersection with G°. -/
theorem IsRParabolic.inf_eq_iff_neg_le_and_identityComponent (hG : IsReductive k (Spec[k] A))
    (hQ : IsRParabolic k A Q) (c : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c ⊓ Q = dynamicLevi k A c ↔
      dynamicParabolic k A c.neg ≤ Q ∧
      Q ⊓ (identityComponent k A).pointsSubgroup (baseSpec k) ≤ dynamicParabolic k A c.neg := by
  have := isReduced_of_isReductive hG
  have hh (hp : dynamicParabolic k A c.neg ≤ Q) :=
    hQ.disjoint_iff_inf_identityComponent_le_neg c fun t =>
      hp ((killsIdeal_parabolic_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval
        _ _).mp (cocharFactorsThrough_dynamicParabolicIdeal _) t))
  constructor
  · intro hi
    have hle := hQ.neg_le_of_inf_eq hG hi
    exact ⟨hle, (hh hle).mp ((dynamicParabolic_inf_eq_dynamicLevi_iff c).mp hi).2⟩
  · rintro ⟨hp, hq⟩
    exact (dynamicParabolic_inf_eq_dynamicLevi_iff c).mpr
      ⟨((le_dynamicLevi_iff c).mp le_rfl).2.trans hp, (hh hp).mpr hq⟩

/-- A connected reduced affine algebraic group has every point in G°. -/
theorem identityComponent_pointsSubgroup_eq_top [ConnectedSpace (Spec ↧A)]
    [_root_.IsReduced A] :
    (identityComponent k A).pointsSubgroup (baseSpec k) = ⊤ := by
  apply top_unique
  intro x _
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  apply (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (identityComponentIdeal k A) g).mpr
  rw [(connectedSpace_spec_iff_identityComponentIdeal_eq_bot k A).mp inferInstance]
  intro a ha
  rw [Ideal.mem_bot.mp ha, map_zero]

end Components

/-- In a connected reductive group the intersection alone suffices
to recognise the opposite for a prescribed Levi of P. -/
theorem IsRParabolic.inf_eq_iff_eq_neg [ConnectedSpace (Spec ↧A)]
    (hG : IsReductive k (Spec[k] A)) (hQ : IsRParabolic k A Q)
    (c : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c ⊓ Q = dynamicLevi k A c ↔ Q = dynamicParabolic k A c.neg := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  refine ⟨fun hi => ?_, fun he => he.symm ▸ dynamicParabolic_inter_neg _ _ _⟩
  obtain ⟨hp, hq⟩ := (hQ.inf_eq_iff_neg_le_and_identityComponent hG c).mp hi
  rw [identityComponent_pointsSubgroup_eq_top, inf_top_eq] at hq
  exact le_antisymm hq hp

end AlgebraicGeometry.GroupScheme
