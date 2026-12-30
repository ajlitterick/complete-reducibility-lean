import Papers.OnRelativeCompleteReducibility.Opposition.CommonLevi

/-!
# Relative overgroups and maximality under opposition

Over an algebraically closed field, any allowed Q containing the image
of a given c in K has a representative commuting with c. It follows that
every reductive L(c) for such a cocharacter is relatively CR.

For reductive G, negation respects inclusion for commuting representatives.
Signed partners preserve maximal proper membership. The acting subgroup
scheme K can be any closed subgroup scheme.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For commuting cocharacters, inclusion of the parabolics implies
inclusion of the corresponding Levi subgroups. -/
theorem dynamicLevi_le_of_dynamicParabolic_le (hG : IsReductive k (Spec[k] A))
    {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d) :
    dynamicLevi k A c ≤ dynamicLevi k A d := by
  rw [← dynamicLeviScheme_pointsSubgroup]
  apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _
    (isReductive_dynamicLevi_of_isReductive hG c) d hd
  change (dynamicLeviScheme k A c).pointsSubgroup _ ≤ _
  rw [dynamicLeviScheme_pointsSubgroup]
  exact (dynamicLevi_le_dynamicParabolic k A c).trans h

/-- Negating commuting cocharacters preserves inclusion. The unipotent
subgroup U(d) lies in P(c), so its intersection with P(−c) lies in
L(c) ≤ L(d) and must be trivial. -/
theorem dynamicParabolic_neg_le (hG : IsReductive k (Spec[k] A))
    {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (h : dynamicParabolic k A c ≤ dynamicParabolic k A d) :
    dynamicParabolic k A c.neg ≤ dynamicParabolic k A d.neg := by
  have := finiteType_of_isReductive hG
  have := isReduced_of_isReductive hG
  have hL := dynamicLevi_le_of_dynamicParabolic_le hG hd h
  have hd' : CocharFactorsThrough (dynamicParabolicIdeal k A c.neg) d.neg := by
    have he : CocharFactorsThrough (dynamicLeviIdeal k A c.neg) d.neg := by
      rw [dynamicLeviIdeal_neg]
      exact CocharFactorsThrough.neg _ hd
    exact fun a ha => he a (dynamicParabolicIdeal_le_dynamicLeviIdeal k A c.neg ha)
  rw [dynamicParabolic_le_iff_of_cocharFactorsThrough d.neg c.neg hd', dynamicLevi_neg,
    Cocharacter.neg_involutive k _]
  refine ⟨((le_dynamicLevi_iff d).mp hL).2, Subgroup.disjoint_def.mpr ?_⟩
  intro x hx hu
  have hxL : x ∈ dynamicLevi k A c := by
    rw [← dynamicParabolic_inter_neg]
    exact ⟨BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ h hu, hx⟩
  have hx' : x ∈ dynamicLevi k A d ⊓ dynamicUnipotent k A d := ⟨hL hxL, hu⟩
  rwa [dynamicLevi_inf_dynamicUnipotent, Subgroup.mem_bot] at hx'

theorem dynamicParabolic_neg_le_iff (hG : IsReductive k (Spec[k] A))
    {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c.neg ≤ dynamicParabolic k A d.neg ↔
      dynamicParabolic k A c ≤ dynamicParabolic k A d := by
  refine ⟨fun h => ?_, dynamicParabolic_neg_le hG hd⟩
  have he : CocharFactorsThrough (dynamicLeviIdeal k A c.neg) d.neg := by
    rw [dynamicLeviIdeal_neg]
    exact CocharFactorsThrough.neg _ hd
  simpa only [Cocharacter.neg_involutive k _] using dynamicParabolic_neg_le hG he h

theorem dynamicParabolic_neg_eq_top_iff (hG : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) :
    dynamicParabolic k A c.neg = ⊤ ↔ dynamicParabolic k A c = ⊤ := by
  constructor
  · intro h
    have hl := dynamicLevi_eq_top_of_dynamicParabolic_eq_top hG _ h
    rw [dynamicLevi_neg] at hl
    exact top_unique ((le_dynamicLevi_iff _).mp hl.ge).1
  · exact fun h =>
      top_unique ((le_dynamicLevi_iff _).mp (dynamicLevi_eq_top_of_dynamicParabolic_eq_top hG _ h).ge).2

/-- Choose a conjugate of the *larger* defining cocharacter, fixing
the smaller defining cocharacter. The subgroup need only be reduced. -/
theorem exists_cocharConj_in_levi_of_le [Algebra.FiniteType k A] [_root_.IsReduced A]
    (c d : Cocharacter k (Spec[k] A)) (h : parSubgroup k k c ≤ parSubgroup k k d) :
    ∃ u ∈ parSubgroup k k d, ∀ s t : kˣ,
      cocharEval (k := k) c s * cocharEval (k := k) (cocharConj u d) t =
        cocharEval (k := k) (cocharConj u d) t * cocharEval (k := k) c s := by
  obtain ⟨u, hu, hcomm⟩ := BMR.exists_killsIdeal_unipotent_commute d c (fun g hg => by
    rw [killsIdeal_parabolic_iff] at hg ⊢
    exact h hg)
  refine ⟨u, (killsIdeal_parabolic_iff k _).mp fun a ha =>
    hu a (dynamicParabolicIdeal_le_dynamicUnipotentIdeal k A d ha), fun s t => ?_⟩
  have he := hcomm t s
  rw [cocharEval_cocharConj, inv_inv] at he
  rw [cocharEval_cocharConj]
  have eq := congrArg (fun z => u * z * u⁻¹) he.symm
  simpa only [mul_assoc, inv_mul_cancel_left, mul_inv_cancel_left, mul_inv_cancel, mul_one] using eq

/-- To choose a representative of Q commuting with a given cocharacter c
in K it suffices that the image of c lie in Q. Apply nested conjugacy
inside Q ∩ K° where the parabolic defined by any representative of Q
is the entire group. No reductivity is required. -/
theorem IsRelativeRParabolic.exists_cocharacter_in_levi_of_mem [Algebra.FiniteType k A]
    (hQ : IsRelativeRParabolic k A K Q) {c : Cocharacter k K.carrier}
    (h : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k c) t) ∈ Q) :
    ∃ d : Cocharacter k K.carrier, Q = dynamicParabolic k A (K.cocharacter k d) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
  obtain ⟨d, rfl⟩ := hQ
  let J := K.identityComponentIdeal k A
  have hd₀ := cocharFactorsThrough_identityComponentIdeal K d
  let I := Ideal.comap (Ideal.Quotient.mk J)
    (dynamicParabolicIdeal k _ (cocharRestrict J _ hd₀))
  have : I.IsHopfIdeal k := isHopfIdeal_comap_mk J _
  have : _root_.IsReduced (A ⧸ I) :=
    isReduced_quotient_comap_dynamicParabolicIdeal J _ hd₀
  have : Algebra.FiniteType k (A ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I) Ideal.Quotient.mk_surjective
  have he : I = dynamicParabolicIdeal k A (K.cocharacter k d) ⊔ J := by
    rw [← comap_map_mk_eq_sup, map_mk_dynamicParabolicIdeal J _ hd₀]
  have hc : CocharFactorsThrough I (K.cocharacter k c) := by
    rw [he]
    change _ ≤ RingHom.ker (cocharAlg k (K.cocharacter k c)).toRingHom
    refine sup_le ?_ (fun a ha => cocharFactorsThrough_identityComponentIdeal K c a ha)
    exact fun a ha => (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr
      (fun t => (killsIdeal_parabolic_iff_mem _ _).mpr (h t)) a ha
  have hd : CocharFactorsThrough I (K.cocharacter k d) := by
    rw [he]
    change _ ≤ RingHom.ker (cocharAlg k (K.cocharacter k d)).toRingHom
    exact sup_le (fun a ha => cocharFactorsThrough_dynamicParabolicIdeal _ a ha) (fun a => hd₀ a)
  have hi : ClosedSubgroupScheme.ofHopfIdeal k A I ≤ K :=
    ((ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff I J).mpr (by rw [he]; exact le_sup_right)).trans
      (K.identityComponent_le k A)
  let f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom (R := k) I)
  have hsub : parSubgroup k k (cocharRestrict I _ hc) ≤ parSubgroup k k (cocharRestrict I _ hd) := by
    intro g _
    rw [mem_parSubgroup_cocharRestrict_iff, ← killsIdeal_parabolic_iff]
    have hp : dynamicParabolicIdeal k A (K.cocharacter k d) ≤ I := by rw [he]; exact le_sup_left
    exact fun a ha => killsIdeal_kPointsPullHom_mk I g a (hp ha)
  obtain ⟨u, hu, hcomm⟩ := exists_cocharConj_in_levi_of_le (k := k) (A := A ⧸ I)
    (cocharRestrict I _ hc) (cocharRestrict I _ hd) hsub
  have huK : Spec.mapMulEquiv (f u) ∈ K.pointsSubgroup (baseSpec k) :=
    ClosedSubgroupScheme.pointsSubgroup_mono hi _
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr (killsIdeal_kPointsPullHom_mk I u))
  obtain ⟨x, hx⟩ := huK
  have hx' : x ≫ K.incl = Spec.mapMulEquiv (f u) := hx
  refine ⟨Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ x) d, ?_, ?_⟩
  · rw [cocharacter_conj_point, hx']
    exact (dynamicParabolic_conj_of_mem k A _
      ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mpr
        ((mem_parSubgroup_cocharRestrict_iff I _ hd u).mp hu))).symm
  · rw [cocharacter_conj_point, hx', cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    apply (killsIdeal_dynamicLeviIdeal_iff_commute _ _).mpr
    intro s
    change _ * cocharEval (k := k) (cocharConj (f u) (K.cocharacter k d)) t =
      cocharEval (k := k) (cocharConj (f u) (K.cocharacter k d)) t * _
    have hh := congrArg (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I)) (hcomm s t)
    simp only [cocharEval_cocharConj, map_mul, map_inv, kPointsPullHom_cocharEval_cocharRestrict] at hh
    rw [cocharEval_cocharConj]
    exact hh

/-- The usual nested-parabolic form. -/
theorem IsRelativeRParabolic.exists_cocharacter_in_levi_of_le [Algebra.FiniteType k A]
    (hQ : IsRelativeRParabolic k A K Q) {c : Cocharacter k K.carrier}
    (h : dynamicParabolic k A (K.cocharacter k c) ≤ Q) :
    ∃ d : Cocharacter k K.carrier, Q = dynamicParabolic k A (K.cocharacter k d) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
  refine hQ.exists_cocharacter_in_levi_of_mem fun t => h ?_
  exact (killsIdeal_parabolic_iff_mem _ _).mp
    ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
      (cocharFactorsThrough_dynamicParabolicIdeal _) t)

/-- If c is a cocharacter of K and L(c) is reductive, then L(c) is
relatively completely reducible. Neither G nor K need be reductive. -/
theorem isRelativelyGCompletelyReducible_dynamicLevi_of_reductive [Algebra.FiniteType k A]
    (c : Cocharacter k K.carrier)
    (hL : IsReductive k (Spec[k] (A ⧸ dynamicLeviIdeal k A (K.cocharacter k c)))) :
    IsRelativelyGCompletelyReducible k A K (dynamicLevi k A (K.cocharacter k c)) := by
  intro d hd
  have hQ : IsRelativeRParabolic k A K (dynamicParabolic k A (K.cocharacter k d)) := ⟨d, rfl⟩
  obtain ⟨e, he, hc⟩ := hQ.exists_cocharacter_in_levi_of_mem (c := c) fun t =>
    hd ((killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
      (cocharFactorsThrough_dynamicLeviIdeal _) t))
  refine ⟨e, he, ?_⟩
  rw [← dynamicLeviScheme_pointsSubgroup]
  apply le_dynamicLevi_of_reductive_of_cocharFactorsThrough _ hL _ hc
  change (dynamicLeviScheme k A (K.cocharacter k c)).pointsSubgroup _ ≤ _
  rw [dynamicLeviScheme_pointsSubgroup, ← he]
  exact hd

theorem IsRelativeParabolicPartner.relativeCR_inf (hG : IsReductive k (Spec[k] A))
    (h : IsRelativeParabolicPartner k A K P Q) :
    IsRelativelyGCompletelyReducible k A K (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl, rfl⟩ := h
  rw [dynamicParabolic_inter_neg]
  exact isRelativelyGCompletelyReducible_dynamicLevi_of_reductive c
    (isReductive_dynamicLevi_of_isReductive hG _)

theorem CocharFactorsThrough.levi_symm {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    CocharFactorsThrough (dynamicLeviIdeal k A d) c := by
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute] at *
  exact fun s t => (hd t s).symm

/-- Each overgroup of Q has a partner over P. Strict inclusion and
properness are preserved. -/
theorem IsRelativeParabolicPartner.exists_overgroup (hG : IsReductive k (Spec[k] A))
    (hPQ : IsRelativeParabolicPartner k A K P Q)
    (hS : IsRelativeRParabolic k A K S) (hQS : Q ≤ S) :
    ∃ T, IsRelativeParabolicPartner k A K S T ∧ P ≤ T ∧ (T ≤ P ↔ S ≤ Q) ∧ (T = ⊤ ↔ S = ⊤) := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl, rfl⟩ := hPQ.symm
  obtain ⟨d, rfl, hd⟩ := hS.exists_cocharacter_in_levi_of_le hQS
  exact ⟨_, ⟨d, rfl, rfl⟩, dynamicParabolic_neg_le hG hd hQS,
    dynamicParabolic_neg_le_iff hG hd.levi_symm, dynamicParabolic_neg_eq_top_iff hG _⟩

/-- Lemma 2.7 for maximal proper members, with a signed representative.
G is reductive, but K may be any closed subgroup scheme. -/
theorem IsRelativeParabolicPartner.isMaximal (hG : IsReductive k (Spec[k] A))
    (hPQ : IsRelativeParabolicPartner k A K P Q) (hP : IsMaximalRelativeRParabolic k A K P) :
    IsMaximalRelativeRParabolic k A K Q := by
  refine ⟨⟨hPQ.right, ?_⟩, ?_⟩
  · obtain ⟨c, rfl, rfl⟩ := hPQ
    exact mt (dynamicParabolic_neg_eq_top_iff hG _).mp hP.ne_top
  · rintro S ⟨hS, hs⟩ hQS
    obtain ⟨T, hST, hPT, hle, ht⟩ := hPQ.exists_overgroup hG hS hQS
    exact hle.mp (hP.2 ⟨hST.right, mt ht.mp hs⟩ hPT)

variable {c d : Cocharacter k (Spec[k] A)}

/-- Two commuting cocharacters representing the same parabolic give
the same Levi. -/
theorem dynamicLevi_eq_of_commute_of_parabolic_eq (hG : IsReductive k (Spec[k] A))
    (hc : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (hp : dynamicParabolic k A c = dynamicParabolic k A d) :
    dynamicLevi k A c = dynamicLevi k A d :=
  le_antisymm (dynamicLevi_le_of_dynamicParabolic_le hG hc hp.le)
    (dynamicLevi_le_of_dynamicParabolic_le hG hc.levi_symm hp.ge)

/-- Conjugation inside a Levi preserves factorization into it. -/
theorem CocharFactorsThrough.conj_in_levi
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    {g : Points (Spec[k] A) (baseSpec k)} (hg : g ∈ dynamicLevi k A c) :
    CocharFactorsThrough (dynamicLeviIdeal k A c)
      (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) d) := by
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  rw [cocharFactorsThrough_iff_forall_cocharEval] at hd ⊢
  intro t
  change KillsIdeal k A _ (cocharEval (k := k) (cocharConj y d) t)
  rw [cocharEval_cocharConj, killsIdeal_levi_iff_mem, map_mul, map_mul, map_inv]
  exact mul_mem (mul_mem hg ((killsIdeal_levi_iff_mem c _).mp (hd t))) (inv_mem hg)

/-- Negation commutes with conjugation, over any base ring. -/
theorem Cocharacter.neg_conj {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B]
    (g : Points (Spec[R] B) (baseSpec R)) (a : Cocharacter R (Spec[R] B)) :
    (Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) a).neg =
      Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ g) a.neg := by
  apply Cocharacter.ext
  change Gm.powHom R (-1) ≫ a.hom ≫ conjBy ((baseSpecIsoUnit R).inv ≫ g) =
    (Gm.powHom R (-1) ≫ a.hom) ≫ conjBy ((baseSpecIsoUnit R).inv ≫ g)
  rw [Category.assoc]

end AlgebraicGeometry.GroupScheme
