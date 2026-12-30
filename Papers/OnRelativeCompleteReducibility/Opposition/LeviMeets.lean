import Papers.OnRelativeCompleteReducibility.Opposition.Meets

/-!
# Combining Levi witnesses and Theorem 1.4

Given two parabolics in the allowed family with a common allowed lower bound,
choose commuting representatives c,d. If H can be put in L(c) and L(d) by
unipotent conjugators u and v respectively, then u times the limit of v
along c puts H in both. This gives the maximal test for the reconstructed
family and requires no reductivity of K for cocharacter partners.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {P H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- A Levi of P, obtained from a cocharacter of K, contains H. -/
def HasRelativeLeviContaining (R : Type u) [CommRing R] (A : Type u) [CommRing A] [HopfAlgebra R A]
    (K : ClosedSubgroupScheme (Spec[R] A)) (P H : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    Prop :=
  ∃ c : Cocharacter R K.carrier, P = dynamicParabolic R A (K.cocharacter R c) ∧
    H ≤ dynamicLevi R A (K.cocharacter R c)

theorem HasRelativeLeviContaining.isRelativeRParabolic
    (h : HasRelativeLeviContaining R A K P H) : IsRelativeRParabolic R A K P := by
  obtain ⟨c, he, -⟩ := h
  exact ⟨c, he⟩

theorem HasRelativeLeviContaining.le (h : HasRelativeLeviContaining R A K P H) : H ≤ P := by
  obtain ⟨c, rfl, hl⟩ := h
  exact hl.trans (dynamicLevi_le_dynamicParabolic R A _)

theorem top_hasRelativeLeviContaining : HasRelativeLeviContaining R A K ⊤ H := by
  refine ⟨trivialCocharacter R K.carrier, ?_, ?_⟩
  · rw [K.cocharacter_trivial, dynamicParabolic_trivial]
  · rw [K.cocharacter_trivial, dynamicLevi_trivial]
    exact le_top

theorem hasRelativeLeviContaining_iff_exists_partner (hp : H ≤ P) :
    HasRelativeLeviContaining R A K P H ↔
      ∃ Q, IsRelativeParabolicPartner R A K P Q ∧ H ≤ Q := by
  constructor
  · rintro ⟨c, he, hl⟩
    exact ⟨_, ⟨c, he, rfl⟩, ((le_dynamicLevi_iff _).mp hl).2⟩
  · rintro ⟨Q, ⟨c, rfl, rfl⟩, hq⟩
    exact ⟨c, rfl, (le_dynamicLevi_iff _).mpr ⟨hp, hq⟩⟩

/-- The conjugator can be any point of P in K. -/
theorem hasRelativeLeviContaining_of_conj (c : Cocharacter R K.carrier)
    {g : Points (Spec[R] A) (baseSpec R)} (hg : g ∈ K.pointsSubgroup (baseSpec R))
    (hp : g ∈ dynamicParabolic R A (K.cocharacter R c))
    (hl : ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi R A (K.cocharacter R c)) :
    HasRelativeLeviContaining R A K (dynamicParabolic R A (K.cocharacter R c)) H := by
  obtain ⟨y, rfl⟩ := hg
  refine ⟨Cocharacter.conj R ((baseSpecIsoUnit R).inv ≫ y) c, ?_, ?_⟩
  · rw [cocharacter_conj_point]
    exact (dynamicParabolic_conj_of_mem R A _ hp).symm
  · rw [cocharacter_conj_point]
    exact fun x hx => (mem_dynamicLevi_conj_iff R A _ _ x).mpr (hl x hx)

/-- On a conjugated Levi, the limit is conjugation back by the
unipotent element. -/
theorem limitMap_eq_conj_of_mem_conj_levi (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) {u : Points (Spec[R] A) (baseSpec R)}
    (hu : u ∈ dynamicUnipotent R A c)
    (hx : u⁻¹ * x.val * u ∈ dynamicLevi R A c) :
    limitMap R A c x = u⁻¹ * x.val * u := by
  obtain ⟨hp, h1⟩ := (mem_dynamicUnipotent_iff R A c u).mp hu
  let v : dynamicParabolic R A c := ⟨u, hp⟩
  have hv : limitMap R A c v = 1 := h1
  have he := limitMap_eq_self_of_mem_dynamicLevi c (v⁻¹ * x * v) hx
  rw [map_mul, map_mul, map_inv, hv, inv_one, one_mul, mul_one] at he
  exact he

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Limits stay in a closed subgroup scheme containing the entire orbit.
Neither the ambient group nor the subgroup has to be reductive. -/
theorem limitMap_mem_pointsSubgroup_of_conj (c : Cocharacter k (Spec[k] A))
    (x : dynamicParabolic k A c)
    (h : ∀ t : kˣ, let a := Spec.mapMulEquiv (cocharEval (k := k) c t)
      a * x.val * a⁻¹ ∈ K.pointsSubgroup (baseSpec k)) :
    limitMap k A c x ∈ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨I, hI, h₁, h₂⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv K
  obtain ⟨g, hg⟩ := x
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  obtain ⟨z, hz, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c y
    ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp hg)
  rw [he]
  refine ClosedSubgroupScheme.pointsSubgroup_mono h₂ _
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I z).mpr
      (BMR.killsIdeal_limit_of_conj c I hz fun t => ?_))
  rw [← mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal]
  change Spec.mapMulEquiv _ ∈ _
  rw [map_mul, map_mul, map_inv]
  exact ClosedSubgroupScheme.pointsSubgroup_mono h₁ _ (h t)

theorem limitMap_mem_pointsSubgroup_of_mem (c : Cocharacter k (Spec[k] A))
    (x : dynamicParabolic k A c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ K.pointsSubgroup (baseSpec k))
    (hx : x.val ∈ K.pointsSubgroup (baseSpec k)) :
    limitMap k A c x ∈ K.pointsSubgroup (baseSpec k) :=
  limitMap_mem_pointsSubgroup_of_conj c x fun t => mul_mem (mul_mem (hc t) hx) (inv_mem (hc t))

/-- Retraction onto L(c) preserves any subgroup that contains U(c). -/
theorem limitMap_mem_of_unipotent_le {R : Type u} [CommRing R] {B : Type u} [CommRing B]
    [HopfAlgebra R B] (c : Cocharacter R (Spec[R] B)) (x : dynamicParabolic R B c)
    {D : Subgroup (Points (Spec[R] B) (baseSpec R))} (hD : dynamicUnipotent R B c ≤ D)
    (hx : x.val ∈ D) : limitMap R B c x ∈ D := by
  have ht := D.mul_mem hx (D.inv_mem (hD (inv_limitMap_mul_mem_dynamicUnipotent c x)))
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using ht

/-- Commuting cocharacters give a limit retraction preserving the second Levi. -/
theorem limitMap_mem_levi_of_commute {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (x : dynamicParabolic k A c) (hx : x.val ∈ dynamicLevi k A d) :
    limitMap k A c x ∈ dynamicLevi k A d := by
  rw [← dynamicLeviScheme_pointsSubgroup] at hx ⊢
  refine limitMap_mem_pointsSubgroup_of_mem c x (fun t => ?_) hx
  rw [dynamicLeviScheme_pointsSubgroup, ← killsIdeal_levi_iff_mem]
  exact (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd.levi_symm t

/-- On H, an allowed Levi witness realises the limit along any other
representative of its parabolic by one conjugation inside K. -/
theorem HasRelativeLeviContaining.exists_conjugator (hG : IsReductive k (Spec[k] A))
    {c : Cocharacter k K.carrier}
    (h : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H) :
    ∃ u ∈ K.pointsSubgroup (baseSpec k), u ∈ dynamicUnipotent k A (K.cocharacter k c) ∧
      ∀ x ∈ H, u⁻¹ * x * u ∈ dynamicLevi k A (K.cocharacter k c) := by
  obtain ⟨d, he, hl⟩ := h
  obtain ⟨u, hu, hL⟩ := leviConjugacy_of_isReductive hG K c d he
  refine ⟨u ≫ K.incl, ⟨u, rfl⟩, hu, fun x hx => ?_⟩
  rw [← mem_dynamicLevi_conj_iff, hL]
  exact hl hx

/-- Combine two conjugators by projecting the second into the first Levi.
The hypotheses on unipotent subgroups ensure both conjugators are in both
parabolics. No reductivity assumption on K occurs. -/
theorem exists_simultaneous_levi_conjugator (hG : IsReductive k (Spec[k] A))
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hcd : dynamicUnipotent k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d))
    (hdc : dynamicUnipotent k A (K.cocharacter k d) ≤ dynamicParabolic k A (K.cocharacter k c))
    (hP : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H)
    (hQ : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k d)) H) :
    ∃ g ∈ K.pointsSubgroup (baseSpec k),
      g ∈ dynamicParabolic k A (K.cocharacter k c) ⊓ dynamicParabolic k A (K.cocharacter k d) ∧
      ∀ x ∈ H, g⁻¹ * x * g ∈ dynamicLevi k A (K.cocharacter k c) ⊓
        dynamicLevi k A (K.cocharacter k d) := by
  obtain ⟨u, huK, hu, huL⟩ := hP.exists_conjugator hG
  obtain ⟨v, hvK, hv, hvL⟩ := hQ.exists_conjugator hG
  let V : dynamicParabolic k A (K.cocharacter k c) := ⟨v, hdc hv⟩
  let l := limitMap k A (K.cocharacter k c) V
  have hl : l ∈ dynamicLevi k A (K.cocharacter k c) := limitMap_mem_dynamicLevi k A _ V
  have hlK : l ∈ K.pointsSubgroup (baseSpec k) :=
    limitMap_mem_pointsSubgroup_of_mem _ V (mapMulEquiv_cocharEval_mem K c) hvK
  have hlQ : l ∈ dynamicParabolic k A (K.cocharacter k d) :=
    limitMap_mem_of_unipotent_le _ V hcd (dynamicUnipotent_le_dynamicParabolic k A _ hv)
  refine ⟨u * l, mul_mem huK hlK, ⟨mul_mem (dynamicUnipotent_le_dynamicParabolic k A _ hu)
    (dynamicLevi_le_dynamicParabolic k A _ hl), mul_mem (hcd hu) hlQ⟩, fun x hx => ?_⟩
  let X : dynamicParabolic k A (K.cocharacter k c) := ⟨x, hP.le hx⟩
  have he : limitMap k A (K.cocharacter k c) (V⁻¹ * X * V) = (u * l)⁻¹ * x * (u * l) := by
    rw [map_mul, map_mul, map_inv, limitMap_eq_conj_of_mem_conj_levi _ X hu (huL x hx)]
    change l⁻¹ * (u⁻¹ * x * u) * l = _
    group
  rw [← he]
  exact ⟨limitMap_mem_dynamicLevi k A _ _, limitMap_mem_levi_of_commute hd _ (hvL x hx)⟩

/-- Two allowed Levi witnesses can be combined if the two parabolics
have a common allowed lower bound. The lower bound need not contain H. -/
theorem HasRelativeLeviContaining.inf_of_le (hG : IsReductive k (Spec[k] A))
    (hQ : HasRelativeLeviContaining k A K Q H) (hS : HasRelativeLeviContaining k A K S H)
    (hP : IsRelativeRParabolic k A K P) (hp : P ≤ Q) (hs : P ≤ S) :
    HasRelativeLeviContaining k A K (Q ⊓ S) H := by
  have := finiteType_of_isReductive hG
  obtain ⟨a, rfl⟩ := hP
  obtain ⟨c, rfl, hc⟩ := hQ.isRelativeRParabolic.exists_cocharacter_in_levi_of_le hp
  obtain ⟨d, rfl, hd⟩ := hS.isRelativeRParabolic.exists_cocharacter_in_levi_of_le hs
  have hcd := cocharFactorsThrough_dynamicLevi_of_le
    (dynamicLevi_le_of_dynamicParabolic_le hG hc hp) hd
  have hu := (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hp).trans hs
  have hv := (BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hs).trans hp
  obtain ⟨g, hg, hmem, hgL⟩ := exists_simultaneous_levi_conjugator hG c d hcd hu hv hQ hS
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, -, he, hel⟩ := hm m le_rfl
  rw [← dynamicParabolic_inf_of_unipotent_le _ hu] at he
  rw [← he] at hmem ⊢
  exact hasRelativeLeviContaining_of_conj e hg hmem (by rw [hel]; exact hgL)

/-- The family of parabolics admitting an allowed Levi containing H is
closed under arbitrary intersections with an allowed common lower bound. -/
theorem HasRelativeLeviContaining.sInf_of_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P)
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ Q ∈ D, HasRelativeLeviContaining k A K Q H ∧ P ≤ Q) :
    HasRelativeLeviContaining k A K (sInf D) H := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  refine sInf_induction_of_isRParabolic (k := k) (fun Q h => (hD Q h).1.isRelativeRParabolic.isRParabolic)
    (fun S => HasRelativeLeviContaining k A K S H) top_hasRelativeLeviContaining
    fun Q hQ S hS ih => ?_
  exact (hD Q hQ).1.inf_of_le hG ih hP (hD Q hQ).2
    ((le_sInf fun _ h => (hD _ h).2).trans hS)

/-- A reconstructed P admits an allowed Levi containing H as soon as
each of its maximal proper overgroups does. -/
theorem IsRelativeRParabolic'.hasRelativeLeviContaining_of_maximal
    (hG : IsReductive k (Spec[k] A)) (hP : IsRelativeRParabolic' k A K P)
    (h : ∀ Q ∈ maximalRelativeOvergroups k A K P, HasRelativeLeviContaining k A K Q H) :
    HasRelativeLeviContaining k A K P H := by
  rw [hP.2]
  exact HasRelativeLeviContaining.sInf_of_le hG hP.1 fun Q hQ => ⟨h Q hQ, hQ.2⟩

/-- Theorem 1.4 with signed partners. Only G must be reductive.
The partner stays in the same family by the two clauses of Lemma 2.7. -/
theorem maximal_partner_iff_reconstructed_partner (hG : IsReductive k (Spec[k] A)) :
    (∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
      ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
    (∀ P, IsRelativeRParabolic' k A K P → H ≤ P →
      ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) := by
  refine ⟨fun h P hP hp => ?_, fun h P hP => h P hP.isRelativeRParabolic'⟩
  apply (hasRelativeLeviContaining_iff_exists_partner hp).mp
  apply hP.hasRelativeLeviContaining_of_maximal hG
  rintro Q ⟨hQ, hle⟩
  exact (hasRelativeLeviContaining_iff_exists_partner (hp.trans hle)).mpr
    (h Q hQ (hp.trans hle))

/-- Theorem 1.4 of On relative complete reducibility, with the literal
ambient R-Levi test. A witness may change when passing to signed partners.
Both groups may be disconnected, and H is an arbitrary subgroup of G(k). -/
theorem maximal_test_iff_reconstructed_test
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k) :
    (∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
      ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q)) ↔
    (∀ P, IsRelativeRParabolic' k A K P → H ≤ P →
      ∃ Q, IsRelativeRParabolic' k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q)) := by
  refine ⟨fun h P hP hp => ?_, maximal_test_of_reconstructed_test hG hK⟩
  apply (hP.exists_partner_iff hG hK hp).mp
  exact (maximal_partner_iff_reconstructed_partner hG).mp
    (fun Q hQ hq => (hQ.exists_partner_iff hG hK hq).mpr (h Q hQ hq)) P hP hp

/-- For the maximal test at a fixed H, reconstruction only needs to hold
on the allowed parabolics containing H. The signed version requires no
reductivity of K. -/
theorem isRelativelyGCompletelyReducible_iff_maximal_partner_of_reconstructed
    (hG : IsReductive k (Spec[k] A))
    (hrec : ∀ P, IsRelativeRParabolic k A K P → H ≤ P → IsRelativeRParabolic' k A K P) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q := by
  rw [isRelativelyGCompletelyReducible_iff_exists_partner,
    maximal_partner_iff_reconstructed_partner hG]
  exact ⟨fun h P hP => h P hP.1, fun h P hP hp => h P (hrec P hP hp) hp⟩

/-- Theorem 1.2(i) ↔ (ii) under the local reconstruction hypothesis.
The connected case follows in RelativeReconstruction by applying
Lemma 2.2 to every allowed parabolic. -/
theorem isRelativelyGCompletelyReducible_iff_maximal_test_of_reconstructed
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hrec : ∀ P, IsRelativeRParabolic k A K P → H ≤ P → IsRelativeRParabolic' k A K P) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
        ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  rw [isRelativelyGCompletelyReducible_iff_maximal_partner_of_reconstructed hG hrec]
  exact forall_congr' fun _ => forall_congr' fun hP =>
    forall_congr' fun hp => hP.exists_partner_iff hG hK hp

end AlgebraicGeometry.GroupScheme
