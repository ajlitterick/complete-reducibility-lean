import Papers.OnRelativeCompleteReducibility.Opposition.Overgroups
import Papers.OnRelativeCompleteReducibility.Parabolics.Centralizer

/-!
# Intersections of relative overgroups

The allowed overgroups of any one allowed parabolic are closed under arbitrary
intersections. The upper intervals of a signed pair are order isomorphic, with
corresponding members again signed partners. This transports reconstruction
by maximal overgroups, completing the common-Levi form of Lemma 2.7 of
Attenborough–Bate–Gruchot–Litterick–Röhrle.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The intersection with a subgroup containing the unipotent factor
can be computed inside the Levi. -/
theorem dynamicParabolic_inf_of_unipotent_le
    {R : Type u} [CommRing R] {B : Type u} [CommRing B] [HopfAlgebra R B]
    (c : Cocharacter R (Spec[R] B)) {H : Subgroup (Points (Spec[R] B) (baseSpec R))}
    (hu : dynamicUnipotent R B c ≤ H) :
    dynamicParabolic R B c ⊓ H = (H ⊓ dynamicLevi R B c) ⊔ dynamicUnipotent R B c := by
  refine le_antisymm ?_ (sup_le
    (le_inf (inf_le_right.trans (dynamicLevi_le_dynamicParabolic R B c)) inf_le_left)
    (le_inf (dynamicUnipotent_le_dynamicParabolic R B c) hu))
  rintro g ⟨hp, hh⟩
  obtain ⟨⟨l, v⟩, he, -⟩ := dynamicParabolic_decomp R B c hp
  change g = l.val * v.val at he
  have hl : l.val ∈ H := by
    rw [eq_mul_inv_iff_mul_eq.mpr he.symm]
    exact H.mul_mem hh (H.inv_mem (hu v.property))
  rw [he]
  exact mul_mem (Subgroup.mem_sup_left ⟨hl, l.property⟩) (Subgroup.mem_sup_right v.property)

/-- A relative version of BMR Lemma 6.2(i). For all sufficiently large
m, a cocharacter of K realises the sum m·c + d in G, with its parabolic
and Levi computed in G. This also works when K is nonreductive. -/
theorem exists_relative_cocharacter_nsmul_add [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ e : Cocharacter k K.carrier,
      (∀ t : kˣ, cocharEval (k := k) (K.cocharacter k e) t =
        cocharEval (k := k) (K.cocharacter k c) t ^ m * cocharEval (k := k) (K.cocharacter k d) t) ∧
      dynamicParabolic k A (K.cocharacter k e) =
        (dynamicParabolic k A (K.cocharacter k d) ⊓ dynamicLevi k A (K.cocharacter k c)) ⊔
          dynamicUnipotent k A (K.cocharacter k c) ∧
      dynamicLevi k A (K.cocharacter k e) =
        dynamicLevi k A (K.cocharacter k c) ⊓ dynamicLevi k A (K.cocharacter k d) := by
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_dynamicLeviIdeal_iff_commute] at hd
  obtain ⟨T, hT, c', d', -, -, m₀, hm⟩ := BMR.exists_dynamicParabolic_nsmul_add_eq_of_commute
    (K.cocharacter k c) (K.cocharacter k d) (fun s t => hd t s)
  refine ⟨m₀, fun m h => ?_⟩
  obtain ⟨he, hp, hl, -⟩ := hm m h
  obtain ⟨e, hE⟩ := K.exists_cocharacter_of_eval_mem (T.cocharacter k (m • c' + d')) (fun t => by
    rw [he, map_mul, map_pow]
    exact mul_mem (pow_mem (mapMulEquiv_cocharEval_mem K c t) m) (mapMulEquiv_cocharEval_mem K d t))
  refine ⟨e, ?_⟩
  rw [hE]
  exact ⟨he, hp, hl⟩

/-- A two-term intersection realised by m·c + d for sufficiently large m.
It suffices that the cocharacters commute and U(c) ≤ P(d). -/
theorem isRelativeRParabolic_inf_of_unipotent_le [Algebra.FiniteType k A]
    (c d : Cocharacter k K.carrier)
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hu : dynamicUnipotent k A (K.cocharacter k c) ≤ dynamicParabolic k A (K.cocharacter k d)) :
    IsRelativeRParabolic k A K
      (dynamicParabolic k A (K.cocharacter k c) ⊓ dynamicParabolic k A (K.cocharacter k d)) := by
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hd
  obtain ⟨e, -, hp, -⟩ := hm m le_rfl
  exact ⟨e, by rw [hp, dynamicParabolic_inf_of_unipotent_le _ hu]⟩

/-- If P ∩ Q is reductive on points, it is realised as an ambient Levi
by some cocharacter from K, with no reductivity assumption on G.
Its parabolic need not be either member of the pair. -/
theorem IsRelativeRParabolic.exists_levi_of_reductive_inf [Algebra.FiniteType k A]
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hK : K.IsReductive k) {M : ClosedSubgroupScheme (Spec[k] A)} (hM : M.IsReductive k)
    (he : P ⊓ Q = M.pointsSubgroup (baseSpec k)) :
    ∃ e : Cocharacter k K.carrier, P ⊓ Q = dynamicLevi k A (K.cocharacter k e) := by
  obtain ⟨c, hpc, hc⟩ := hP.exists_cocharacter_mem hQ hK
  obtain ⟨d, hqd, hd⟩ := hQ.exists_cocharacter_mem hP hK
  subst P Q
  have hl := dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf _ hc hM he
  have hr := dynamicParabolic_inf_le_dynamicLevi_of_reductive_inf _ hd hM ((inf_comm _ _).trans he)
  have hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d) := by
    refine (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t => ?_
    rw [killsIdeal_levi_iff_mem]
    exact hl ⟨hd t, (killsIdeal_parabolic_iff_mem _ _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (cocharFactorsThrough_dynamicParabolicIdeal _) t)⟩
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨e, -, -, he'⟩ := hm m le_rfl
  refine ⟨e, ?_⟩
  rw [he']
  exact le_antisymm (le_inf hl ((inf_comm _ _).le.trans hr))
    (inf_le_inf (dynamicLevi_le_dynamicParabolic k A _) (dynamicLevi_le_dynamicParabolic k A _))

/-- For two parabolics in a reductive group, having reductive
intersection on points is equivalent to having an ambient Levi intersection. -/
theorem IsRParabolic.isRLevi_inf_iff_exists_reductive
    (hG : IsReductive k (Spec[k] A)) (hP : IsRParabolic k A P) (hQ : IsRParabolic k A Q) :
    IsRLevi k A (P ⊓ Q) ↔ ∃ M : ClosedSubgroupScheme (Spec[k] A),
      M.IsReductive k ∧ P ⊓ Q = M.pointsSubgroup (baseSpec k) := by
  have := finiteType_of_isReductive hG
  refine ⟨fun h => h.exists_reductive_points hG, ?_⟩
  rintro ⟨M, hM, he⟩
  obtain ⟨e, hl⟩ := (isRelativeRParabolic_top_iff.mpr hP).exists_levi_of_reductive_inf
    (isRelativeRParabolic_top_iff.mpr hQ) hG hM he
  exact ⟨_, hl⟩

/-- The ambient Levi can be obtained from K. This does not prescribe
the corresponding parabolic. -/
theorem IsRelativeRParabolic.isRLevi_inf_iff_exists_cocharacter
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q) :
    IsRLevi k A (P ⊓ Q) ↔ ∃ e : Cocharacter k K.carrier,
      P ⊓ Q = dynamicLevi k A (K.cocharacter k e) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h
    obtain ⟨M, hM, he⟩ := h.exists_reductive_points hG
    exact hP.exists_levi_of_reductive_inf hQ hK hM he
  · rintro ⟨e, he⟩
    exact ⟨_, he⟩

omit [IsAlgClosed k] in
/-- Factorisation of a cocharacter is monotone for inclusions of Levi point groups. -/
theorem cocharFactorsThrough_dynamicLevi_of_le [Infinite k]
    {c d : Cocharacter k (Spec[k] A)} (h : dynamicLevi k A c ≤ dynamicLevi k A d)
    {e : Cocharacter k (Spec[k] A)} (he : CocharFactorsThrough (dynamicLeviIdeal k A c) e) :
    CocharFactorsThrough (dynamicLeviIdeal k A d) e := by
  rw [cocharFactorsThrough_iff_eval_of_infinite] at he ⊢
  exact fun t => (killsIdeal_levi_iff_mem _ _).mpr (h ((killsIdeal_levi_iff_mem _ _).mp (he t)))

/-- Binary intersections in the interval above any given member of P_K. -/
theorem IsRelativeRParabolic.inf_of_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hS : IsRelativeRParabolic k A K S) (hp : P ≤ Q) (hs : P ≤ S) :
    IsRelativeRParabolic k A K (Q ⊓ S) := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl⟩ := hP
  obtain ⟨d, rfl, hd⟩ := hQ.exists_cocharacter_in_levi_of_le hp
  obtain ⟨e, rfl, he⟩ := hS.exists_cocharacter_in_levi_of_le hs
  exact isRelativeRParabolic_inf_of_unipotent_le d e
    (cocharFactorsThrough_dynamicLevi_of_le (dynamicLevi_le_of_dynamicParabolic_le hG hd hp) he)
    ((BMR.dynamicUnipotent_le_of_dynamicParabolic_le hG _ _ hp).trans hs)

omit [IsAlgClosed k] in
/-- In a Noetherian coordinate ring the sum of any family of ideals is
already the sum over a finite subfamily. Hence intersections of closed
point subgroups reduce to finite intersections, even over a nonclosed field. -/
theorem exists_finset_iInf_eq_of_killsIdeal [IsNoetherianRing A]
    {β : Type v} (F : β → Subgroup (Points (Spec[k] A) (baseSpec k)))
    (hF : ∀ i, ∃ I : Ideal A, ∀ g : WithConv (A →ₐ[k] k),
      Spec.mapMulEquiv g ∈ F i ↔ KillsIdeal k A I g) :
    ∃ s : Finset β, (⨅ i, F i) = s.inf F := by
  choose I hI using hF
  have hfg : (⨆ i, I i).FG := isNoetherian_def.mp (inferInstance : _root_.IsNoetherian A A) _
  obtain ⟨s, hs⟩ := ((Submodule.fg_iff_compact _).mp hfg).exists_finset_of_le_iSup I le_rfl
  refine ⟨s, ?_⟩
  rw [Finset.inf_eq_iInf]
  refine le_antisymm (le_iInf fun i => le_iInf fun _ => iInf_le F i) ?_
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  have hg : (⨆ i, I i) ≤ RingHom.ker g.ofConv.toRingHom := by
    refine hs.trans (iSup_le fun i => iSup_le fun hi => ?_)
    exact fun a ha => (hI i g).mp (Subgroup.mem_iInf.mp (Subgroup.mem_iInf.mp hx i) hi) a ha
  exact Subgroup.mem_iInf.mpr fun i => (hI i g).mpr fun a ha => hg ((le_iSup I i) ha)

omit [IsAlgClosed k] in
/-- To prove a property of the intersection of a family of R-parabolics,
start at the whole group and intersect one member at a time. At every
stage the intersection so far still contains the final intersection. -/
theorem sInf_induction_of_isRParabolic [IsNoetherianRing A]
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ Q ∈ D, IsRParabolic k A Q)
    (F : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop) (ht : F ⊤)
    (step : ∀ Q ∈ D, ∀ S, sInf D ≤ S → F S → F (Q ⊓ S)) : F (sInf D) := by
  classical
  let f : D → Subgroup (Points (Spec[k] A) (baseSpec k)) := Subtype.val
  obtain ⟨s, hs⟩ := exists_finset_iInf_eq_of_killsIdeal f (fun i => by
    obtain ⟨c, he⟩ := hD _ i.property
    exact ⟨dynamicParabolicIdeal k A c, fun g => by
      change Spec.mapMulEquiv g ∈ i.val ↔ _
      rw [he, killsIdeal_parabolic_iff_mem]⟩)
  have he : sInf D = ⨅ i, f i := by
    ext x
    rw [Subgroup.mem_sInf, Subgroup.mem_iInf]
    exact ⟨fun h i => h _ i.property, fun h Q hQ => h ⟨Q, hQ⟩⟩
  rw [he, hs]
  clear hs
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty]; exact ht
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact step _ i.property _ (Finset.le_inf fun j _ => sInf_le j.property) ih

/-- All intersections of allowed overgroups of P are allowed, for any
closed K. In particular, no connectedness of G is needed. -/
theorem IsRelativeRParabolic.sInf_of_le (hG : IsReductive k (Spec[k] A))
    (hP : IsRelativeRParabolic k A K P)
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ Q ∈ D, IsRelativeRParabolic k A K Q ∧ P ≤ Q) :
    IsRelativeRParabolic k A K (sInf D) := by
  have := finiteType_of_isReductive hG
  have := Algebra.FiniteType.isNoetherianRing k A
  refine sInf_induction_of_isRParabolic (k := k) (fun Q h => (hD Q h).1.isRParabolic)
    _ top_isRelativeRParabolic fun Q hQ S hS ih => ?_
  exact hP.inf_of_le hG (hD Q hQ).1 ih (hD Q hQ).2
    ((le_sInf fun _ h => (hD _ h).2).trans hS)

/-- A relation total on both sides and preserving and reflecting order
is the graph of an order isomorphism. -/
theorem exists_orderIso_of_rel {X : Type*} {Y : Type*} [PartialOrder X] [PartialOrder Y]
    (r : X → Y → Prop) (hX : ∀ x, ∃ y, r x y) (hY : ∀ y, ∃ x, r x y)
    (h : ∀ {x y x' y'}, r x y → r x' y' → (y ≤ y' ↔ x ≤ x')) :
    ∃ e : X ≃o Y, ∀ x, r x (e x) := by
  choose f hf using hX
  let e := OrderEmbedding.ofMapLEIff f fun x x' => h (hf x) (hf x')
  have hs : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := hY y
    exact ⟨x, le_antisymm ((h (hf x) hx).mpr le_rfl) ((h hx (hf x)).mpr le_rfl)⟩
  exact ⟨OrderIso.ofSurjective e hs, hf⟩

/-- The upper interval of an allowed parabolic, including the whole group. -/
abbrev RelativeOvergroups (R : Type u) [CommRing R] (B : Type u) [CommRing B] [HopfAlgebra R B]
    (D : ClosedSubgroupScheme (Spec[R] B)) (U : Subgroup (Points (Spec[R] B) (baseSpec R))) :=
  {V : Subgroup (Points (Spec[R] B) (baseSpec R)) // IsRelativeRParabolic R B D V ∧ U ≤ V}

/-- The upper intervals of a signed pair are order isomorphic. Every
corresponding pair of overgroups is itself a signed pair. -/
theorem IsRelativeParabolicPartner.exists_orderIso (hG : IsReductive k (Spec[k] A))
    (hPQ : IsRelativeParabolicPartner k A K P Q) :
    ∃ f : RelativeOvergroups k A K P ≃o RelativeOvergroups k A K Q,
      ∀ S, IsRelativeParabolicPartner k A K S.val (f S).val := by
  have := finiteType_of_isReductive hG
  obtain ⟨c, rfl, rfl⟩ := hPQ
  let X := RelativeOvergroups k A K (dynamicParabolic k A (K.cocharacter k c))
  let Y := RelativeOvergroups k A K (dynamicParabolic k A (K.cocharacter k c).neg)
  let r : X → Y → Prop := fun S T =>
    ∃ d : Cocharacter k K.carrier, S.val = dynamicParabolic k A (K.cocharacter k d) ∧
      T.val = dynamicParabolic k A (K.cocharacter k d).neg ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d)
  have hl : ∀ S, ∃ T, r S T := by
    intro S
    obtain ⟨d, he, hd⟩ := S.property.1.exists_cocharacter_in_levi_of_le S.property.2
    have h : IsRelativeParabolicPartner k A K S.val
        (dynamicParabolic k A (K.cocharacter k d).neg) := ⟨d, he, rfl⟩
    exact ⟨⟨_, h.right, dynamicParabolic_neg_le hG hd (S.property.2.trans he.le)⟩,
      d, he, rfl, hd⟩
  have hr : ∀ T, ∃ S, r S T := by
    intro T
    have hle : dynamicParabolic k A (K.cocharacter k c.neg) ≤ T.val := by
      rw [K.cocharacter_neg]
      exact T.property.2
    obtain ⟨d, he, hd⟩ := T.property.1.exists_cocharacter_in_levi_of_le hle
    have hn := dynamicParabolic_neg_le hG hd (hle.trans he.le)
    rw [K.cocharacter_neg, Cocharacter.neg_involutive k _] at hn
    rw [K.cocharacter_neg, dynamicLeviIdeal_neg] at hd
    refine ⟨⟨_, ⟨d.neg, rfl⟩, ?_⟩, d.neg, rfl, ?_, ?_⟩
    · rwa [K.cocharacter_neg]
    · rwa [K.cocharacter_neg, Cocharacter.neg_involutive k _]
    · rw [K.cocharacter_neg]
      exact CocharFactorsThrough.neg _ hd
  have h : ∀ {S T S' T'}, r S T → r S' T' → (T ≤ T' ↔ S ≤ S') := by
    rintro S T S' T' ⟨d, he, ht, hd⟩ ⟨e, he', ht', hd'⟩
    have hL := dynamicLevi_le_of_dynamicParabolic_le hG hd (S.property.2.trans he.le)
    change T.val ≤ T'.val ↔ S.val ≤ S'.val
    rw [he, ht, he', ht']
    exact dynamicParabolic_neg_le_iff hG (cocharFactorsThrough_dynamicLevi_of_le hL hd')
  obtain ⟨f, hf⟩ := exists_orderIso_of_rel r hl hr h
  refine ⟨f, fun S => ?_⟩
  obtain ⟨d, he, ht, -⟩ := hf S
  exact ⟨d, he, ht⟩

/-- Lemma 2.7 for the reconstructed family. The intersection of maximal
overgroups is allowed, so reconstruction can be checked inside the upper
interval and transported across the order isomorphism. -/
theorem IsRelativeParabolicPartner.isReconstructed (hG : IsReductive k (Spec[k] A))
    (hPQ : IsRelativeParabolicPartner k A K P Q) (hP : IsRelativeRParabolic' k A K P) :
    IsRelativeRParabolic' k A K Q := by
  obtain ⟨f, hf⟩ := hPQ.exists_orderIso hG
  let T : RelativeOvergroups k A K Q :=
    ⟨sInf (maximalRelativeOvergroups k A K Q), hPQ.right.sInf_of_le hG
      (fun _ h => ⟨h.1.isRelativeRParabolic, h.2⟩), le_sInf_maximalRelativeOvergroups⟩
  have h : (f.symm T).val ≤ P := by
    apply hP.le_iff.mpr
    rintro S ⟨hS, hp⟩
    let U : RelativeOvergroups k A K P := ⟨S, hS.isRelativeRParabolic, hp⟩
    change f.symm T ≤ U
    apply f.le_iff_le.mp
    rw [f.apply_symm_apply]
    exact sInf_le (s := maximalRelativeOvergroups k A K Q)
      (show (f U).val ∈ _ from ⟨(hf U).isMaximal hG hS, (f U).property.2⟩)
  let q : RelativeOvergroups k A K Q := ⟨Q, hPQ.right, le_rfl⟩
  have ht : T ≤ q := f.symm.le_iff_le.mp (h.trans (f.symm q).property.2)
  exact ⟨hPQ.right, le_antisymm T.property.2 ht⟩

/-- Both clauses of Lemma 2.7 with opposition read as a common Levi
of the given parabolics. -/
theorem relative_families_iff_of_common_levi (hG : IsReductive k (Spec[k] A))
    (hK : K.IsReductive k) (hP : IsRelativeRParabolic k A K P) (hQ : IsRelativeRParabolic k A K Q)
    (hl : IsRLeviOf k A (P ⊓ Q) P) (hr : IsRLeviOf k A (P ⊓ Q) Q) :
    (IsMaximalRelativeRParabolic k A K P ↔ IsMaximalRelativeRParabolic k A K Q) ∧
    (IsRelativeRParabolic' k A K P ↔ IsRelativeRParabolic' k A K Q) := by
  have h := (isRelativeParabolicPartner_iff_common_levi hG hK hP hQ).mpr ⟨hl, hr⟩
  exact ⟨⟨h.isMaximal hG, h.symm.isMaximal hG⟩,
    ⟨h.isReconstructed hG, h.symm.isReconstructed hG⟩⟩

variable {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- For any subfamily containing all partners of P, the existential test
using an ambient Levi in that subfamily is equivalent to the unrestricted
signed test at P. This implication allows changing the second parabolic. -/
theorem IsRelativeRParabolic.exists_partner_iff_exists_in_family
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic k A K P) (hp : H ≤ P)
    {D : Subgroup (Points (Spec[k] A) (baseSpec k)) → Prop}
    (allowed : ∀ Q, D Q → IsRelativeRParabolic k A K Q)
    (stable : ∀ Q, IsRelativeParabolicPartner k A K P Q → D Q) :
    (∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
      ∃ Q, D Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  have := finiteType_of_isReductive hG
  constructor
  · rintro ⟨Q, hQ, hq⟩
    exact ⟨Q, stable Q hQ, hq, hQ.isRLevi⟩
  · rintro ⟨Q, hQ, hq, hL⟩
    obtain ⟨M, hM, he⟩ := hL.exists_reductive_points hG
    obtain ⟨T, hT, hle⟩ := hP.exists_partner_of_reductive_inf (allowed Q hQ) hK hM he
    exact ⟨T, hT, (le_inf hp hq).trans (hle.trans inf_le_right)⟩

theorem IsMaximalRelativeRParabolic.exists_partner_iff
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsMaximalRelativeRParabolic k A K P) (hp : H ≤ P) :
    (∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
      ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) :=
  hP.isRelativeRParabolic.exists_partner_iff_exists_in_family hG hK hp
    (fun _ h => h.isRelativeRParabolic) (fun _ h => h.isMaximal hG hP)

theorem IsRelativeRParabolic'.exists_partner_iff
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (hP : IsRelativeRParabolic' k A K P) (hp : H ≤ P) :
    (∃ Q, IsRelativeParabolicPartner k A K P Q ∧ H ≤ Q) ↔
      ∃ Q, IsRelativeRParabolic' k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) :=
  hP.1.exists_partner_iff_exists_in_family hG hK hp
    (fun _ h => h.1) (fun _ h => h.isReconstructed hG hP)

/-- The direction from reconstructed to maximal in Theorem 1.4, including
the literal ambient Levi reading of opposition. -/
theorem maximal_test_of_reconstructed_test
    (hG : IsReductive k (Spec[k] A)) (hK : K.IsReductive k)
    (h : ∀ P, IsRelativeRParabolic' k A K P → H ≤ P →
      ∃ Q, IsRelativeRParabolic' k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q)) :
    ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
      ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  intro P hP hp
  have hP' := hP.isRelativeRParabolic'
  exact (hP.exists_partner_iff hG hK hp).mp
    ((hP'.exists_partner_iff hG hK hp).mpr (h P hP' hp))

/-- The forward maximal test of Theorem 1.2. Neither connectedness of G
nor reductivity of K is required for necessity. -/
theorem IsRelativelyGCompletelyReducible.maximal_test
    (hG : IsReductive k (Spec[k] A)) (h : IsRelativelyGCompletelyReducible k A K H) :
    ∀ P, IsMaximalRelativeRParabolic k A K P → H ≤ P →
      ∃ Q, IsMaximalRelativeRParabolic k A K Q ∧ H ≤ Q ∧ IsRLevi k A (P ⊓ Q) := by
  intro P hP hp
  obtain ⟨Q, hQ, hq⟩ := isRelativelyGCompletelyReducible_iff_exists_partner.mp h P
    hP.isRelativeRParabolic hp
  exact ⟨Q, hQ.isMaximal hG hP, hq, hQ.isRLevi⟩

/-- When two commuting cocharacters of K have image in P, a single
representative of P can be chosen in both of their Levis. The large
positive combination still has image in P. -/
theorem IsRelativeRParabolic.exists_cocharacter_in_two_levis [Algebra.FiniteType k A]
    (hp : IsRelativeRParabolic k A K P) (c d : Cocharacter k K.carrier)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k d))
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k c) t) ∈ P)
    (hd : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k d) t) ∈ P) :
    ∃ e : Cocharacter k K.carrier, P = dynamicParabolic k A (K.cocharacter k e) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k c)) (K.cocharacter k e) ∧
      CocharFactorsThrough (dynamicLeviIdeal k A (K.cocharacter k d)) (K.cocharacter k e) := by
  obtain ⟨m, hm⟩ := exists_relative_cocharacter_nsmul_add c d hcd
  obtain ⟨f, he, -, hl⟩ := hm m le_rfl
  have hf (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) (K.cocharacter k f) t) ∈ P := by
    rw [he, map_mul, map_pow]
    exact mul_mem (pow_mem (hc t) m) (hd t)
  obtain ⟨e, hP, hL⟩ := hp.exists_cocharacter_in_levi_of_mem hf
  exact ⟨e, hP, cocharFactorsThrough_dynamicLevi_of_le (hl.le.trans inf_le_left) hL,
    cocharFactorsThrough_dynamicLevi_of_le (hl.le.trans inf_le_right) hL⟩

end AlgebraicGeometry.GroupScheme
