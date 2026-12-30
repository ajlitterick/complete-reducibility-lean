import Papers.OnRelativeCompleteReducibility.Opposition.LeviMeets
import AlgGroups.Structure.Radical.UnipotentRadicalRelative

/-!
# Relative Levi conjugacy for arbitrary closed acting subgroups

Lemma 2.6 of On relative complete reducibility. Transferring a specified
conjugator only requires one inclusion of relative Levis. For existence,
the dynamic unipotent subgroup in K is always contained in the radical
of the relative parabolic in K. Equality is unnecessary.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}

variable [IsAlgClosed k]

/-- It suffices to check transport on any subgroup of L(c)
containing the image of c. The transporter only has to lie in P(c). -/
theorem conj_dynamicLevi_eq_iff (hG : IsReductive k (Spec[k] A))
    {c d : Cocharacter k (Spec[k] A)}
    (he : dynamicParabolic k A c = dynamicParabolic k A d)
    {g : Points (Spec[k] A) (baseSpec k)} (hg : g ∈ dynamicParabolic k A c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H)
    (hl : H ≤ dynamicLevi k A c) :
    conjSubgroup g (dynamicLevi k A c) = dynamicLevi k A d ↔
      conjSubgroup g H ≤ dynamicLevi k A d := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h x hx
    rw [← h, mem_conjSubgroup_iff]
    exact hl ((mem_conjSubgroup_iff _ _ _).mp hx)
  · intro h
    let e := Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c
    have hcomm : CocharFactorsThrough (dynamicLeviIdeal k A d) e := by
      rw [cocharFactorsThrough_iff_forall_cocharEval]
      intro t
      rw [killsIdeal_levi_iff_mem]
      apply h
      rw [mem_conjSubgroup_iff]
      obtain ⟨p, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
      change (Spec.mapMulEquiv p)⁻¹ * Spec.mapMulEquiv
        (cocharEval (k := k) (cocharConj p c) t) * Spec.mapMulEquiv p ∈ H
      rw [cocharEval_cocharConj, map_mul, map_mul, map_inv]
      simpa only [mul_assoc, inv_mul_cancel_left, inv_mul_cancel, mul_one] using hc t
    have hpe : dynamicParabolic k A e = dynamicParabolic k A d :=
      (dynamicParabolic_conj_of_mem k A c hg).trans he
    rw [← dynamicLevi_eq_of_commute_of_parabolic_eq hG hcomm.levi_symm hpe]
    ext x
    exact (mem_conjSubgroup_iff _ _ _).trans (mem_dynamicLevi_conj_iff k A g c x).symm

/-- Lemma 2.6(i), for any closed K and even g outside K. A one-sided
inclusion on the relative Levi implies equality of ambient Levis. -/
theorem conj_dynamicLevi_eq_of_relative_le (hG : IsReductive k (Spec[k] A))
    (c d : Cocharacter k K.carrier)
    (he : dynamicParabolic k A (K.cocharacter k c) = dynamicParabolic k A (K.cocharacter k d))
    {g : Points (Spec[k] A) (baseSpec k)} (hg : g ∈ dynamicParabolic k A (K.cocharacter k c))
    (h : conjSubgroup g (dynamicLevi k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k)) ≤
      dynamicLevi k A (K.cocharacter k d)) :
    conjSubgroup g (dynamicLevi k A (K.cocharacter k c)) = dynamicLevi k A (K.cocharacter k d) := by
  refine (conj_dynamicLevi_eq_iff hG he hg (fun t => ?_) inf_le_left).mpr h
  exact ⟨(killsIdeal_levi_iff_mem _ _).mp ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
    (cocharFactorsThrough_dynamicLeviIdeal _) t), mapMulEquiv_cocharEval_mem K c t⟩

omit [IsAlgClosed k] in
/-- A closed overgroup of H contains every point of the closure of H. -/
theorem ClosedSubgroupScheme.mem_pointsSubgroup_of_kills_vanishingIdeal
    (h : H ≤ K.pointsSubgroup (baseSpec k)) {g : WithConv (A →ₐ[k] k)}
    (hg : KillsIdeal k A (vanishingIdeal k A
      (H.comap (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) g) :
    Spec.mapMulEquiv g ∈ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨I, _, h₁, h₂⟩ := K.exists_ofHopfIdeal_equiv
  refine ClosedSubgroupScheme.pointsSubgroup_mono h₂ _
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mpr fun a ha => hg a ?_)
  exact (mem_vanishingIdeal_iff k A _ a).mpr fun y hy =>
    (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I y).mp
      (ClosedSubgroupScheme.pointsSubgroup_mono h₁ _ (h hy)) a ha

section Radical

variable [Algebra.FiniteType k A]

/-- If c takes values in H ≤ P(c), then H ∩ U(c) is contained in
the unipotent radical of the reduced closure of H. The ambient group
may be nonreductive and H need not be closed. -/
theorem dynamicUnipotent_inf_le_unipotentRadicalOfPoints (c : Cocharacter k (Spec[k] A))
    (hp : H ≤ dynamicParabolic k A c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ H) :
    dynamicUnipotent k A c ⊓ H ≤ unipotentRadicalOfPoints H := by
  let Γ := H.comap (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom
  let I := vanishingIdeal k A Γ
  have : _root_.IsReduced (A ⧸ I) := isReduced_quotient_vanishingIdeal k A Γ
  have he : CocharFactorsThrough I c :=
    (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t a ha =>
      (mem_vanishingIdeal_iff k A Γ a).mp ha _ (hc t)
  have hI : dynamicParabolicIdeal k A c ≤ I :=
    fun a ha => (mem_vanishingIdeal_iff k A Γ a).mpr fun g hg =>
      (killsIdeal_parabolic_iff_mem c g).mpr (hp hg) a ha
  let d := cocharRestrict I c he
  let U := dynamicUnipotentIdeal k (A ⧸ I) d
  have hdom : IsDomain ((A ⧸ I) ⧸ U) := isDomain_dynamicUnipotent d
  have hN : (ClosedSubgroupScheme.ofHopfIdeal k (A ⧸ I) U).IsNormal := by
    apply isNormal_ofHopfIdeal_of_conj
    intro g x hx
    refine killsIdeal_unipotent_conj d ?_ hx
    rw [show dynamicParabolicIdeal k (A ⧸ I) d = _ from
      (map_mk_dynamicParabolicIdeal I c he).symm, killsIdeal_map_mk_iff]
    exact fun a ha => killsIdeal_kPointsPullHom_mk I g a (hI ha)
  have hU := unipotentRadical_spec (k := k) (A := A ⧸ I) |>.2.2.2
    U hdom hN (isUnipotent_dynamicUnipotent d)
  have hle : unipotentRadicalIdeal k (A ⧸ I) ≤ U :=
    (ClosedSubgroupScheme.ofHopfIdeal_le_ofHopfIdeal_iff U _).mp hU
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [mem_unipotentRadicalOfPoints_iff, mem_unipotentRadicalOf_iff]
  intro a ha
  have hu : Ideal.Quotient.mk I a ∈ U := hle ha
  have hm : a ∈ Ideal.comap (Ideal.Quotient.mk I) U := hu
  rw [show U = _ from (map_mk_dynamicUnipotentIdeal I c he).symm,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hm
  exact (CommutingCocharacters.killsIdeal_sup_iff _ _ _).mpr
    ⟨(killsIdeal_unipotent_iff_mem c g).mpr hx.1,
      fun b hb => (mem_vanishingIdeal_iff k A Γ b).mp hb g hx.2⟩ a hm

/-- A closed overgroup contains the radical of the closure. -/
theorem unipotentRadicalOfPoints_le_of_le_pointsSubgroup
    (h : H ≤ K.pointsSubgroup (baseSpec k)) :
    unipotentRadicalOfPoints H ≤ K.pointsSubgroup (baseSpec k) := by
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  rw [mem_unipotentRadicalOfPoints_iff, mem_unipotentRadicalOf_iff] at hx
  exact ClosedSubgroupScheme.mem_pointsSubgroup_of_kills_vanishingIdeal h
    (fun a ha => hx a (le_unipotentRadicalIdealOf _ ha))

/-- The radical of the parabolic in K lies between its dynamic
unipotent subgroup and the parabolic, with no reductivity assumption. -/
theorem relative_unipotentRadical_bounds (K : ClosedSubgroupScheme (Spec[k] A))
    (c : Cocharacter k K.carrier) :
    let P := dynamicParabolic k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k)
    dynamicUnipotent k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k) ≤
        unipotentRadicalOfPoints P ∧
      unipotentRadicalOfPoints P ≤ P := by
  let d := K.cocharacter k c
  let P := dynamicParabolic k A d ⊓ K.pointsSubgroup (baseSpec k)
  have hc (t : kˣ) : Spec.mapMulEquiv (cocharEval (k := k) d t) ∈ P :=
    ⟨(killsIdeal_parabolic_iff_mem d _).mp
      ((cocharFactorsThrough_iff_forall_cocharEval _ _).mp
        (cocharFactorsThrough_dynamicParabolicIdeal d) t), mapMulEquiv_cocharEval_mem K c t⟩
  refine ⟨le_trans ?_ (dynamicUnipotent_inf_le_unipotentRadicalOfPoints d inf_le_left hc),
    le_inf ?_ (unipotentRadicalOfPoints_le_of_le_pointsSubgroup inf_le_right)⟩
  · exact le_inf inf_le_left (inf_le_inf (dynamicUnipotent_le_dynamicParabolic _ _ _) le_rfl)
  · change unipotentRadicalOfPoints P ≤ dynamicParabolic k A d
    rw [← dynamicParabolicScheme_pointsSubgroup]
    apply unipotentRadicalOfPoints_le_of_le_pointsSubgroup
    rw [dynamicParabolicScheme_pointsSubgroup]
    exact inf_le_left

/-- For any point subgroup the triviality of this radical detects
reductivity of its reduced closure. -/
theorem unipotentRadicalOfPoints_eq_bot_iff_reductive_closure :
    unipotentRadicalOfPoints H = ⊥ ↔
      IsReductive k (Spec[k] (A ⧸ vanishingIdeal k A
        (H.comap (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom))) := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  let Γ := H.comap e.toMonoidHom
  let I := vanishingIdeal k A Γ
  have : _root_.IsReduced (A ⧸ I) := isReduced_quotient_vanishingIdeal k A Γ
  refine (Subgroup.map_eq_bot_iff_of_injective (unipotentRadicalOf Γ)
    (f := e.toMonoidHom) e.injective).trans ?_
  refine (Subgroup.map_eq_bot_iff_of_injective (unipotentRadicalPoints k (A ⧸ I))
    (f := kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I))
    (kPointsPullHom_mk_injective (k := k) I)).trans ?_
  exact unipotentRadicalPoints_eq_bot_iff.trans isReductive_iff_unipotentRadical_trivial.symm

/-- Equality in the lower bound for all cocharacters holds exactly
when the reduced closure of K(k) is reductive. The trivial
cocharacter already detects this. -/
theorem relative_unipotentRadical_eq_iff (K : ClosedSubgroupScheme (Spec[k] A)) :
    (∀ c : Cocharacter k K.carrier,
      dynamicUnipotent k A (K.cocharacter k c) ⊓ K.pointsSubgroup (baseSpec k) =
        unipotentRadicalOfPoints (dynamicParabolic k A (K.cocharacter k c) ⊓
          K.pointsSubgroup (baseSpec k))) ↔
      unipotentRadicalOfPoints (K.pointsSubgroup (baseSpec k)) = ⊥ := by
  constructor
  · intro h
    simpa only [K.cocharacter_trivial, dynamicUnipotent_trivial, dynamicParabolic_trivial,
      bot_inf_eq, top_inf_eq] using (h (trivialCocharacter k K.carrier)).symm
  · intro h c
    let Γ := (K.pointsSubgroup (baseSpec k)).comap
      (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom
    let I := vanishingIdeal k A Γ
    have hc : CocharFactorsThrough I (K.cocharacter k c) :=
      (cocharFactorsThrough_iff_forall_cocharEval _ _).mpr fun t a ha =>
        (mem_vanishingIdeal_iff k A Γ a).mp ha _ (mapMulEquiv_cocharEval_mem K c t)
    have he : K.pointsSubgroup (baseSpec k) =
        (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
      ext x
      obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
      constructor
      · exact fun hg => (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mpr
          fun a ha => (mem_vanishingIdeal_iff k A Γ a).mp ha g hg
      · exact fun hg => ClosedSubgroupScheme.mem_pointsSubgroup_of_kills_vanishingIdeal
          (H := K.pointsSubgroup (baseSpec k)) le_rfl
          ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mp hg)
    rw [he]
    exact dynamicUnipotent_inf_eq_unipotentRadicalOfPoints_ofHopfIdeal I
      (unipotentRadicalOfPoints_eq_bot_iff_reductive_closure.mp h) _ hc

end Radical

/-- Lemma 2.6(ii) with arbitrary closed K. The existence of a
conjugator uses the lower bound on the radical, the converse uses
only the upper bound. -/
theorem isRelativelyGCompletelyReducible_iff_relative_unipotentRadical
    (hG : IsReductive k (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A K H ↔
      ∀ c : Cocharacter k K.carrier, H ≤ dynamicParabolic k A (K.cocharacter k c) →
        ∃ u ∈ unipotentRadicalOfPoints (dynamicParabolic k A (K.cocharacter k c) ⊓
            K.pointsSubgroup (baseSpec k)),
          H ≤ dynamicLevi k A (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ u)
            (K.cocharacter k c)) := by
  have := finiteType_of_isReductive hG
  constructor
  · intro h c hp
    have hw : HasRelativeLeviContaining k A K (dynamicParabolic k A (K.cocharacter k c)) H :=
      h c hp
    obtain ⟨u, huK, hu, hL⟩ := hw.exists_conjugator hG
    exact ⟨u, (relative_unipotentRadical_bounds K c).1 ⟨hu, huK⟩,
      fun x hx => (mem_dynamicLevi_conj_iff k A _ _ x).mpr (hL x hx)⟩
  · intro h c hp
    obtain ⟨u, hu, hL⟩ := h c hp
    have hm := (relative_unipotentRadical_bounds K c).2 hu
    exact hasRelativeLeviContaining_of_conj c hm.2 hm.1
      fun x hx => (mem_dynamicLevi_conj_iff k A _ _ x).mp (hL hx)

end AlgebraicGeometry.GroupScheme
