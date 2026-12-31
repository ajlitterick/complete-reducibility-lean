import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import CompleteReducibility.LeviConjugacyCR
import CompleteReducibility.Relative.QuotientCriterion

/-! # The conjugacy test for an acting subgroup and its identity component

Ambient comparison in Remark 2.3. The conjugacy test restricts
to any closed ambient subgroup. Its equivalence with Definition 1
uses ambient reductivity on each side.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

omit [Algebra.FiniteType k A] in
theorem actor_test (hG : IsReductive k (Spec[k] A)) (I : Ideal A) [I.IsHopfIdeal k]
    (H : Subgroup (Pt A)) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A I)
      (H.map ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) ↔ ConjugacyTest (V I) H := by
  rw [isRelativelyGCompletelyReducible_iff_unipotentConjCondition_of_isReductive hG]
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  have co (c : Cocharacter k (Spec[k] A)) :
      c ∈ Set.range ((ClosedSubgroupScheme.ofHopfIdeal k A I).cocharacter k) ↔
      ∀ t, cocharEval c t ∈ V I := by
    simp only [Set.mem_range, ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff,
      cocharFactorsThrough_iff_forall_cocharEval, mem_killSubgroup_iff]
  have pt (x : Pt A) : e x ∈ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
      (baseSpec k) ↔ x ∈ V I :=
    (mem_pointsSubgroup_ofHopfIdeal_mapMulEquiv_iff k A I k x).trans (mem_killSubgroup_iff I x).symm
  constructor
  · intro h c hc hp
    obtain ⟨v,⟨hv,hI⟩,hl⟩ := h c ((co c).mpr hc) (by
      rintro _ ⟨x,hx,rfl⟩
      exact (mem_dynamicParabolic_mapMulEquiv_iff k A c _).mpr (hp hx))
    obtain ⟨u,rfl⟩ := e.surjective v
    refine ⟨u,(mem_dynamicUnipotent_mapMulEquiv_iff k A c _).mp hv,
      (pt u).mp hI,fun x hx => ?_⟩
    have ht := (mem_dynamicLevi_conj_iff k A (e u) c (e x)).mp (hl ⟨x,hx,rfl⟩)
    rw [← map_inv,← map_mul,← map_mul] at ht
    exact (mem_dynamicLevi_mapMulEquiv_iff k A c _).mp ht
  · intro h c hc hp
    obtain ⟨u,hu,hi,hl⟩ := h c ((co c).mp hc) fun x hx =>
      (mem_dynamicParabolic_mapMulEquiv_iff k A c x).mp (hp ⟨x,hx,rfl⟩)
    refine ⟨e u,⟨(mem_dynamicUnipotent_mapMulEquiv_iff k A c _).mpr hu,(pt u).mpr hi⟩,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    refine (mem_dynamicLevi_conj_iff k A (e u) c (e x)).mpr ?_
    rw [← map_inv,← map_mul,← map_mul]
    exact (mem_dynamicLevi_mapMulEquiv_iff k A c _).mpr (hl x hx)

omit [Algebra.FiniteType k A] in
theorem restrict_test (R : Ideal A) [R.IsHopfIdeal k] (X : Subgroup (Pt A)) (hx : X ≤ V R)
    (H : Subgroup (Pt (A ⧸ R))) :
    ConjugacyTest X (H.map (inc R)) ↔ ConjugacyTest (X.comap (inc R)) H := by
  have sur : Function.Surjective (mkH R) := Ideal.Quotient.mk_surjective
  have uni (c : Cocharacter k (Spec[k] (A ⧸ R))) (x : Pt (A ⧸ R)) :
      inc R x ∈ uniSubgroup k k (cocharPush (mkH R) c) ↔ x ∈ uniSubgroup k k c := by
    let d := cocharPush (mkH R) c
    have hd : CocharFactorsThrough R d := by
      apply (cocharFactorsThrough_iff_forall_cocharEval R d).mpr
      intro t
      rw [push_eval]
      exact killsIdeal_kPointsPullHom_mk R _
    have he : cocharRestrict R d hd = c := by
      apply cochar_ext_eval
      intro t
      apply kPointsPullHom_mk_injective R
      rw [kPointsPullHom_cocharEval_cocharRestrict,push_eval]
    rw [uni_inc_iff R d hd,he]
  constructor
  · intro h c hc hp
    obtain ⟨v,hv,hi,hl⟩ := h (cocharPush (mkH R) c)
      (fun t => by rw [push_eval]; exact hc t) (by
        rintro _ ⟨x,hx',rfl⟩
        exact kPointsPullHom_mem_parSubgroup_cocharPush _ c (hp hx'))
    obtain ⟨u,rfl⟩ := (inc_range (k := k) R).ge (hx hi)
    refine ⟨u,(uni c u).mp hv,hi,fun x hx' => ?_⟩
    rw [← kPointsPullHom_mem_leviSubgroup_cocharPush_iff (mkH R) sur, map_mul,map_mul,map_inv]
    exact hl _ ⟨x,hx',rfl⟩
  · intro h c hc hp
    have hd : CocharFactorsThrough R c := (cocharFactorsThrough_iff_forall_cocharEval R c).mpr
      fun t => (mem_killSubgroup_iff R _).mp (hx (hc t))
    let d := cocharRestrict R c hd
    have he : cocharPush (mkH R) d = c := restrict_push R c hd
    obtain ⟨u,hu,hi,hl⟩ := h d (fun t => by rw [mem_comap,← push_eval,he]; exact hc t)
      (fun x hx' => by
        rw [← kPointsPullHom_mem_parSubgroup_cocharPush_iff (mkH R) sur,he]
        exact hp ⟨x,hx',rfl⟩)
    rw [← he]
    refine ⟨inc R u,(uni d u).mpr hu,hi,?_⟩
    rintro _ ⟨x,hx',rfl⟩
    rw [← map_inv,← map_mul,← map_mul]
    exact kPointsPullHom_mem_leviSubgroup_cocharPush _ d (hl x hx')

/-- Passing to K° does not change the allowed cocharacters in Definition 1. -/
theorem component_actor (K : Ideal A) [K.IsHopfIdeal k]
    [((identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K)).IsHopfIdeal k]
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    let I := (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K)
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K) H ↔
      IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A I) H := by
  intro I
  let S := ClosedSubgroupScheme.ofHopfIdeal k A K
  let T := ClosedSubgroupScheme.ofHopfIdeal k A I
  have ht (c : Cocharacter k (Spec[k] A)) : (∃ d, S.cocharacter k d = c) ↔ ∃ d, T.cocharacter k d = c := by
    unfold S T
    rw [ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff,
      ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff]
    constructor
    · intro hc a ha
      have h := cocharFactorsThrough_identityComponentIdeal' (k := k) (A := A ⧸ K) (cocharRestrict K c hc)
      have hz := h (Ideal.Quotient.mk K a) ha
      rwa [cocharAlg_cocharRestrict] at hz
    · intro hc a ha
      apply hc
      change Ideal.Quotient.mk K a ∈ identityComponentIdeal k (A ⧸ K)
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact Ideal.zero_mem _
  constructor
  · intro h d hd
    obtain ⟨c,he⟩ := (ht (T.cocharacter k d)).mpr ⟨d,rfl⟩
    obtain ⟨e,hp,hl⟩ := h c (he.symm ▸ hd)
    obtain ⟨a,ha⟩ := (ht (S.cocharacter k e)).mp ⟨e,rfl⟩
    exact ⟨a,by rw [ha,← he]; exact hp,ha.symm ▸ hl⟩
  · intro h d hd
    obtain ⟨c,he⟩ := (ht (S.cocharacter k d)).mp ⟨d,rfl⟩
    obtain ⟨e,hp,hl⟩ := h c (he.symm ▸ hd)
    obtain ⟨a,ha⟩ := (ht (T.cocharacter k e)).mpr ⟨e,rfl⟩
    exact ⟨a,by rw [ha,← he]; exact hp,ha.symm ▸ hl⟩

omit [Algebra.FiniteType k A] in
/-- Adjoining a subgroup centralising the actor preserves the conjugacy test. -/
theorem conjugacyTest_iff_sup_of_commute (X H C : Subgroup (Pt A))
    (hc : ∀ x ∈ C, ∀ y ∈ X, Commute x y) :
    ConjugacyTest X H ↔ ConjugacyTest X (H ⊔ C) := by
  have hl (c : Cocharacter k (Spec[k] A)) (h : ∀ t, cocharEval c t ∈ X) :
      C ≤ leviSubgroup k k c :=
    fun x hx => (mem_leviSubgroup_iff_commute c x).mpr fun t => (hc x hx _ (h t)).eq.symm
  constructor
  · intro h c hX hp
    obtain ⟨u,hu,hux,he⟩ := h c hX (le_sup_left.trans hp)
    have hb (x : Pt A) : x ∈ (leviSubgroup k k c).comap (MulAut.conj u⁻¹).toMonoidHom ↔
        u⁻¹ * x * u ∈ leviSubgroup k k c := by
      simp only [mem_comap,MulEquiv.coe_toMonoidHom,MulAut.conj_apply,inv_inv]
    have hh : H ⊔ C ≤ (leviSubgroup k k c).comap (MulAut.conj u⁻¹).toMonoidHom := by
      refine sup_le (fun x hx => (hb x).mpr (he x hx)) ?_
      intro x hx
      rw [hb,mul_assoc,(hc x hx _ hux).eq,inv_mul_cancel_left]
      exact hl c hX hx
    exact ⟨u,hu,hux,fun x hx => (hb x).mp (hh hx)⟩
  · intro h c hX hp
    obtain ⟨u,hu,hux,he⟩ := h c hX (sup_le hp ((hl c hX).trans (leviSubgroup_le_parSubgroup c k)))
    exact ⟨u,hu,hux,fun x hx => he x ((le_sup_left : H ≤ H ⊔ C) hx)⟩

end AlgebraicGeometry.GroupScheme
