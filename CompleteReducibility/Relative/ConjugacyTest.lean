import AlgGroups.Structure.Dynamic.SubgroupCocharacters
import AlgGroups.Structure.Radical.UnipotentRadicalParabolic
import CompleteReducibility.LeviConjugacyCR

/-! # Relative complete reducibility on algebra maps

Use `actor_test` to apply the unipotent conjugacy criterion to a subgroup of
`GPoints k A` when the actor is given by a Hopf ideal. Passing to the reduced
identity component of the actor leaves the condition unchanged (`component_actor`).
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

/-- The unipotent conjugacy condition inside a closed ambient group.
X denotes the allowed acting subgroup on points. -/
def ConjugacyTest (X H : Subgroup (Pt A)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ X) → H ≤ parSubgroup k k c →
    ∃ u ∈ uniSubgroup k k c, u ∈ X ∧ ∀ x ∈ H, u⁻¹ * x * u ∈ leviSubgroup k k c

omit [Algebra.FiniteType k A] in
/-- Express relative complete reducibility using the allowed conjugators on points. -/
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

/-- Replacing the actor by its reduced identity component preserves relative
complete reducibility. The allowed ambient cocharacters are unchanged. -/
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

end AlgebraicGeometry.GroupScheme
