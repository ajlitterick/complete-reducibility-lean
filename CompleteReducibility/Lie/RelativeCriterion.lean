import Mathlib.Algebra.Lie.Subalgebra
import AlgGroups.Foundations.Lie.Bracket
import AlgGroups.Structure.Disconnected.CocharacterLifts
import AlgGroups.Structure.Disconnected.RootDatum
import AlgGroups.Structure.Dynamic.CommutingFiltrations
import AlgGroups.Structure.Lie.QuotientDifferential

/-!
# Relative complete reducibility of a Lie subalgebra

The test in Section 6 uses equality of **group** parabolics. We write it
for a set so the same test can be used on the entries of a tuple in 6.5.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "Lie" I:max => pointDerivationKill (k := k) I

/-- Section 6, first paragraph. X is the group of points of K or, in the
absolute case, the whole group. -/
def LieCR (X : Subgroup (Pt A)) (Z : Set (PointDerivation k A)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ X) →
    (∀ x ∈ Z, x ∈ Lie (dynamicParabolicIdeal k A c)) →
    ∃ b : Cocharacter k (Spec[k] A), (∀ t, cocharEval b t ∈ X) ∧
      parSubgroup k k c = parSubgroup k k b ∧ ∀ x ∈ Z, x ∈ Lie (dynamicLeviIdeal k A b)

/-- Equivalent conjugacy test, also usable inside the normaliser. -/
def LieConjTest (X : Subgroup (Pt A)) (Z : Set (PointDerivation k A)) : Prop :=
  ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ X) →
    (∀ x ∈ Z, x ∈ Lie (dynamicParabolicIdeal k A c)) →
    ∃ u ∈ uniSubgroup k k c, u ∈ X ∧ ∀ x ∈ Z, x ∈ Lie (dynamicLeviIdeal k A (cocharConj u c))

variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- Conjugacy of the ambient Levis can be tested inside the connected
acting group J. Smoothness promotes equality on points to equality of
the Levi Lie algebras. -/
theorem lieCR_iff_conj (hG : IsReductive k (Spec[k] A))
    (X : Subgroup (Pt A)) (J : Ideal A) [J.IsHopfIdeal k] [IsDomain (A ⧸ J)]
    (hX : ∀ c : Cocharacter k (Spec[k] A), (∀ t, cocharEval c t ∈ X) ↔
      CocharFactorsThrough J c) (Z : Set (PointDerivation k A)) :
    LieCR X Z ↔ LieConjTest (V J) Z := by
  have := isReduced_of_isReductive hG
  have he (c : Cocharacter k (Spec[k] A)) :
      (∀ t, cocharEval c t ∈ V J) ↔ CocharFactorsThrough J c := by
    simp only [mem_killSubgroup_iff,cocharFactorsThrough_iff_forall_cocharEval]
  constructor
  · intro h c hc hp
    obtain ⟨b,hb,heq,hl⟩ := h c ((hX c).mpr ((he c).mp hc)) hp
    obtain ⟨u,hu,hU,hL⟩ := exists_unipotent_conj_levi_eq hG J c b ((he c).mp hc)
      ((hX b).mp hb) (fun x => by rw [killsIdeal_parabolic_iff,killsIdeal_parabolic_iff,heq])
    refine ⟨u,(killsIdeal_unipotent_iff k _).mp hU,(mem_killSubgroup_iff J _).mpr hu,?_⟩
    have := isReduced_dynamicLevi b
    have hle : dynamicLeviIdeal k A (cocharConj u c) ≤ dynamicLeviIdeal k A b :=
      le_of_forall_killsIdeal (k := k) _ _ fun x hx => (hL x).mpr hx
    exact fun x hx => pointDerivationKill_anti hle (hl x hx)
  · intro h c hc hp
    have hj := (he c).mpr ((hX c).mp hc)
    obtain ⟨u,hu,hi,hl⟩ := h c hj hp
    have hup := (mem_parSubgroup_iff k k c u).mpr ((mem_uniSubgroup_iff k k c u).mp hu).1
    refine ⟨cocharConj u c,(hX _).mpr ((he _).mp ?_),
      (WeightFiltration.parSubgroup_cocharConj_of_mem hup).symm,hl⟩
    intro t
    rw [cocharEval_cocharConj]
    exact mul_mem (mul_mem hi (hj t)) (inv_mem hi)

set_option maxHeartbeats 400000 in
/-- All cocharacters of the acting subgroup factor through its identity
component. -/
theorem lieCR_iff_conj_actor (hG : IsReductive k (Spec[k] A))
    (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)]
    (Z : Set (PointDerivation k A)) :
    LieCR (V K) Z ↔ LieConjTest ((V (identityComponentIdeal k (A ⧸ K))).map (inc K)) Z := by
  let J := identityComponentIdeal k (A ⧸ K)
  let I := J.comap (Ideal.Quotient.mk K)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K J
  have : IsDomain (A ⧸ I) := isDomain_of_bialgEquiv e
  rw [← comap_points K J]
  refine lieCR_iff_conj hG _ I (fun c => ?_) Z
  simp only [mem_killSubgroup_iff,← cocharFactorsThrough_iff_forall_cocharEval]
  refine ⟨fun hc => (cocharFactorsThrough_cocharRestrict_iff K I J rfl c hc).mp
    (cocharFactorsThrough_identityComponentIdeal' _), CocharFactorsThrough.mono ?_⟩
  intro a ha
  change Ideal.Quotient.mk K a ∈ J
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  exact J.zero_mem

/-- Absolute form of the same test. -/
theorem lieCR_iff_conj_top (hG : IsReductive k (Spec[k] A))
    (Z : Set (PointDerivation k A)) :
    LieCR ⊤ Z ↔ LieConjTest (V (identityComponentIdeal k A)) Z := by
  have := isReduced_of_isReductive hG
  exact lieCR_iff_conj hG _ _ (fun c =>
    ⟨fun _ => cocharFactorsThrough_identityComponentIdeal' c,fun _ _ => mem_top _⟩) Z

omit [Algebra.FiniteType k A] in
/-- The conjugacy test in G restricts to a closed subgroup containing the
actor and the given Lie subalgebra. -/
theorem lie_restrict_test (R : Ideal A) [R.IsHopfIdeal k] (X : Subgroup (Pt A))
    (hx : X ≤ V R) (Z : Set (PointDerivation k (A ⧸ R))) :
    LieConjTest X ((subgroupLieMap k R) '' Z) ↔ LieConjTest (X.comap (inc R)) Z := by
  have hi : Function.Injective (subgroupLieMap k R) := subgroupLieMap_injective R
  have hk : LinearMap.ker (PointDerivation.map (mkH R)) = ⊥ := LinearMap.ker_eq_bot.mpr hi
  have htest (c : Cocharacter k (Spec[k] (A ⧸ R))) :=
    differential_preimages (mkH R) c (by rw [hk]; exact bot_le)
  constructor
  · intro h c hc hp
    obtain ⟨v,hv,hvX,hL⟩ := h (cocharPush (mkH R) c)
      (fun t => by rw [push_eval]; exact hc t) (by
        rintro _ ⟨x,hz,rfl⟩
        exact (htest c).1.ge (hp x hz))
    obtain ⟨u,rfl⟩ := (inc_range (k := k) R).ge (hx hvX)
    obtain ⟨hf,he⟩ := restrict_after_inclusion R c
    rw [uni_inc_iff R _ hf,he] at hv
    refine ⟨u,hv,hvX,fun x hz => (htest (cocharConj u c)).2.le ?_⟩
    rw [Submodule.mem_comap,map_cocharConj]
    exact hL _ ⟨x,hz,rfl⟩
  · intro h c hc hp
    have hf := (cocharFactorsThrough_iff_forall_cocharEval R c).mpr fun t =>
      (mem_killSubgroup_iff _ _).mp (hx (hc t))
    let a := cocharRestrict R c hf
    have he : cocharPush (mkH R) a = c := restrict_push R c hf
    obtain ⟨u,hu,hi',hl⟩ := h a (fun t => by rw [mem_comap,← push_eval,he]; exact hc t) (by
      intro x hz
      apply (htest a).1.le
      rw [Submodule.mem_comap,← cocharPush,he]
      exact hp _ ⟨x,hz,rfl⟩)
    refine ⟨inc R u,(uni_inc_iff R c hf u).mpr hu,hi',?_⟩
    rintro _ ⟨x,hz,rfl⟩
    have ht := (htest (cocharConj u a)).2.ge (hl x hz)
    rw [Submodule.mem_comap,map_cocharConj,← cocharPush,he] at ht
    exact ht

end AlgebraicGeometry.GroupScheme
