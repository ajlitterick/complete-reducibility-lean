import AlgGroups.Structure.Kempf.RationalPullback
import AlgGroups.Structure.Lie.AdjointTuples
import ReductiveReps.GIT.FiniteExtension
import ReductiveReps.GIT.VectorOrbitCriterion
import CompleteReducibility.ComponentIndex
import CompleteReducibility.Lie.RelativeCriterion

/-!
# Relative complete reducibility and closed adjoint orbits

The test on the entries of the tuple is sufficient. Passing from the
acting group to its identity component leaves closedness unchanged.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme
open VectorOrbit

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)
local notation:max "E" R:max => V (identityComponentIdeal k R)

section Components

variable {W : Type u} [AddCommGroup W] [Module k W]
variable [IsAlgClosed k] [Algebra.FiniteType k A]

/-- The orbit criterion applies to a closed subgroup of the acting group. -/
theorem under_component {ρ : Representation k (Pt A) W} (hρ : IsRational ρ)
    (S : Subgroup (Pt A)) (hs : E A ≤ S) (v : W) :
    Closed k (under ρ S v) ↔ Closed k (under ρ (E A) v) := by
  let J := identityComponentIdeal k A
  let p := (inc J).codRestrict S (fun g => hs ((inc_range J).le ⟨g,rfl⟩))
  have he : p.range = (E A).subgroupOf S := by
    ext x
    constructor
    · rintro ⟨g,rfl⟩
      exact (inc_range J).le ⟨g,rfl⟩
    · intro hx
      obtain ⟨g,hg⟩ := (inc_range (k := k) J).ge (show x.val ∈ E A from hx)
      exact ⟨g,Subtype.ext hg⟩
  have hi : ((E A).subgroupOf S).index ≠ 0 := fun h =>
    index_killSubgroup_identityComponentIdeal_ne_zero (k := k) (A := A)
      (Nat.eq_zero_of_zero_dvd (h ▸ relIndex_dvd_index_of_le hs))
  have hr : IsRational ((ρ.comp S.subtype).comp p :
      Representation k (Pt (A ⧸ J)) W) := hρ.comp_pull (mkH J)
  have h := closed_iff_finite_extension (ρ := ρ.comp S.subtype) hi p he hr v
  rw [← under_map,← under_map,Subgroup.map_top,Subgroup.range_subtype,
    Subgroup.map_subgroupOf_eq_of_le hs] at h
  exact h

end Components

variable [IsAlgClosed k] [Algebra.FiniteType k A] {I : Type} [Finite I]
  (J : Ideal A) [J.IsHopfIdeal k] (v : I → PointDerivation k A)
local notation "r" => (adjoint k A I)
local notation "σJ" => (MonoidHom.comp r (inc J) : Representation k (Pt (A ⧸ J)) (I → PointDerivation k A))

omit [Algebra.FiniteType k A] in
private lemma conjugate_push (c : Cocharacter k (Spec[k] (A ⧸ J))) (u : Pt (A ⧸ J)) :
    cocharPush (mkH J) (cocharConj u c) = cocharConj (inc J u) (cocharPush (mkH J) c) := by
  rw [cocharPush,map_cocharConj]

/-- The correction criterion restricted to the adjoint action of a
closed subgroup is exactly the conjugacy form of the Lie algebra test. -/
theorem correctable_iff_conj [_root_.IsReduced A] :
    Correctable σJ v ↔ LieConjTest (V J) (Set.range v) := by
  have hp (c : Cocharacter k (Spec[k] (A ⧸ J))) :
      WeightGE σJ c 0 v ↔
        ∀ i, v i ∈ pointDerivationKill (k := k) (dynamicParabolicIdeal k A (cocharPush (mkH J) c)) := by
    rw [← weightGE_adjoint_iff]
    unfold WeightGE
    simp only [push_eval]
    rfl
  have hl (c : Cocharacter k (Spec[k] (A ⧸ J))) (u : Pt (A ⧸ J)) :
      (∀ t : kˣ, σJ (cocharEval (cocharConj u c) t) v = v) ↔
        ∀ i, v i ∈ pointDerivationKill (k := k) (dynamicLeviIdeal k A
          (cocharConj (inc J u) (cocharPush (mkH J) c))) := by
    rw [← fixed_adjoint_iff,← conjugate_push]
    simp only [push_eval]
    rfl
  constructor
  · intro h c hc hP
    have hf := (cocharFactorsThrough_iff_forall_cocharEval J c).mpr fun t =>
      (mem_killSubgroup_iff _ _).mp (hc t)
    let d := cocharRestrict J c hf
    have he : cocharPush (mkH J) d = c := restrict_push J c hf
    obtain ⟨u,hu,hL⟩ := h d ((hp d).mpr (by rw [he]; exact fun i => hP _ ⟨i,rfl⟩))
    have hv := (hl d u).mp hL
    rw [he] at hv
    exact ⟨inc J u,(uni_inc_iff J c hf u).mpr hu,(inc_range J).le ⟨u,rfl⟩,
      fun _ ⟨i,hi⟩ => hi ▸ hv i⟩
  · intro h c hc
    obtain ⟨x,hx,hi,hL⟩ := h (cocharPush (mkH J) c)
      (fun t => by rw [push_eval]; exact (inc_range J).le ⟨_,rfl⟩)
      (fun _ ⟨i,hi⟩ => hi ▸ (hp c).mp hc i)
    obtain ⟨u,rfl⟩ := (inc_range J).ge hi
    obtain ⟨hf,he⟩ := restrict_after_inclusion J c
    rw [uni_inc_iff J _ hf,he] at hx
    exact ⟨u,hx,(hl c u).mpr fun i => hL _ ⟨i,rfl⟩⟩

theorem adjoint_closed_connected [_root_.IsReduced A] [IsDomain (A ⧸ J)]
    (hj : IsReductive k (Spec[k] (A ⧸ J))) :
    Closed k (under r (V J) v) ↔ LieConjTest (V J) (Set.range v) := by
  rw [← inc_range,under_range,closed_iff_correctable hj (IsRational.comp_pull rational_adjoint _),
    correctable_iff_conj,inc_range]

theorem adjoint_closed_actor (hG : IsReductive k (Spec[k] A))
    (hJ : IsReductive k (Spec[k] (A ⧸ J))) :
    Closed k (under r (V J) v) ↔ LieCR (V J) (Set.range v) := by
  have := isReduced_of_isReductive hG
  have := isReduced_of_isReductive hJ
  let D := identityComponentIdeal k (A ⧸ J)
  let L := D.comap (Ideal.Quotient.mk J)
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) J D
  have : IsDomain (A ⧸ L) := isDomain_of_bialgEquiv e
  have hL := isReductive_of_bialgEquiv e (isReductive_quotient_identityComponentIdeal hJ)
  have he := under_component (IsRational.comp_pull (rational_adjoint (I := I)) (mkH J)) ⊤ le_top v
  rw [← under_map,← under_map,Subgroup.map_top,inc_range,← comap_points J D] at he
  rw [he,adjoint_closed_connected _ _ hL,lieCR_iff_conj_actor hG,comap_points J D]

theorem adjoint_closed_top (hG : IsReductive k (Spec[k] A)) :
    Closed k (under r ⊤ v) ↔ LieCR ⊤ (Set.range v) := by
  have := isReduced_of_isReductive hG
  rw [under_component rational_adjoint ⊤ le_top,adjoint_closed_connected _ _
    (isReductive_quotient_identityComponentIdeal hG),lieCR_iff_conj_top hG]

end AlgebraicGeometry.GroupScheme
