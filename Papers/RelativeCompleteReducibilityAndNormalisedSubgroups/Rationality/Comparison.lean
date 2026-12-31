import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.RationalCriterion
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Rationality.Normaliser

/-! # Relative complete reducibility over an arbitrary field

Gruchot, Litterick and Röhrle, Theorems 7.4, 7.6 and 7.7. We compare
the tests inside the normaliser and transport them back to the two
geometric groups. There is no assumption that H or the tuple is
defined over the ground field.
-/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups

variable {F k A B D : Type u} [Field F] [Field k] [Algebra F k] [IsAlgClosed k]
  [CommRing A] [HopfAlgebra F A] [Algebra.FiniteType F A]
  [CommRing B] [HopfAlgebra F B] [Algebra.FiniteType F B]
  [CommRing D] [HopfAlgebra F D] [Algebra.FiniteType F D]

local notation:max "Geo" Y:max => (k ⊗[F] Y)

variable {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))} in
/-- Journal Theorem 7.6. The generic tuple and H live on the geometric
fibre. Neither needs to be defined over the ground field. -/
theorem theorem_7_6 (hG : IsReductive k (Spec[k] (Geo A))) (hK : K.IsReductive k)
    (hf : IsDefinedOver (A₀ := A) F (K.pointsSubgroup (baseSpec k)))
    {H : Subgroup (Points (Spec[k] (Geo A)) (baseSpec k))} {n : ℕ} [_hn : NeZero n] (v : Fin n → H)
    (hv : IsGenericTuple k (Geo A) H (fun i => (v i).val)) :
    IsRelativelyGCompletelyReducibleOver F K H ↔
      IsCocharacterClosedOver F K
        (tupleOrbit (rationalPointsIn (A₀ := A) F K) (fun i => (v i).val)) :=
  AlgebraicGeometry.GroupScheme.theorem_5_4 hG hK hf hv

variable
  {K : Ideal (k ⊗[F] A)} [K.IsHopfIdeal k] {j : (k ⊗[F] A) →ₐc[k] (k ⊗[F] D)}
  {π : (k ⊗[F] B) →ₐc[k] (k ⊗[F] D)}

local notation:max "Pt" Y:max => WithConv (Y →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "pull" g:max => kPointsPullHom (k := k) g
local notation "Kₛ" => ClosedSubgroupScheme.ofHopfIdeal k (Geo A) K
local notation "I₀" => Ideal.comap (Ideal.Quotient.mk K) (identityComponentIdeal k (Geo A ⧸ K))
local notation "Xₙ" => Subgroup.comap (pull j) (V K)
local notation "ιN" => affinePoints (A := Geo A) (D := Geo D) j
local notation "πN" => affinePoints (A := Geo B) (D := Geo D) π

private theorem map_tuple {G T : Type*} [Group G] [Group T] {n : ℕ} (v : Fin n → G)
    (f : G →* T) : (tupleSubgroup v).map f = tupleSubgroup (f ∘ v) := by
  rw [tupleSubgroup,tupleSubgroup,MonoidHom.map_closure,Set.range_comp]

variable (h : GroundNormaliser F K j π)
include h

namespace GroundNormaliser

omit [Algebra.FiniteType F B] [Algebra.FiniteType F D] in
set_option maxHeartbeats 450000 in
/-- A cocharacter in K contracts into K°, and commutes with C. -/
theorem actor_conditions (c : Cocharacter k (Spec[k] (Geo D)))
    (hc : ∀ t, cocharEval c t ∈ Xₙ) :
    (pull π).ker ≤ leviSubgroup k k c ∧ uniSubgroup k k c ≤ Xₙ := by
  let I := I₀
  have := isReduced_of_isReductive h.actor
  obtain ⟨_,e,_⟩ := comap_mk_hopfIdeal_properties (k := k) K
    (identityComponentIdeal k (Geo A ⧸ K))
  have : IsDomain (Geo A ⧸ I) := isDomain_of_bialgEquiv e
  have hK : CocharFactorsThrough K (cocharPush j c) := by
    rw [cocharFactorsThrough_iff_forall_cocharEval]
    intro t
    rw [push_eval]
    exact (mem_killSubgroup_iff K _).mp (hc t)
  have hi (t : kˣ) : pull j (cocharEval c t) ∈ V I := by
    rw [← push_eval,mem_killSubgroup_iff]
    apply cocharEval_kills
    intro a ha
    have hz := cocharFactorsThrough_identityComponentIdeal' (k := k) (A := Geo A ⧸ K)
      (cocharRestrict K (cocharPush j c) hK)
      (Ideal.Quotient.mk K a) ha
    rwa [cocharAlg_cocharRestrict] at hz
  constructor
  · intro x hx
    exact (mem_leviSubgroup_iff_commute c x).mpr fun t =>
      (h.component_central x hx _ (hi t)).eq.symm
  let Z := (V I).comap (pull j)
  let L := vanishingIdeal k (Geo D) Z
  have he : V L = Z := by
    refine le_antisymm ?_ (le_killSubgroup_vanishingIdeal Z)
    intro u hu
    apply (mem_killSubgroup_iff I _).mpr
    intro a ha
    exact (mem_killSubgroup_iff L _).mp hu (j a) fun z hz =>
      (mem_killSubgroup_iff I _).mp (show pull j z ∈ V I from hz) a ha
  have hn : (V L).Normal := by
    rw [he]
    constructor
    intro x hx g
    have hg := h.image.le (show pull j g ∈ (pull j).range from ⟨g,rfl⟩)
    rw [mem_comap,map_mul,map_mul,map_inv,mem_killSubgroup_iff]
    exact ((mem_normaliserPoints_iff I _).mp hg _ ((mem_killSubgroup_iff I _).mp hx)).1
  intro u hu
  have hz : u ∈ Z := he.le (mem_killSubgroup_of_mem_uniSubgroup L
    (fun g z hz => hn.conj_mem z hz g) (fun t => he.ge (hi t)) hu)
  have hle : V I ≤ V K := by
    rw [comap_points K]
    exact (map_le_range _ _).trans (inc_range K).le
  exact hle (mem_comap.mp hz)

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

theorem comparison (H : Subgroup (Pt (Geo D))) :
    IsRelativelyGCompletelyReducibleOver F Kₛ
      ((H.map (pull j)).map (Spec.mapMulEquiv (R := k) (S := Geo A) (T := k)).toMonoidHom) ↔
      IsGCompletelyReducibleOver F
        ((H.map (pull π)).map (Spec.mapMulEquiv (R := k) (S := Geo B) (T := k)).toMonoidHom) := by
  obtain ⟨hQ,J,_,m,hs,hx⟩ := h.supplement
  refine (rational_actor_test h.ambient h.defined _).trans ?_
  rw [algPoints_ofHopf K]
  refine (h.immersion.restrict_test _ h.actor_le H).trans ?_
  exact ⟨hs.forward hQ h.quotient hx,rational_reflect hQ h.quotient h.onto
    (fun c hc => (h.actor_conditions c hc).1) (fun c hc => (h.actor_conditions c hc).2)⟩

end GroundNormaliser

variable [Algebra.IsAlgebraic F k] [_root_.IsReduced (k ⊗[F] D)] [_root_.IsReduced (k ⊗[F] B)]
  [_root_.IsReduced ((k ⊗[F] D) ⧸ kerIdeal π)]

/-- Journal Theorem 7.4 and Remark 7.5. The arbitrary subgroup H
of the geometric normaliser is mapped by the inclusion and by π. -/
theorem theorem_7_4 (H : Subgroup (Points (Spec[k] (Geo D)) (baseSpec k))) :
    IsRelativelyGCompletelyReducibleOver F Kₛ (H.map ιN) ↔
      IsGCompletelyReducibleOver F (H.map πN) := by
  rw [← transport_image j,← transport_image π]
  exact h.comparison _

set_option maxHeartbeats 500000 in
/-- Journal Theorem 7.7. The right actor consists of all F-points
of the quotient N/C. -/
theorem theorem_7_7 {n : ℕ} [_hn : NeZero n] (v : Fin n → Points (Spec[k] (Geo D)) (baseSpec k)) :
    IsCocharacterClosedOver F Kₛ
      (tupleOrbit (rationalPointsIn (A₀ := A) F Kₛ) (ιN ∘ v)) ↔
    IsCocharacterClosedOver F (ClosedSubgroupScheme.top (Spec[k] (Geo B)))
      (tupleOrbit (rationalPoints F k B) (πN ∘ v)) := by
  have hQ := h.supplement.1
  have hc := theorem_7_4 h (tupleSubgroup v)
  have hj := map_tuple v ιN
  have hp := map_tuple v πN
  rw [hj,hp] at hc
  have h₁ := tuple_CR_iff_cocharacter_closed (v := ιN ∘ v) h.ambient
    (show (Kₛ).IsReductive k from h.actor) h.defined
  have h₂ := tuple_CR_iff_cocharacter_closed (v := πN ∘ v) hQ
    (show (ClosedSubgroupScheme.top (Spec[k] (Geo B))).IsReductive k from hQ) (defined_top hQ)
  rw [rationalPointsIn,ClosedSubgroupScheme.top_pointsSubgroup,inf_top_eq] at h₂
  exact h₁.symm.trans (hc.trans ((rational_top_iff _).symm.trans h₂))

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
