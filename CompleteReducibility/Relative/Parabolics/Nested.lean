/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.Relative.Parabolics.Intersection
import AlgGroups.Structure.Dynamic.NestedLevis

/-! # Commuting representatives in nested relative parabolics -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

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

end AlgebraicGeometry.GroupScheme
