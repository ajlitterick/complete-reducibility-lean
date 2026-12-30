import Papers.OnRelativeCompleteReducibility.Parabolics.Restriction
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitLifting

/-!
# Relative irreducibility inside a closed subgroup

Let J be a Hopf ideal defining a closed subgroup S of G. The acting
subgroup inside S is the scheme-theoretic inverse image of K. We verify
its description on all test schemes, and transfer the relative
irreducibility test in S to ambient cocharacters. This works over
any field, with no finite type or reducedness hypothesis.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  (K : ClosedSubgroupScheme (Spec[k] A)) (J : Ideal A) [J.IsHopfIdeal k]

/-- The pullback of K to S = Spec(A/J). For a Hopf ideal I defining
K, its defining ideal in A/J is the image of I. -/
noncomputable def ClosedSubgroupScheme.restrictToHopfIdeal :
    ClosedSubgroupScheme (Spec[k] (A ⧸ J)) :=
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  have := isHopfIdeal_map_mk (k := k) J I
  ClosedSubgroupScheme.ofHopfIdeal k (A ⧸ J) (I.map (Ideal.Quotient.mk J))

/-- The pullback is characterised for every test scheme T, so its
definition is independent of the choice of defining ideal. -/
theorem ClosedSubgroupScheme.mem_restrictToHopfIdeal_iff (T : Over (Spec ↧k))
    (x : Points (Spec[k] (A ⧸ J)) T) :
    x ∈ (K.restrictToHopfIdeal J).pointsSubgroup T ↔
      x ≫ (ClosedSubgroupScheme.ofHopfIdeal k A J).incl ∈ K.pointsSubgroup T := by
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  have := isHopfIdeal_map_mk (k := k) J I
  obtain ⟨hl, hr⟩ := K.exists_ofHopfIdeal_equiv.choose_spec.choose_spec
  have he : K.pointsSubgroup T = (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup T :=
    le_antisymm (pointsSubgroup_mono hl T) (pointsSubgroup_mono hr T)
  change x ∈ (ofHopfIdeal k _ (I.map (Ideal.Quotient.mk J))).pointsSubgroup T ↔ _
  rw [he, mem_ofHopfIdeal_pointsSubgroup_iff, mem_ofHopfIdeal_pointsSubgroup_iff]
  change _ ↔ ∀ a ∈ I, sectionsPullback (affineLeft x ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) a = 0
  rw [sectionsPullback_comp_map]
  constructor
  · intro h a ha
    exact h _ (Ideal.mem_map_of_mem _ ha)
  · intro h y hy
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    exact h a ha

/-- The inclusion on cocharacters is composition with the closed immersion. -/
theorem cocharOfQuotient_hom (d : Cocharacter k (Spec[k] (A ⧸ J))) :
    (cocharOfQuotient J d).hom = d.hom ≫ (ClosedSubgroupScheme.ofHopfIdeal k A J).incl := by
  apply Over.OverMorphism.ext
  have hm {B : Type u} [CommRing B] [HopfAlgebra k B] (e : Cocharacter k (Spec[k] B)) :
      e.hom.left = Spec.map (CommRingCat.ofHom (cocharAlg k e).toRingHom) :=
    congrArg CommaMorphism.left (mapMulEquiv_cocharAlg k e).symm
  change (cocharOfQuotient J d).hom.left = d.hom.left ≫
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))
  rw [hm, hm]
  have he : CommRingCat.ofHom (cocharAlg k (cocharOfQuotient J d)).toRingHom =
      CommRingCat.ofHom (Ideal.Quotient.mk J) ≫
        CommRingCat.ofHom (cocharAlg k d).toRingHom := by
    apply ConcreteCategory.hom_ext
    intro a
    exact cocharAlg_cocharOfQuotient J d a
  exact (congrArg Spec.map he).trans (Spec.map_comp _ _)

theorem cocharOfQuotient_cocharRestrict (c : Cocharacter k (Spec[k] A))
    (hc : CocharFactorsThrough J c) : cocharOfQuotient J (cocharRestrict J c hc) = c := by
  have he : cocharAlg k (cocharOfQuotient J (cocharRestrict J c hc)) = cocharAlg k c := by
    ext a
    rw [cocharAlg_cocharOfQuotient, cocharAlg_cocharRestrict]
  apply Cocharacter.ext
  rw [← mapMulEquiv_cocharAlg, he, mapMulEquiv_cocharAlg]

/-- A cocharacter of S comes from K ∩ S iff its composite with the
inclusion in G comes from K. -/
theorem ClosedSubgroupScheme.exists_cocharacter_restrictToHopfIdeal_iff
    (d : Cocharacter k (Spec[k] (A ⧸ J))) :
    (∃ e : Cocharacter k (K.restrictToHopfIdeal J).carrier,
      (K.restrictToHopfIdeal J).cocharacter k e = d) ↔
    ∃ c : Cocharacter k K.carrier, K.cocharacter k c = cocharOfQuotient J d := by
  rw [exists_cocharacter_iff_hom_mem, exists_cocharacter_iff_hom_mem,
    mem_restrictToHopfIdeal_iff, cocharOfQuotient_hom]

/-- Transfer a test on all cocharacters of K ∩ S to cocharacters of K
factoring through S. -/
theorem ClosedSubgroupScheme.forall_cocharacter_restrictToHopfIdeal
    (F : Cocharacter k (Spec[k] (A ⧸ J)) → Prop) :
    (∀ e : Cocharacter k (K.restrictToHopfIdeal J).carrier,
      F ((K.restrictToHopfIdeal J).cocharacter k e)) ↔
    ∀ d : Cocharacter k K.carrier, ∀ hd : CocharFactorsThrough J (K.cocharacter k d),
      F (cocharRestrict J _ hd) := by
  constructor
  · intro h d hd
    obtain ⟨e, he⟩ := (K.exists_cocharacter_restrictToHopfIdeal_iff J
      (cocharRestrict J _ hd)).mpr ⟨d, (cocharOfQuotient_cocharRestrict J _ hd).symm⟩
    exact he ▸ h e
  · intro h e
    let a := (K.restrictToHopfIdeal J).cocharacter k e
    obtain ⟨d, he⟩ := (K.exists_cocharacter_restrictToHopfIdeal_iff J a).mp ⟨e, rfl⟩
    have hd : CocharFactorsThrough J (K.cocharacter k d) := by
      rw [he]
      exact cocharFactorsThrough_cocharOfQuotient_self J a
    have ha := h d hd
    have hr : ∀ h₁ : CocharFactorsThrough J (K.cocharacter k d), cocharRestrict J _ h₁ = a := by
      rw [he]
      exact cocharRestrict_cocharOfQuotient J a
    rw [hr hd] at ha
    exact ha

/-- Irreducibility inside S is tested by the ambient parabolics
from K whose chosen cocharacter factors through S. -/
theorem isRelativelyGIrreducible_restrictToHopfIdeal_iff
    {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hh : H ≤ (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)) :
    IsRelativelyGIrreducible k (A ⧸ J) (K.restrictToHopfIdeal J)
      (H.comap (hopfQuotientPoints (k := k) J)) ↔
    ∀ d : Cocharacter k K.carrier, CocharFactorsThrough J (K.cocharacter k d) →
      H ≤ dynamicParabolic k A (K.cocharacter k d) →
      (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) ≤
        dynamicParabolic k A (K.cocharacter k d) := by
  unfold IsRelativelyGIrreducible
  rw [K.forall_cocharacter_restrictToHopfIdeal J (fun e =>
    H.comap (hopfQuotientPoints (k := k) J) ≤ dynamicParabolic k (A ⧸ J) e →
      dynamicParabolic k (A ⧸ J) e = ⊤)]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  rw [← comap_dynamicParabolic J hd, ← top_le_iff, ← Subgroup.map_le_iff_le_comap,
    Subgroup.map_comap_eq, hopfQuotientPoints_range, inf_eq_right.mpr hh,
    ← Subgroup.map_le_iff_le_comap, Subgroup.map_top, hopfQuotientPoints_range]

/-- Transfer an existential test, keeping the factorisation as part
of the witness. -/
theorem ClosedSubgroupScheme.exists_restricted_cocharacter_iff
    (F : Cocharacter k (Spec[k] (A ⧸ J)) → Prop) :
    (∃ e : Cocharacter k (K.restrictToHopfIdeal J).carrier,
      F ((K.restrictToHopfIdeal J).cocharacter k e)) ↔
    ∃ d : Cocharacter k K.carrier, ∃ hd : CocharFactorsThrough J (K.cocharacter k d),
      F (cocharRestrict J _ hd) := by
  classical
  simpa only [not_forall, not_not] using
    not_congr (K.forall_cocharacter_restrictToHopfIdeal J (fun e => ¬ F e))

/-- Preimages are equal iff the two subgroups agree on the range.
The homomorphism itself need not be injective. -/
theorem comap_eq_iff_inf_range_eq {G N : Type*} [Group G] [Group N]
    (f : G →* N) (P Q : Subgroup N) :
    P.comap f = Q.comap f ↔ P ⊓ f.range = Q ⊓ f.range := by
  constructor
  · intro h
    rw [inf_comm P, inf_comm Q, ← Subgroup.map_comap_eq, ← Subgroup.map_comap_eq, h]
  · intro h
    have he := congrArg (fun S : Subgroup N => S.comap f) h
    simpa only [Subgroup.comap_inf, MonoidHom.comap_range_self, inf_top_eq] using he

/-- The ambient test for relative complete reducibility inside a closed
subgroup S. Representatives must yield the same intersection with S. -/
theorem isRelativelyGCompletelyReducible_restrictToHopfIdeal_iff
    {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
    (hh : H ≤ (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k)) :
    IsRelativelyGCompletelyReducible k (A ⧸ J) (K.restrictToHopfIdeal J)
      (H.comap (hopfQuotientPoints (k := k) J)) ↔
    ∀ d : Cocharacter k K.carrier, CocharFactorsThrough J (K.cocharacter k d) →
      H ≤ dynamicParabolic k A (K.cocharacter k d) →
      ∃ e : Cocharacter k K.carrier, CocharFactorsThrough J (K.cocharacter k e) ∧
        dynamicParabolic k A (K.cocharacter k d) ⊓
            (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) =
          dynamicParabolic k A (K.cocharacter k e) ⊓
            (ClosedSubgroupScheme.ofHopfIdeal k A J).pointsSubgroup (baseSpec k) ∧
        H ≤ dynamicLevi k A (K.cocharacter k e) := by
  let H' := H.comap (hopfQuotientPoints (k := k) J)
  let M := K.restrictToHopfIdeal J
  unfold IsRelativelyGCompletelyReducible
  rw [K.forall_cocharacter_restrictToHopfIdeal J (fun a =>
    H' ≤ dynamicParabolic k (A ⧸ J) a → ∃ e : Cocharacter k M.carrier,
      dynamicParabolic k (A ⧸ J) a = dynamicParabolic k (A ⧸ J) (M.cocharacter k e) ∧
      H' ≤ dynamicLevi k (A ⧸ J) (M.cocharacter k e))]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro hd
  rw [← comap_dynamicParabolic J hd]
  have hm : H'.map (hopfQuotientPoints (k := k) J) = H := by
    unfold H'
    rw [Subgroup.map_comap_eq, hopfQuotientPoints_range, inf_eq_right.mpr hh]
  rw [← Subgroup.map_le_iff_le_comap, hm]
  apply imp_congr_right
  intro _
  rw [K.exists_restricted_cocharacter_iff J (fun e =>
    (dynamicParabolic k A (K.cocharacter k d)).comap (hopfQuotientPoints (k := k) J) =
      dynamicParabolic k (A ⧸ J) e ∧ H' ≤ dynamicLevi k (A ⧸ J) e)]
  apply exists_congr
  intro e
  conv_rhs => rw [← exists_prop]
  apply exists_congr
  intro he
  rw [← comap_dynamicParabolic J he, ← comap_dynamicLevi J he, comap_eq_iff_inf_range_eq,
    hopfQuotientPoints_range, ← Subgroup.map_le_iff_le_comap, hm]

/-- A cocharacter of G comes from the subgroup defined by J exactly
when its comorphism kills J. This tests the entire morphism over k. -/
theorem ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff (c : Cocharacter k (Spec[k] A)) :
    (∃ d : Cocharacter k (ofHopfIdeal k A J).carrier, (ofHopfIdeal k A J).cocharacter k d = c) ↔
      CocharFactorsThrough J c := by
  have he (d : Cocharacter k (Spec[k] (A ⧸ J))) :
      (ofHopfIdeal k A J).cocharacter k d = cocharOfQuotient J d :=
    Cocharacter.ext k (cocharOfQuotient_hom J d).symm
  constructor
  · rintro ⟨d, rfl⟩
    exact (he d).symm ▸ cocharFactorsThrough_cocharOfQuotient_self J d
  · intro h
    exact ⟨_, (he _).trans (cocharOfQuotient_cocharRestrict J c h)⟩

end AlgebraicGeometry.GroupScheme
