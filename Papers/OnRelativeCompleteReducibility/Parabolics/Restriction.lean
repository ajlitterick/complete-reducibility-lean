import Papers.OnRelativeCompleteReducibility.Opposition.Overgroups

/-!
# Restriction of parabolics, Levis and their unipotent subgroups

The point map from a closed subgroup given by a Hopf ideal is injective.
For a cocharacter of the subgroup, the images of all three point groups
are the corresponding ambient groups intersected with the subgroup.
For reductive subgroups we can therefore compare both signs inside them.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  (I : Ideal A) [I.IsHopfIdeal k] {c d : Cocharacter k (Spec[k] A)}

/-- The inclusion on k-points in the scheme coordinates used by relative CR. -/
noncomputable def hopfQuotientPoints :
    Points (Spec[k] (A ⧸ I)) (baseSpec k) →* Points (Spec[k] A) (baseSpec k) :=
  (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom.comp
    ((kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I)).comp
      (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).symm.toMonoidHom)

theorem hopfQuotientPoints_apply (g : WithConv ((A ⧸ I) →ₐ[k] k)) :
    hopfQuotientPoints (k := k) I (Spec.mapMulEquiv g) =
      Spec.mapMulEquiv (kPointsPullHom (k := k) (Bialgebra.Quotient.mkBialgHom I) g) := by
  unfold hopfQuotientPoints
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]

theorem hopfQuotientPoints_injective : Function.Injective (hopfQuotientPoints (k := k) I) :=
  (Spec.mapMulEquiv (R := k) (S := A) (T := k)).injective.comp
    ((kPointsPullHom_mk_injective (k := k) I).comp
      (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).symm.injective)

theorem hopfQuotientPoints_range : (hopfQuotientPoints (k := k) I).range =
    (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  constructor
  · rintro ⟨y, he⟩
    obtain ⟨u, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).surjective y
    rw [hopfQuotientPoints_apply] at he
    rw [← he]
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr (killsIdeal_kPointsPullHom_mk I u)
  · intro hg
    obtain ⟨x, rfl⟩ := exists_kPointsPullHom_mk_eq I
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).mp hg)
    exact ⟨Spec.mapMulEquiv x, hopfQuotientPoints_apply I x⟩

theorem comap_dynamicParabolic (hc : CocharFactorsThrough I c) :
    (dynamicParabolic k A c).comap (hopfQuotientPoints (k := k) I) =
      dynamicParabolic k (A ⧸ I) (cocharRestrict I c hc) := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).surjective x
  rw [Subgroup.mem_comap, hopfQuotientPoints_apply, ← killsIdeal_parabolic_iff_mem,
    ← killsIdeal_parabolic_iff_mem, ← map_mk_dynamicParabolicIdeal, killsIdeal_map_mk_iff]

theorem comap_dynamicLevi (hc : CocharFactorsThrough I c) :
    (dynamicLevi k A c).comap (hopfQuotientPoints (k := k) I) =
      dynamicLevi k (A ⧸ I) (cocharRestrict I c hc) := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).surjective x
  rw [Subgroup.mem_comap, hopfQuotientPoints_apply, ← killsIdeal_levi_iff_mem,
    ← killsIdeal_levi_iff_mem, ← map_mk_dynamicLeviIdeal, killsIdeal_map_mk_iff]

theorem comap_dynamicUnipotent (hc : CocharFactorsThrough I c) :
    (dynamicUnipotent k A c).comap (hopfQuotientPoints (k := k) I) =
      dynamicUnipotent k (A ⧸ I) (cocharRestrict I c hc) := by
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ I) (T := k)).surjective x
  rw [Subgroup.mem_comap, hopfQuotientPoints_apply, ← killsIdeal_unipotent_iff_mem,
    ← killsIdeal_unipotent_iff_mem, ← map_mk_dynamicUnipotentIdeal, killsIdeal_map_mk_iff]

theorem map_dynamicParabolic_cocharRestrict (hc : CocharFactorsThrough I c) :
    (dynamicParabolic k (A ⧸ I) (cocharRestrict I c hc)).map (hopfQuotientPoints (k := k) I) =
      dynamicParabolic k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
  rw [← comap_dynamicParabolic, Subgroup.map_comap_eq, hopfQuotientPoints_range, inf_comm]

theorem map_dynamicLevi_cocharRestrict (hc : CocharFactorsThrough I c) :
    (dynamicLevi k (A ⧸ I) (cocharRestrict I c hc)).map (hopfQuotientPoints (k := k) I) =
      dynamicLevi k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
  rw [← comap_dynamicLevi, Subgroup.map_comap_eq, hopfQuotientPoints_range, inf_comm]

theorem map_dynamicUnipotent_cocharRestrict (hc : CocharFactorsThrough I c) :
    (dynamicUnipotent k (A ⧸ I) (cocharRestrict I c hc)).map (hopfQuotientPoints (k := k) I) =
      dynamicUnipotent k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) := by
  rw [← comap_dynamicUnipotent, Subgroup.map_comap_eq, hopfQuotientPoints_range, inf_comm]

/-- Commutation is preserved and reflected by restriction. -/
theorem cocharFactorsThrough_dynamicLevi_cocharRestrict_iff
    (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d) :
    CocharFactorsThrough (k := k) (A := A ⧸ I) (dynamicLeviIdeal k (A ⧸ I) (cocharRestrict I c hc))
      (cocharRestrict I d hd) ↔ CocharFactorsThrough (dynamicLeviIdeal k A c) d := by
  rw [← map_mk_dynamicLeviIdeal]
  change Ideal.map (Ideal.Quotient.mk I) (dynamicLeviIdeal k A c) ≤
    RingHom.ker (cocharAlg k (cocharRestrict I d hd)).toRingHom ↔ _
  rw [Ideal.map_le_iff_le_comap]
  constructor
  · intro h a ha
    rw [← cocharAlg_cocharRestrict I d hd]
    exact h ha
  · intro h a ha
    change cocharAlg k (cocharRestrict I d hd) (Ideal.Quotient.mk I a) = 0
    rw [cocharAlg_cocharRestrict]
    exact h a ha

/-- Transfer a parabolic inclusion from a reductive subgroup to the
opposite signs inside that same subgroup. The ambient group is arbitrary. -/
theorem dynamicParabolic_neg_inf_le_iff [IsAlgClosed k]
    (hred : IsReductive k (Spec[k] (A ⧸ I)))
    (hc : CocharFactorsThrough I c) (hd : CocharFactorsThrough I d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c.neg ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
      (baseSpec k) ≤ dynamicParabolic k A d.neg ↔
    dynamicParabolic k A c ⊓ (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup
      (baseSpec k) ≤ dynamicParabolic k A d := by
  rw [← map_dynamicParabolic_cocharRestrict I (CocharFactorsThrough.neg _ hc),
    Subgroup.map_le_iff_le_comap, comap_dynamicParabolic I (CocharFactorsThrough.neg _ hd),
    cocharRestrict_neg I c hc, cocharRestrict_neg I d hd]
  rw [← map_dynamicParabolic_cocharRestrict I hc,
    Subgroup.map_le_iff_le_comap, comap_dynamicParabolic I hd]
  exact dynamicParabolic_neg_le_iff hred
    ((cocharFactorsThrough_dynamicLevi_cocharRestrict_iff I hc hd).mpr hcd)

end AlgebraicGeometry.GroupScheme
