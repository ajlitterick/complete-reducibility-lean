import AlgGroups.Structure.Disconnected.FiniteSupplements.Unipotent
import AlgGroups.Structure.Tori.TorusGeneration
import CompleteReducibility.Relative.Actors

/-! # The ambient assumptions and trivial cocharacters in Remark 2.3

Remark 2.3, ambient restriction and the case of a trivial cocharacter set.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups
variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A]

local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

omit [Algebra.FiniteType k A] in
/-- Remark 2.3 for nested reductive ambient groups. The image of I
modulo R defines the same acting group in the smaller ambient group. -/
theorem remark_2_3 (hG : IsReductive k (Spec[k] A))
    (I R : Ideal A) [I.IsHopfIdeal k] [R.IsHopfIdeal k] (hr : R ≤ I)
    (_hK : IsReductive k (Spec[k] (A ⧸ I))) (hS : IsReductive k (Spec[k] (A ⧸ R)))
    (H : ClosedSubgroupScheme (Spec[k] (A ⧸ R))) :
    let _inst := isHopfIdeal_map_mk (k := k) R I
    let Y := (H.pointsSubgroup (baseSpec k)).comap
      ((Spec.mapMulEquiv (R := k) (S := A ⧸ R) (T := k)).toMonoidHom)
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A I)
        ((Y.map (inc R)).map ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) ↔
      IsRelativelyGCompletelyReducible k (A ⧸ R)
        (ClosedSubgroupScheme.ofHopfIdeal k _ (I.map (Ideal.Quotient.mk R)))
        (H.pointsSubgroup (baseSpec k)) := by
  intro inst Y
  have he : Y.map ((Spec.mapMulEquiv (R := k) (S := A ⧸ R) (T := k)).toMonoidHom) = H.pointsSubgroup (baseSpec k) :=
    by
      unfold Y
      apply map_comap_eq_self_of_surjective
      exact Spec.mapMulEquiv.surjective
  have hx : V I ≤ V R := fun x hx => (mem_killSubgroup_iff _ _).mpr fun a ha =>
    (mem_killSubgroup_iff _ _).mp hx a (hr ha)
  have eq : (V I).comap (inc R) = V (I.map (Ideal.Quotient.mk R)) := by
    ext x
    rw [mem_comap,mem_killSubgroup_iff,mem_killSubgroup_iff,killsIdeal_map_mk_iff]
  rw [actor_test hG,restrict_test R _ hx,eq,← actor_test hS,he]

theorem remark_2_3_cocharacters :
    (∀ (c : Cocharacter k (Spec[k] A)) (t : kˣ), cocharEval c t = 1) ↔
      IsUnipotent k (Spec[k] (A ⧸ identityComponentIdeal k A)) := by
  constructor
  · intro h
    rcases torus_or_unipotent (k := k) (A := A) with ⟨I,_,ht,x,hx,hne⟩ | hu
    · have le : (ClosedSubgroupScheme.ofHopfIdeal k A I).pointsSubgroup (baseSpec k) ≤ ⊥ :=
        (torus_points_le_iff_cocharEval I ht.isTorus).mpr fun c _ t => by
          rw [h c t,map_one]; exact one_mem _
      have eq := mem_bot.mp (le ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mpr hx))
      exact (hne (Spec.mapMulEquiv.injective (eq.trans (map_one _).symm))).elim
    · exact hu
  · intro hu c t
    let I := identityComponentIdeal k A
    have hc := cocharFactorsThrough_identityComponentIdeal' c
    have he := eq_one_of_isSemisimplePoint_of_isUnipotentPoint (k := k) (A := A ⧸ I)
      (isSemisimplePoint_cocharEval (k := k) (A := A ⧸ I) (cocharRestrict I c hc) t)
      ((isUnipotent_iff_forall_isUnipotentPoint (k := k) (A := A ⧸ I)).mp hu _)
    rw [← kPointsPullHom_cocharEval_cocharRestrict I c hc,he,map_one]

/-- No reductivity of the actor is required in this case. -/
theorem remark_2_3_unipotent (K : Ideal A) [K.IsHopfIdeal k]
    (hu : IsUnipotent k (Spec[k] ((A ⧸ K) ⧸ identityComponentIdeal k (A ⧸ K))))
    (H : ClosedSubgroupScheme (Spec[k] A)) :
    IsRelativelyGCompletelyReducible k A (ClosedSubgroupScheme.ofHopfIdeal k A K)
      (H.pointsSubgroup (baseSpec k)) := by
  intro c _
  refine ⟨c,rfl,?_⟩
  let d := (ClosedSubgroupScheme.ofHopfIdeal k A K).cocharacter k c
  have hd := (ClosedSubgroupScheme.exists_cocharacter_ofHopfIdeal_iff K d).mp ⟨c,rfl⟩
  intro x _
  obtain ⟨y,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  apply (mem_dynamicLevi_mapMulEquiv_iff k A d y).mpr
  refine (mem_leviSubgroup_iff_commute d y).mpr fun t => ?_
  rw [← kPointsPullHom_cocharEval_cocharRestrict K d hd,
    remark_2_3_cocharacters.mpr hu _ t,map_one,one_mul,mul_one]

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups
