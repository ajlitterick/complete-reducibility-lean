import Papers.OnRelativeCompleteReducibility.Parabolics.Centralizer
import AlgGroups.Structure.Dynamic.CommutingCocharacters
import AlgGroups.Structure.FixedPoints.CentraliserE

/-!
# The centraliser of H in K

H is a subgroup of the ambient point group. Cut out its centraliser
inside K using the sum of the two defining ideals. Over an infinite
field its cocharacters parametrise exactly the allowed representatives
whose ambient Levi contains H. K may be nonreduced.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]

/-- Sums of Hopf ideals allow scheme intersections without a
reducedness assumption. -/
theorem isHopfIdeal_sup (I J : Ideal A) [I.IsHopfIdeal k] [J.IsHopfIdeal k] :
    (I ⊔ J).IsHopfIdeal k := by
  have := isHopfIdeal_map_mk (k := k) I J
  have h := isHopfIdeal_comap_mk (k := k) I (J.map (Ideal.Quotient.mk I))
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker, sup_comm] at h
  exact h

variable (K : ClosedSubgroupScheme (Spec[k] A))
  (H : Subgroup (Points (Spec[k] A) (baseSpec k)))

/-- C_K(H), defined using the equations for centralising the
individual k-points of H. -/
noncomputable def ClosedSubgroupScheme.centralizerOfPoints : ClosedSubgroupScheme (Spec[k] A) :=
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  let J := centraliserSetIdeal k A (Spec.mapMulEquiv ⁻¹' (H : Set _))
  have := isHopfIdeal_sup (k := k) I J
  ClosedSubgroupScheme.ofHopfIdeal k A (I ⊔ J)

theorem ClosedSubgroupScheme.centralizerOfPoints_points :
    (K.centralizerOfPoints H).pointsSubgroup (baseSpec k) =
      K.pointsSubgroup (baseSpec k) ⊓ Subgroup.centralizer (H : Set _) := by
  let I := K.exists_ofHopfIdeal_equiv.choose
  have : I.IsHopfIdeal k := K.exists_ofHopfIdeal_equiv.choose_spec.choose
  let J := centraliserSetIdeal k A (Spec.mapMulEquiv ⁻¹' (H : Set _))
  have := isHopfIdeal_sup (k := k) I J
  obtain ⟨hl, hr⟩ := K.exists_ofHopfIdeal_equiv.choose_spec.choose_spec
  have he : K.pointsSubgroup (baseSpec k) = (ofHopfIdeal k A I).pointsSubgroup (baseSpec k) :=
    le_antisymm (pointsSubgroup_mono hl _) (pointsSubgroup_mono hr _)
  ext x
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  change Spec.mapMulEquiv g ∈ (ofHopfIdeal k A (I ⊔ J)).pointsSubgroup (baseSpec k) ↔ _
  rw [he, Subgroup.mem_inf]
  refine (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (I ⊔ J) g).trans ?_
  rw [CommutingCocharacters.killsIdeal_sup_iff]
  refine and_congr (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I g).symm ?_
  unfold J
  rw [killsIdeal_centraliserSetIdeal_kPoints_iff,
    Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
    rw [← map_mul, ← map_mul, h y hx]
  · intro h y hy
    apply Spec.mapMulEquiv.injective
    rw [map_mul, map_mul, h _ hy]

theorem ClosedSubgroupScheme.exists_cocharacter_centralizerOfPoints_iff [Infinite k]
    (c : Cocharacter k (Spec[k] A)) :
    (∃ e, (K.centralizerOfPoints H).cocharacter k e = c) ↔
      (∃ d, K.cocharacter k d = c) ∧ H ≤ dynamicLevi k A c := by
  rw [le_dynamicLevi_iff_cocharEval_mem_centralizer]
  constructor
  · rintro ⟨e, rfl⟩
    have h := mapMulEquiv_cocharEval_mem (K.centralizerOfPoints H) e
    rw [centralizerOfPoints_points] at h
    exact ⟨K.exists_cocharacter_of_eval_mem _ fun t => (h t).1, fun t => (h t).2⟩
  · rintro ⟨⟨d, rfl⟩, hd⟩
    apply ClosedSubgroupScheme.exists_cocharacter_of_eval_mem
    rw [centralizerOfPoints_points]
    exact fun t => ⟨mapMulEquiv_cocharEval_mem K d t, hd t⟩

end AlgebraicGeometry.GroupScheme
