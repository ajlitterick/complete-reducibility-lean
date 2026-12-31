import AlgGroups.Structure.Morphisms.AffinePoints
import AlgGroups.Structure.Subgroups.NestedPoints
import AlgGroups.Structure.Subgroups.ReducedNormaliser

/-! # Transporting normalisers and kernels between point models

Identify the reduced normaliser and the quotient data of Lemma 3.1
with the point maps in Remark 2.2.
-/
open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme
variable {k A B : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)
local notation:max "V" I:max => killSubgroup (k := k) I
local notation:max "mkH" I:max => Bialgebra.Quotient.mkBialgHom (R := k) I
local notation:max "pull" f:max => kPointsPullHom (k := k) f
local notation:max "inc" I:max => pull (mkH I)

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
theorem transport_image (f : B →ₐc[k] A) (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    (((H.comap ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)).map (pull f)).map
        ((Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom)) = H.map (affinePoints f) := by
  have he : ((Spec.mapMulEquiv (R := k) (S := B) (T := k)).toMonoidHom).comp (pull f) =
      (affinePoints f).comp ((Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom) := by
    apply MonoidHom.ext
    intro x
    exact (affinePoints_apply f x).symm
  rw [Subgroup.map_map,he,← Subgroup.map_map,
    Subgroup.map_comap_eq_self_of_surjective (show
      Function.Surjective (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom from
        Spec.mapMulEquiv.surjective)]

omit [IsAlgClosed k] [Algebra.FiniteType k A] [Algebra.FiniteType k B] in
theorem transport_surjective (f : B →ₐc[k] A) (hs : Function.Surjective (pull f)) :
    Function.Surjective (affinePoints f) := by
  intro y
  obtain ⟨z,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := B) (T := k)).surjective y
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨_,affinePoints_apply f x⟩

theorem component_ideal (K : Ideal A) [K.IsHopfIdeal k] [_root_.IsReduced (A ⧸ K)] :
    (ClosedSubgroupScheme.ofHopfIdeal k A K).identityComponentIdeal k A =
      (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K) := by
  have he : ((ClosedSubgroupScheme.ofHopfIdeal k A K).pointsSubgroup (baseSpec k)).comap
      (affinePointsEquiv (R := k) (A := A) (T := k)).toMonoidHom = V K := by
    ext x
    exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal K x).trans (mem_killSubgroup_iff K x).symm
  have same (J : Ideal A) [J.IsHopfIdeal k] (h : J = K) :
      (identityComponentIdeal k (A ⧸ J)).comap (Ideal.Quotient.mk J) =
        (identityComponentIdeal k (A ⧸ K)).comap (Ideal.Quotient.mk K) := by subst J; rfl
  unfold ClosedSubgroupScheme.identityComponentIdeal
  apply same
  rw [he,vanishingIdeal_killSubgroup]

variable (I : Ideal A) [I.IsHopfIdeal k] [IsDomain (A ⧸ I)]
local notation "Rₙ" => vanishingIdeal k A (normaliserPoints k I)
local notation "X₀" => ClosedSubgroupScheme.pointsSubgroup (ClosedSubgroupScheme.ofHopfIdeal k A I) (baseSpec k)

theorem transport_normaliser :
    (affinePoints (mkH Rₙ)).range = normalizer X₀ := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  ext z
  obtain ⟨x,rfl⟩ := e.surjective z
  have hr : e x ∈ (affinePoints (mkH Rₙ)).range ↔ x ∈ normaliserPoints k I := by
    conv_rhs => rw [← (reduced_normaliser I).2, ← inc_range]
    constructor
    · rintro ⟨y,hy⟩
      obtain ⟨w,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ Rₙ) (T := k)).surjective y
      rw [affinePoints_apply] at hy
      exact ⟨w,e.injective hy⟩
    · rintro ⟨y,rfl⟩
      exact ⟨_,affinePoints_apply (mkH Rₙ) y⟩
  rw [hr,mem_normaliserPoints_iff]
  constructor
  · intro h
    rw [mem_normalizer_iff]
    intro y
    obtain ⟨w,rfl⟩ := e.surjective y
    have pt (z : Pt A) : e z ∈ X₀ ↔ KillsIdeal k A I z :=
      mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I z
    rw [← map_inv,← map_mul,← map_mul,pt,pt]
    exact ⟨fun hw => (h w hw).1,fun hw => by simpa [mul_assoc] using (h _ hw).2⟩
  · intro h w hw
    have h₁ := (mem_normalizer_iff.mp h (e w)).mp
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I w).mpr hw)
    have h₂ := (mem_normalizer_iff''.mp h (e w)).mp
      ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I w).mpr hw)
    rw [← map_inv,← map_mul,← map_mul] at h₁ h₂
    exact ⟨(mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mp h₁,
      (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I _).mp h₂⟩

omit [Algebra.FiniteType k B] in
theorem transport_kernel (π : B →ₐc[k] (A ⧸ Rₙ))
    (hk : (pull π).ker = (centraliserPoints k I).comap (inc Rₙ)) :
    (affinePoints π).ker = (centralizer X₀).comap (affinePoints (mkH Rₙ)) := by
  let e := Spec.mapMulEquiv (R := k) (S := A) (T := k)
  ext y
  obtain ⟨z,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A ⧸ Rₙ) (T := k)).surjective y
  rw [MonoidHom.mem_ker,affinePoints_apply,map_eq_one_iff _ Spec.mapMulEquiv.injective,
    ← MonoidHom.mem_ker,hk,mem_comap,mem_comap,affinePoints_apply,
    mem_centraliserPoints_iff,mem_centralizer_iff]
  constructor
  · intro h w hw
    obtain ⟨x,rfl⟩ := e.surjective w
    have he := (mul_inv_eq_iff_eq_mul.mp
      (h x ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I x).mp hw))).symm
    exact (map_mul e _ _).symm.trans ((congrArg e he).trans (map_mul e _ _))
  · intro h x hx
    have he := h (e x) ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I x).mpr hx)
    apply mul_inv_eq_iff_eq_mul.mpr
    apply e.injective
    rw [map_mul,map_mul]
    exact he.symm

end AlgebraicGeometry.GroupScheme
