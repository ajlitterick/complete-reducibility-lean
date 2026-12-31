import AlgGroups.Structure.Rationality.IntermediateField
import CompleteReducibility.LinearlyReductiveSubgroupCR
import CompleteReducibility.Relative.Descent.ScalarExtension
import CompleteReducibility.Relative.Rationality.Descent.Compatibility

/-! # Simultaneously aligning rational cocharacters -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A] [IsAlgClosed k] [Algebra.FiniteType F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {c d : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))
local notation "φ" => BialgEquiv.symm (towerEquiv F E k A)
local notation "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

private theorem align_levi (hG : IsReductive k (Spec[k] Gr)) (hc : RationalIn F K c)
    (hd : RationalIn F K d) (he : dynamicParabolic k Gr c = dynamicParabolic k Gr d) :
    ∃ x : Pt, Spec.mapMulEquiv x ∈ rationalPoints F k A ∧
      x ∈ algPoints (A := Gr) (K.pointsSubgroup (baseSpec k)) ∧ x ∈ uniSubgroup k k c ∧
      dynamicLevi k Gr d ≤ dynamicLevi k Gr (cocharConj x c) := by
  have hw : RationalWitness F K (dynamicParabolic k Gr c) (dynamicLevi k Gr d) :=
    ⟨d,hd,he,le_rfl⟩
  obtain ⟨g,hg,hk,hu,hl⟩ := hw.exists_conjugator hG hc
  obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective g
  exact ⟨x,hg,hk,(mem_dynamicUnipotent_mapMulEquiv_iff k Gr c x).mp hu,
    fun b hb => (mem_dynamicLevi_conj_iff k Gr _ _ b).mpr (hl b hb)⟩

private theorem align_ground (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : RationalIn F K c)
    (hd : RationalIn F K d) :
    ∃ x y : Pt, Spec.mapMulEquiv x ∈ rationalPoints F k A ∧
      x ∈ algPoints (A := Gr) (K.pointsSubgroup (baseSpec k)) ∧ x ∈ uniSubgroup k k c ∧
      Spec.mapMulEquiv y ∈ rationalPoints F k A ∧
      y ∈ algPoints (A := Gr) (K.pointsSubgroup (baseSpec k)) ∧ y ∈ uniSubgroup k k d ∧
      CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharConj x c)) (cocharConj y d) := by
  obtain ⟨a,b,ha,hb,he,he',hab⟩ :=
    IsRationalParabolic.compatible hG hK hf (P := dynamicParabolic k Gr c)
      (Q := dynamicParabolic k Gr d) ⟨c,hc,rfl⟩ ⟨d,hd,rfl⟩
  obtain ⟨x,hx,hxK,hxU,hxL⟩ := align_levi hG hc ha he
  obtain ⟨y,hy,hyK,hyU,hyL⟩ := align_levi hG hd hb he'
  have h := (cocharFactorsThrough_dynamicLevi_of_le hxL hab).levi_symm
  exact ⟨x,y,hx,hxK,hxU,hy,hyK,hyU,(cocharFactorsThrough_dynamicLevi_of_le hyL h).levi_symm⟩

omit [IsAlgClosed k] [Algebra.FiniteType F A] in
private theorem recover_adjustment (x : WithConv (Ge →ₐ[k] k))
    (hx : Spec.mapMulEquiv x ∈ rationalPoints E k (E ⊗[F] A))
    (hk : x ∈ algPoints (A := Ge) ((extendedActor E K).pointsSubgroup (baseSpec k)))
    (hu : x ∈ uniSubgroup (A := Ge) k k (transferCochar (A := Gr) (B := Ge) φ c)) :
    ∃ u ∈ pointsOver E K, u ∈ uniSubgroup k k c ∧
      kPointsPullHom (k := k) (φ).toBialgHom u = x := by
  obtain ⟨z,hz⟩ := (transferPoints_bijective φ).2 (Spec.mapMulEquiv x)
  obtain ⟨u,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).surjective z
  have he : kPointsPullHom (k := k) (φ).toBialgHom u = x :=
    Spec.mapMulEquiv.injective ((affinePoints_apply _ _).symm.trans hz)
  refine ⟨u,mem_pointsOver.mpr ⟨?_,(rationalPointAt_iff E u).mpr (hz.symm ▸ hx)⟩,
    (kPointsPullHom_mem_uniSubgroup_cocharPush_iff (φ).surjective c u).mp (he.symm ▸ hu),he⟩
  change Spec.mapMulEquiv x ∈ (extendedActor E K).pointsSubgroup (baseSpec k) at hk
  rw [extendedActor,transferActor_points,← hz,mem_map_iff_mem (transferPoints_bijective φ).1] at hk
  exact hk

theorem YIn.align (hG : IsReductive k (Spec[k] Gr)) (hK : K.IsReductive k)
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) (hc : YIn E K c)
    (hd : YIn E K d) :
    ∃ x ∈ pointsOver E K, x ∈ uniSubgroup k k c ∧
    ∃ y ∈ pointsOver E K, y ∈ uniSubgroup k k d ∧
      CocharFactorsThrough (dynamicLeviIdeal k Gr (cocharConj x c)) (cocharConj y d) := by
  obtain ⟨x,y,hx,hxK,hxU,hy,hyK,hyU,h⟩ := align_ground (F := E) (k := k)
    (A := E ⊗[F] A) (K := extendedActor E K) (reductive_extended E hG) hK
    (defined_extendedActor E hf) (yIn_iff.mp hc) (yIn_iff.mp hd)
  obtain ⟨u,hu,huU,rfl⟩ := recover_adjustment (K := K) (c := c) x hx hxK hxU
  obtain ⟨v,hv,hvU,rfl⟩ := recover_adjustment (K := K) (c := d) y hy hyK hyU
  refine ⟨u,hu,huU,v,hv,hvU,?_⟩
  simp only [transferCochar, ← WeightFiltration.cocharPush_cocharConj,
    cocharFactorsThrough_iff_forall_cocharEval, ← kPointsPullHom_cocharEval,
    killsIdeal_levi_iff, kPointsPullHom_mem_leviSubgroup_cocharPush_iff (φ).toBialgHom (φ).surjective] at h
  simp only [cocharFactorsThrough_iff_forall_cocharEval, killsIdeal_levi_iff]
  exact h

end AlgebraicGeometry.GroupScheme
