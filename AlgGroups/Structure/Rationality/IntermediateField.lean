import AlgGroups.Structure.Dynamic.MinimalParabolic
import AlgGroups.Structure.Dynamic.ParabolicSums
import AlgGroups.Structure.Rationality.Arithmetic
import AlgGroups.Structure.Rationality.FiltrationRestriction
import AlgGroups.Structure.Rationality.ScalarExtension

/-! # Rational cocharacters in a fixed geometric group -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {c d e : Cocharacter k (Spec[k] (k ⊗[F] A))}
local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))
local notation "φ" => BialgEquiv.symm (towerEquiv F E k A)
local notation "Pt" => WithConv ((k ⊗[F] A) →ₐ[k] k)

variable (E) in
def YIn (K : ClosedSubgroupScheme (Spec[k] Gr)) (c : Cocharacter k (Spec[k] Gr)) : Prop :=
  RationalAt E c ∧ c.hom ∈ K.pointsSubgroup (Gm k)

variable (E) in
noncomputable def pointsOver (K : ClosedSubgroupScheme (Spec[k] Gr)) : Subgroup Pt :=
  algPoints (A := Gr) (K.pointsSubgroup (baseSpec k)) ⊓
    (rationalPoints E k (E ⊗[F] A)).comap ((transferPoints (A := Gr) (B := Ge) φ).comp
      (Spec.mapMulEquiv (R := k) (S := Gr) (T := k)).toMonoidHom)

theorem mem_pointsOver {x : Pt} :
    x ∈ pointsOver E K ↔ x ∈ algPoints (A := Gr) (K.pointsSubgroup (baseSpec k)) ∧
      RationalPointAt E x :=
  and_congr_right' (rationalPointAt_iff E x).symm

variable [IsAlgClosed k]

theorem yIn_iff :
    YIn E K c ↔ RationalIn (k := k) (A₀ := E ⊗[F] A) E (transferActor φ K)
      (transferCochar (A := Gr) (B := Ge) φ c) :=
  and_congr (rationalAt_iff E c) (transferCochar_mem φ K c).symm

theorem YIn.conj (hc : YIn E K c) {x : Pt} (hx : x ∈ pointsOver E K) :
    YIn E K (cocharConj x c) := by
  apply yIn_iff.mpr
  rw [transferCochar, WeightFiltration.cocharPush_cocharConj]
  have h := (mem_pointsOver.mp hx).1
  have hr := (rationalPointAt_iff E x).mp (mem_pointsOver.mp hx).2
  rw [transferPoints, affinePoints_apply] at hr
  apply (yIn_iff.mp hc).conj hr
  rw [transferActor_points]
  exact ⟨_,h,affinePoints_apply _ _⟩

theorem YIn.combine (hc : YIn E K c) (hd : YIn E K d) {m n : ℤ}
    (he : ∀ t : kˣ, cocharEval (k := k) e t =
      cocharEval (k := k) c t ^ m * cocharEval (k := k) d t ^ n) :
    YIn E K e := by
  apply yIn_iff.mpr
  apply (yIn_iff.mp hc).combine (yIn_iff.mp hd) (m := m) (n := n)
  intro t
  simp only [transferCochar, ← kPointsPullHom_cocharEval, he, map_mul, map_zpow]

theorem YIn.inf [Algebra.FiniteType F A] (hc : YIn E K c) (hd : YIn E K d)
    (hcd : CocharFactorsThrough (dynamicLeviIdeal k Gr c) d) :
    ∃ f : Cocharacter k (Spec[k] Gr), YIn E K f ∧
      dynamicLevi k Gr f = dynamicLevi k Gr c ⊓ dynamicLevi k Gr d := by
  obtain ⟨a,rfl⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr hc.2
  obtain ⟨b,rfl⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr hd.2
  obtain ⟨m,hm⟩ := exists_relative_cocharacter_nsmul_add a b hcd
  obtain ⟨f,hf,_,hl⟩ := hm m le_rfl
  refine ⟨_,hc.combine hd (e := K.cocharacter k f) (m := m) (n := 1) (fun t => ?_),hl⟩
  rw [hf, zpow_natCast, zpow_one]

variable (E K) in
theorem exists_minimal_yIn [Algebra.FiniteType F A] :
    ∃ c : Cocharacter k (Spec[k] Gr), YIn E K c ∧
      ∀ d : Cocharacter k (Spec[k] Gr), YIn E K d →
        CocharFactorsThrough (dynamicLeviIdeal k Gr c) d →
        dynamicLevi k Gr c ≤ dynamicLevi k Gr d := by
  have := Algebra.FiniteType.isNoetherianRing k Gr
  let D := {P | ∃ d : Cocharacter k (Spec[k] Gr), YIn E K d ∧ P = dynamicLevi k Gr d}
  have ht : ∃ P, Minimal (· ∈ D) P := by
    refine exists_minimal_of_closed_points (fun P hP => ?_) ?_
    · obtain ⟨a,_,rfl⟩ := hP
      exact ⟨dynamicLeviIdeal k Gr a, fun g => killsIdeal_levi_iff_mem a g⟩
    · have h0 := rationalIn_trivial (K := K) (F := F)
      refine ⟨_,_,⟨?_,h0.2⟩,rfl⟩
      obtain ⟨a,ha⟩ := h0.1
      rw [← ha]
      intro y n
      rw [cocharAlg_cocharExt_one_tmul,laurentMap_coeff]
      exact ⟨algebraMap F E _,IsScalarTower.algebraMap_apply F E k _⟩
  obtain ⟨P,hP⟩ := ht
  obtain ⟨a,ha,rfl⟩ := hP.prop
  refine ⟨a,ha,fun d hd had => ?_⟩
  obtain ⟨f,hf,he⟩ := ha.inf hd had
  exact (hP.2 ⟨f,hf,he.symm⟩ inf_le_left).trans inf_le_right

end AlgebraicGeometry.GroupScheme
