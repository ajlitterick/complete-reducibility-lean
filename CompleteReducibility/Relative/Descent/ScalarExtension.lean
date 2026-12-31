import AlgGroups.Structure.FixedPoints.CentraliserE
import AlgGroups.Structure.Rationality.ScalarExtension
import CompleteReducibility.Relative.Descent.Witness

/-! # Relative complete reducibility after extension of the ground field -/

open CategoryTheory AlgebraicGeometry WithConv Subgroup
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

section Transport

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  [CommRing B] [HopfAlgebra k B] (e : B ≃ₐc[k] A)

variable [IsAlgClosed k]

theorem transfer_witness (K : ClosedSubgroupScheme (Spec[k] A)) (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (c : Cocharacter k (Spec[k] A)) :
    HasRelativeLeviContaining k B (transferActor e K)
      (dynamicParabolic k B (transferCochar e c)) (H.map (transferPoints (A := A) (B := B) e)) ↔
      HasRelativeLeviContaining k A K (dynamicParabolic k A c) H := by
  have eq (d : Cocharacter k (Spec[k] A)) :
      dynamicParabolic k B (transferCochar e c) = dynamicParabolic k B (transferCochar e d) ↔
      dynamicParabolic k A c = dynamicParabolic k A d := by
    constructor
    · intro h
      ext x
      rw [← transferPoints_mem_par e c x, ← transferPoints_mem_par e d x, h]
    · intro h
      ext y
      obtain ⟨x,rfl⟩ := (transferPoints_bijective e).2 y
      rw [transferPoints_mem_par, transferPoints_mem_par, h]
  constructor
  · rintro ⟨a, hp, hl⟩
    have ha := ((transferActor e K).exists_cocharacter_iff_hom_mem _).mp ⟨a, rfl⟩
    let d := transferCochar e.symm ((transferActor e K).cocharacter k a)
    have hd := transferCochar_cancel e.symm ((transferActor e K).cocharacter k a)
    change transferCochar e d = _ at hd
    rw [← hd] at ha hp hl
    obtain ⟨b, he⟩ := (K.exists_cocharacter_iff_hom_mem _).mpr ((transferCochar_mem e K d).mp ha)
    rw [← he] at hp hl
    refine ⟨b, (eq _).mp hp, fun x hx => ?_⟩
    exact (transferPoints_mem_levi e _ x).mp (hl ⟨x, hx, rfl⟩)
  · rintro ⟨a, hp, hl⟩
    have ha := (K.exists_cocharacter_iff_hom_mem _).mp ⟨a, rfl⟩
    obtain ⟨b,hb⟩ := ((transferActor e K).exists_cocharacter_iff_hom_mem _).mpr
      ((transferCochar_mem e K _).mpr ha)
    refine ⟨b, by rw [hb]; exact (eq _).mpr hp, ?_⟩
    rw [hb]
    rintro _ ⟨x, hx, rfl⟩
    exact (transferPoints_mem_levi e _ x).mpr (hl hx)

end Transport


variable {F E k A : Type u} [Field F] [Field E] [Field k]
  [Algebra F E] [Algebra F k] [Algebra E k] [IsScalarTower F E k]
  [CommRing A] [HopfAlgebra F A]
  {K : ClosedSubgroupScheme (Spec[k] (k ⊗[F] A))}
  {H : Subgroup (Points (Spec[k] (k ⊗[F] A)) (baseSpec k))}

local notation:max "Gr" => (k ⊗[F] A)
local notation:max "Ge" => (k ⊗[E] (E ⊗[F] A))
local notation "φ" => BialgEquiv.symm (towerEquiv F E k A)

variable (E) in
/-- The acting group in the coordinates over E. -/
noncomputable abbrev extendedActor (K : ClosedSubgroupScheme (Spec[k] Gr)) :
    ClosedSubgroupScheme (Spec[k] Ge) := transferActor φ K

variable (E) in
theorem defined_extendedActor (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k))) :
    IsDefinedOver E ((extendedActor E K).pointsSubgroup (baseSpec k)) := by
  rw [extendedActor, transferActor_points]
  exact defined_in_tower E hf

variable (E) in
theorem defined_extendedCentralizer
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _))) :
    IsDefinedOver E ((extendedActor E K).pointsSubgroup (baseSpec k) ⊓
      centralizer (extendedSubgroup E H : Set _)) := by
  have hb := defined_in_tower E hB
  rw [Subgroup.map_inf _ _ _ (transferPoints_bijective φ).1, transfer_centralizer _ (transferPoints_bijective φ)] at hb
  rw [extendedActor, transferActor_points]
  exact hb

variable (E) in
/-- The purely geometric part of the test, with the field of definition
only imposed on the testing cocharacter. -/
def GeometricWitnessTest (K : ClosedSubgroupScheme (Spec[k] Gr))
    (H : Subgroup (Points (Spec[k] Gr) (baseSpec k))) : Prop :=
  ∀ c : Cocharacter k (Spec[k] Gr), RationalAt E c → c.hom ∈ K.pointsSubgroup (Gm k) →
    H ≤ dynamicParabolic k Gr c → HasRelativeLeviContaining k Gr K (dynamicParabolic k Gr c) H

variable [IsAlgClosed k] [Algebra.FiniteType F A]

variable (E) in
theorem reductive_extended (hG : IsReductive k (Spec[k] Gr)) :
    IsReductive k (Spec[k] Ge) := by
  have := isReduced_of_isReductive hG
  have : _root_.IsReduced Ge := isReduced_of_injective
    (φ).toAlgEquiv.toRingEquiv.toRingHom (φ).injective
  exact isReductive_of_bialgEquiv φ hG

variable (E) in
theorem extended_test_iff (hG : IsReductive k (Spec[k] Gr))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _))) :
    IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := E ⊗[F] A) E
      (extendedActor (F := F) (k := k) (A := A) E K) (extendedSubgroup (F := F) (k := k) (A := A) E H) ↔
      GeometricWitnessTest E K H := by
  refine (rational_iff_geometric_witness (F := E) (k := k) (A := E ⊗[F] A)
    (K := extendedActor E K) (H := extendedSubgroup E H) (reductive_extended E hG)
    (defined_extendedActor (K := K) E hf) (defined_extendedCentralizer (K := K) (H := H) E hB)).trans ?_
  constructor
  · intro h c hr hc hp
    apply (transfer_witness φ K H c).mp
    apply h _ ⟨(rationalAt_iff E c).mp hr, (transferCochar_mem φ K c).mpr hc⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (transferPoints_mem_par φ c x).mpr (hp hx)
  · intro h d hd hp
    obtain ⟨c,rfl⟩ : ∃ c : Cocharacter k (Spec[k] Gr), transferCochar φ c = d :=
      ⟨_, transferCochar_cancel (towerEquiv F E k A) d⟩
    apply (transfer_witness φ K H c).mpr
    apply h c ((rationalAt_iff E c).mpr hd.1) ((transferCochar_mem φ K c).mp hd.2)
    exact fun x hx => (transferPoints_mem_par φ c x).mp (hp ⟨x, hx, rfl⟩)

/-- Descent of relative complete reducibility under scalar extension. -/
theorem descent_over_extension (hG : IsReductive k (Spec[k] Gr))
    (hf : IsDefinedOver F (K.pointsSubgroup (baseSpec k)))
    (hB : IsDefinedOver F (K.pointsSubgroup (baseSpec k) ⊓ centralizer (H : Set _)))
    (h : IsRelativelyGCompletelyReducibleOver (k := k) (A₀ := E ⊗[F] A) E
      (extendedActor (F := F) (k := k) (A := A) E K) (extendedSubgroup (F := F) (k := k) (A := A) E H)) :
    IsRelativelyGCompletelyReducibleOver F K H := by
  apply (rational_iff_geometric_witness hG hf hB).mpr
  rintro c ⟨⟨d,rfl⟩,hc⟩ hp
  apply (extended_test_iff E hG hf hB).mp h _ _ hc hp
  intro a n
  rw [cocharAlg_cocharExt_one_tmul, laurentMap_coeff]
  exact ⟨algebraMap F E _, IsScalarTower.algebraMap_apply F E k _⟩

end AlgebraicGeometry.GroupScheme
