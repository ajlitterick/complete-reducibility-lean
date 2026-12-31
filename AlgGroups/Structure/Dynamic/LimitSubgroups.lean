/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.OppositeLimits
import AlgGroups.Structure.Dynamic.NestedLevis
import AlgGroups.Structure.Dynamic.ParabolicIntersection
import AlgGroups.Structure.Dynamic.CommutingCocharacters

/-! # Limits in closed subgroups and commuting Levi subgroups -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

section General

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
  {K : ClosedSubgroupScheme (Spec[R] A)}
  {P H : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- On a conjugated Levi, the limit is conjugation back by the
unipotent element. -/
theorem limitMap_eq_conj_of_mem_conj_levi (c : Cocharacter R (Spec[R] A))
    (x : dynamicParabolic R A c) {u : Points (Spec[R] A) (baseSpec R)}
    (hu : u ∈ dynamicUnipotent R A c)
    (hx : u⁻¹ * x.val * u ∈ dynamicLevi R A c) :
    limitMap R A c x = u⁻¹ * x.val * u := by
  obtain ⟨hp, h1⟩ := (mem_dynamicUnipotent_iff R A c u).mp hu
  let v : dynamicParabolic R A c := ⟨u, hp⟩
  have hv : limitMap R A c v = 1 := h1
  have he := limitMap_eq_self_of_mem_dynamicLevi c (v⁻¹ * x * v) hx
  rw [map_mul, map_mul, map_inv, hv, inv_one, one_mul, mul_one] at he
  exact he

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {H P Q S : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Limits stay in a closed subgroup scheme containing the entire orbit.
Neither the ambient group nor the subgroup has to be reductive. -/
theorem limitMap_mem_pointsSubgroup_of_conj (c : Cocharacter k (Spec[k] A))
    (x : dynamicParabolic k A c)
    (h : ∀ t : kˣ, let a := Spec.mapMulEquiv (cocharEval (k := k) c t)
      a * x.val * a⁻¹ ∈ K.pointsSubgroup (baseSpec k)) :
    limitMap k A c x ∈ K.pointsSubgroup (baseSpec k) := by
  obtain ⟨I, hI, h₁, h₂⟩ := ClosedSubgroupScheme.exists_ofHopfIdeal_equiv K
  obtain ⟨g, hg⟩ := x
  obtain ⟨y, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective g
  obtain ⟨z, hz, he⟩ := CommutingCocharacters.limitMap_mapMulEquiv k A c y
    ((mem_dynamicParabolic_mapMulEquiv_iff k A _ _).mp hg)
  rw [he]
  refine ClosedSubgroupScheme.pointsSubgroup_mono h₂ _
    ((mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal I z).mpr
      (BMR.killsIdeal_limit_of_conj c I hz fun t => ?_))
  rw [← mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal]
  change Spec.mapMulEquiv _ ∈ _
  rw [map_mul, map_mul, map_inv]
  exact ClosedSubgroupScheme.pointsSubgroup_mono h₁ _ (h t)

theorem limitMap_mem_pointsSubgroup_of_mem (c : Cocharacter k (Spec[k] A))
    (x : dynamicParabolic k A c)
    (hc : ∀ t : kˣ, Spec.mapMulEquiv (cocharEval (k := k) c t) ∈ K.pointsSubgroup (baseSpec k))
    (hx : x.val ∈ K.pointsSubgroup (baseSpec k)) :
    limitMap k A c x ∈ K.pointsSubgroup (baseSpec k) :=
  limitMap_mem_pointsSubgroup_of_conj c x fun t => mul_mem (mul_mem (hc t) hx) (inv_mem (hc t))

/-- Retraction onto L(c) preserves any subgroup that contains U(c). -/
theorem limitMap_mem_of_unipotent_le {R : Type u} [CommRing R] {B : Type u} [CommRing B]
    [HopfAlgebra R B] (c : Cocharacter R (Spec[R] B)) (x : dynamicParabolic R B c)
    {D : Subgroup (Points (Spec[R] B) (baseSpec R))} (hD : dynamicUnipotent R B c ≤ D)
    (hx : x.val ∈ D) : limitMap R B c x ∈ D := by
  have ht := D.mul_mem hx (D.inv_mem (hD (inv_limitMap_mul_mem_dynamicUnipotent c x)))
  simpa only [mul_inv_rev, inv_inv, mul_inv_cancel_left] using ht

/-- Commuting cocharacters give a limit retraction preserving the second Levi. -/
theorem limitMap_mem_levi_of_commute {c d : Cocharacter k (Spec[k] A)}
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d)
    (x : dynamicParabolic k A c) (hx : x.val ∈ dynamicLevi k A d) :
    limitMap k A c x ∈ dynamicLevi k A d := by
  rw [← dynamicLeviScheme_pointsSubgroup] at hx ⊢
  refine limitMap_mem_pointsSubgroup_of_mem c x (fun t => ?_) hx
  rw [dynamicLeviScheme_pointsSubgroup, ← killsIdeal_levi_iff_mem]
  exact (cocharFactorsThrough_iff_forall_cocharEval _ _).mp hd.levi_symm t

end AlgebraicGeometry.GroupScheme
