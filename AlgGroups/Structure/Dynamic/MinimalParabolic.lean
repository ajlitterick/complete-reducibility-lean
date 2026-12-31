/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.LeviIntersection

/-! # Minimal parabolics and the Levi retraction -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

/-- Projection to L(c) cancels U(c) in a join. No normality assumption
on M inside the Levi is required. -/
theorem sup_dynamicUnipotent_inf_dynamicLevi
    {R : Type u} [CommRing R] {A : Type u} [CommRing A] [HopfAlgebra R A]
    (c : Cocharacter R (Spec[R] A)) {M : Subgroup (Points (Spec[R] A) (baseSpec R))}
    (hm : M ≤ dynamicLevi R A c) :
    (M ⊔ dynamicUnipotent R A c) ⊓ dynamicLevi R A c = M := by
  refine le_antisymm ?_ (le_inf le_sup_left hm)
  have hle : M ⊔ dynamicUnipotent R A c ≤
      (M.comap (limitMap R A c)).map (dynamicParabolic R A c).subtype := by
    apply sup_le
    · intro x hx
      let p : dynamicParabolic R A c := ⟨x, dynamicLevi_le_dynamicParabolic R A c (hm hx)⟩
      refine ⟨p, ?_, rfl⟩
      change limitMap R A c p ∈ M
      rw [limitMap_eq_self_of_mem_dynamicLevi c p (hm hx)]
      exact hx
    · intro x hx
      obtain ⟨hp, hu⟩ := (mem_dynamicUnipotent_iff R A c x).mp hx
      exact ⟨⟨x, hp⟩, Subgroup.mem_comap.mpr (hu.symm ▸ M.one_mem), rfl⟩
  rintro x ⟨hx, hl⟩
  obtain ⟨p, hp, rfl⟩ := hle hx
  change limitMap R A c p ∈ M at hp
  rw [limitMap_eq_self_of_mem_dynamicLevi c p hl] at hp
  exact hp

section Noetherian

variable {k : Type u} [CommRing k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- Minimise any nonempty family of subgroups cut out by equations on
points. Compare their vanishing ideals to avoid a density or smoothness
hypothesis. Neither finite type nor a base field is required. -/
theorem exists_minimal_of_closed_points [IsNoetherianRing A]
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ P ∈ D, ∃ J : Ideal A, ∀ g : WithConv (A →ₐ[k] k),
      KillsIdeal k A J g ↔ Spec.mapMulEquiv g ∈ P)
    (hne : D.Nonempty) : ∃ P, Minimal (· ∈ D) P := by
  let I : Subgroup (Points (Spec[k] A) (baseSpec k)) → Ideal A := fun P => {
    carrier := {a : A | ∀ g : WithConv (A →ₐ[k] k), Spec.mapMulEquiv g ∈ P → g.ofConv a = 0}
    add_mem' := fun ha hb g hg => by rw [map_add, ha g hg, hb g hg, add_zero]
    zero_mem' := fun g _ => map_zero _
    smul_mem' := fun c a ha g hg => by rw [smul_eq_mul, map_mul, ha g hg, mul_zero] }
  obtain ⟨J, hJ⟩ := WellFoundedGT.exists_maximal inferInstance (I '' D) (hne.image I)
  obtain ⟨P, hp, rfl⟩ := hJ.prop
  refine ⟨P, hp, ?_⟩
  intro Q hq hle
  have hv : I Q ≤ I P := hJ.2 ⟨Q, hq, rfl⟩ (fun _ hf g hg => hf g (hle hg))
  obtain ⟨J, he⟩ := hD Q hq
  intro x hx
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A) (T := k)).surjective x
  refine (he g).mp fun a ha => ?_
  exact hv (show a ∈ I Q from fun t ht => (he t).mpr ht a ha) g hx

/-- A nonempty family of R-parabolic point groups has a minimal member. -/
theorem exists_minimal_of_isRParabolic [IsNoetherianRing A]
    {D : Set (Subgroup (Points (Spec[k] A) (baseSpec k)))}
    (hD : ∀ P ∈ D, IsRParabolic k A P) (hne : D.Nonempty) :
    ∃ P, Minimal (· ∈ D) P := by
  refine exists_minimal_of_closed_points (fun P hp => ?_) hne
  obtain ⟨c, rfl⟩ := hD P hp
  refine ⟨dynamicParabolicIdeal k A c, fun g => ?_⟩
  rw [killsIdeal_parabolic_iff, mem_dynamicParabolic_mapMulEquiv_iff]

end Noetherian

variable {k : Type u} [Field k] [IsAlgClosed k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {K : ClosedSubgroupScheme (Spec[k] A)}
  {P Q H : Subgroup (Points (Spec[k] A) (baseSpec k))}

/-- The intersection is always contained in the parabolic for
m c + d with m large, even without a common Borel. -/
theorem dynamicParabolic_inf_le_sum_of_commute (c d : Cocharacter k (Spec[k] A))
    (hd : CocharFactorsThrough (dynamicLeviIdeal k A c) d) :
    dynamicParabolic k A c ⊓ dynamicParabolic k A d ≤
      (dynamicParabolic k A d ⊓ dynamicLevi k A c) ⊔ dynamicUnipotent k A c := by
  rintro x ⟨hx, hy⟩
  let p : dynamicParabolic k A c := ⟨x, hx⟩
  have hb : limitMap k A c p ∈ dynamicParabolic k A d := by
    rw [← dynamicParabolicScheme_pointsSubgroup]
    apply limitMap_mem_pointsSubgroup_of_mem
    · rw [dynamicParabolicScheme_pointsSubgroup]
      exact hd.levi_symm.eval_mem_parabolic
    · rw [dynamicParabolicScheme_pointsSubgroup]
      exact hy
  have hl : limitMap k A c p ∈ dynamicParabolic k A d ⊓ dynamicLevi k A c :=
    ⟨hb, limitMap_mem_dynamicLevi _ _ _ p⟩
  have he := ((dynamicParabolic k A d ⊓ dynamicLevi k A c) ⊔ dynamicUnipotent k A c).mul_mem
    (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right (inv_limitMap_mul_mem_dynamicUnipotent c p))
  rw [mul_inv_cancel_left] at he
  exact he

end AlgebraicGeometry.GroupScheme
