/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.MinimalParabolic

/-! # The image of a subgroup under Levi projection

Use the limit retraction on scheme points over any commutative ring.
No closedness or finite generation of the subgroup is required.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

variable {R A : Type u} [CommRing R] [CommRing A] [HopfAlgebra R A]
  {c d : Cocharacter R (Spec[R] A)}
  {H Q : Subgroup (Points (Spec[R] A) (baseSpec R))}

/-- The image of H ∩ P(c) under the limit homomorphism. -/
noncomputable def leviImage (c : Cocharacter R (Spec[R] A))
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) :
    Subgroup (Points (Spec[R] A) (baseSpec R)) :=
  (H.subgroupOf (dynamicParabolic R A c)).map (limitMap R A c)

theorem mem_leviImage_iff (hh : H ≤ dynamicParabolic R A c)
    {y : Points (Spec[R] A) (baseSpec R)} :
    y ∈ leviImage c H ↔ ∃ (x : Points (Spec[R] A) (baseSpec R)) (hx : x ∈ H),
      limitMap R A c ⟨x, hh hx⟩ = y := by
  constructor
  · rintro ⟨⟨x, _⟩, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, hh hx⟩, hx, rfl⟩

theorem leviImage_le (c : Cocharacter R (Spec[R] A))
    (H : Subgroup (Points (Spec[R] A) (baseSpec R))) : leviImage c H ≤ dynamicLevi R A c := by
  rintro _ ⟨x, -, rfl⟩
  exact limitMap_mem_dynamicLevi _ _ _ x

theorem leviImage_mono (h : H ≤ Q) : leviImage c H ≤ leviImage c Q := by
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, h hx, rfl⟩

theorem leviImage_eq_self_iff : leviImage c H = H ↔ H ≤ dynamicLevi R A c := by
  refine ⟨fun h => h.ge.trans (leviImage_le _ _), fun hl => ?_⟩
  have hp := hl.trans (dynamicLevi_le_dynamicParabolic _ _ _)
  ext y
  rw [mem_leviImage_iff hp]
  refine ⟨?_, fun hy => ⟨y, hy, limitMap_eq_self_of_mem_dynamicLevi _ _ (hl hy)⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [limitMap_eq_self_of_mem_dynamicLevi _ _ (hl hx)]

theorem le_leviImage_sup_unipotent (hh : H ≤ dynamicParabolic R A c) :
    H ≤ leviImage c H ⊔ dynamicUnipotent R A c := by
  intro x hx
  let z : dynamicParabolic R A c := ⟨x, hh hx⟩
  have hl : limitMap R A c z ∈ leviImage c H := ⟨z, hx, rfl⟩
  have hu := inv_limitMap_mul_mem_dynamicUnipotent c z
  have he : limitMap R A c z * ((limitMap R A c z)⁻¹ * z.val) ∈
      leviImage c H ⊔ dynamicUnipotent R A c :=
    mul_mem (Subgroup.mem_sup_left hl) (Subgroup.mem_sup_right hu)
  rwa [mul_inv_cancel_left] at he

/-- Subgroups containing the kernel see H and its image identically. -/
theorem leviImage_le_iff_of_unipotent_le (hh : H ≤ dynamicParabolic R A c)
    (hu : dynamicUnipotent R A c ≤ Q) : leviImage c H ≤ Q ↔ H ≤ Q := by
  refine ⟨fun h => (le_leviImage_sup_unipotent hh).trans (sup_le h hu), ?_⟩
  rintro h _ ⟨x, hx, rfl⟩
  exact limitMap_mem_of_unipotent_le _ x hu (h hx)

/-- The image can be recovered from the two subgroups L(c), U(c),
without any choice of a conjugating element. -/
theorem leviImage_eq_inf (hh : H ≤ dynamicParabolic R A c) :
    leviImage c H = (H ⊔ dynamicUnipotent R A c) ⊓ dynamicLevi R A c := by
  refine le_antisymm (le_inf ((leviImage_le_iff_of_unipotent_le hh le_sup_right).mpr
    le_sup_left) (leviImage_le _ _)) ?_
  exact (inf_le_inf_right _ (sup_le (le_leviImage_sup_unipotent hh) le_sup_right)).trans
    (sup_dynamicUnipotent_inf_dynamicLevi c (leviImage_le c H)).le

theorem leviImage_le_iff (hh : H ≤ dynamicParabolic R A c) :
    leviImage c H ≤ Q ↔ H ≤ (Q ⊓ dynamicLevi R A c) ⊔ dynamicUnipotent R A c := by
  refine ⟨fun hl => (le_leviImage_sup_unipotent hh).trans
    (sup_le_sup_right (le_inf hl (leviImage_le _ _)) _), fun h => ?_⟩
  have he := (leviImage_le_iff_of_unipotent_le hh le_sup_right).mpr h
  exact (le_inf he (leviImage_le _ _)).trans
    ((sup_dynamicUnipotent_inf_dynamicLevi c inf_le_right).le.trans inf_le_left)

theorem leviImage_eq_conj (hh : H ≤ dynamicParabolic R A c)
    {g : Points (Spec[R] A) (baseSpec R)}
    (hl : ∀ x, ∀ hx : x ∈ H, limitMap R A c ⟨x, hh hx⟩ = g * x * g⁻¹) :
    leviImage c H = conjSubgroup g H := by
  ext z
  rw [mem_leviImage_iff hh]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, (hl x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, hl x hx⟩

end AlgebraicGeometry.GroupScheme
