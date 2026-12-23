/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import CompleteReducibility.LeviConjugacyCR

/-!
# Conjugating a completely reducible subgroup into a given Levi subgroup

`exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible`: a `G`-completely reducible subgroup of `P_c(k)` is
`U_c(k)`-conjugate into `L_c(k)`, for the given cocharacter `c`.
-/

universe u

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

namespace AlgebraicGeometry
namespace GroupScheme

section LeviConj

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A : Type u} [CommRing A] [HopfAlgebra k A]

/-- **Levi conjugacy.** If `Y ≤ P_c(k)` is `G`-completely reducible, `G` reductive, then
`v⁻¹ Y v ≤ L_c(k)` for some `v ∈ U_c(k)`. -/
theorem exists_uniSubgroup_conj_le_leviSubgroup_of_isGCompletelyReducible
    (hred : IsReductive k (Spec[k] A))
    (c : Cocharacter k (Spec[k] A)) {Y : Subgroup (WithConv (A →ₐ[k] k))}
    (hY : Y ≤ parSubgroup k k c)
    (hcr : IsGCompletelyReducible k A
      (Y.map (Spec.mapMulEquiv (R := k) (S := A) (T := k)).toMonoidHom)) :
    ∃ v ∈ uniSubgroup k k c, ∀ y ∈ Y, v⁻¹ * y * v ∈ leviSubgroup k k c := by
  set e := Spec.mapMulEquiv (R := k) (S := A) (T := k) with he
  have hle : Y.map e.toMonoidHom ≤ dynamicParabolic k A c := by
    rintro _ ⟨y, hy, rfl⟩
    exact (killsIdeal_parabolic_iff_mem c y).1 ((killsIdeal_parabolic_iff k y).2 (hY hy))
  obtain ⟨L, ⟨c', hP', hL'⟩, hYL⟩ := hcr c hle
  obtain ⟨v, hvU, hvL⟩ := exists_dynamicUnipotent_dynamicLevi_conj_eq (A := A) hred c c' hP'
  obtain ⟨u, hu⟩ : ∃ u, e u = v := ⟨e.symm v, e.apply_symm_apply v⟩
  rw [← hu] at hvU
  refine ⟨u, (killsIdeal_unipotent_iff k u).1 ((killsIdeal_unipotent_iff_mem c u).2 hvU),
    fun y hy => ?_⟩
  have h1 : e y ∈ L := hYL ⟨y, hy, rfl⟩
  rw [hL', ← hvL, ← hu, mem_dynamicLevi_conj_iff] at h1
  rw [← killsIdeal_levi_iff, killsIdeal_levi_iff_mem, map_mul, map_mul, map_inv]
  exact h1

end LeviConj

end GroupScheme
end AlgebraicGeometry
