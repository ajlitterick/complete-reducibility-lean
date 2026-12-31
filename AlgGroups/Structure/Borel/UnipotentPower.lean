import AlgGroups.Structure.Borel.NilpotentH1

/-! # Geometric unipotent points have p-power order in characteristic p -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u
namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] [IsAlgClosed k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
local notation:max "Pt" R:max => WithConv (R →ₐ[k] k)

open NilpotentH1 in
theorem unipotent_p_power {B : Type u} [CommRing B] [HopfAlgebra k B]
    [Algebra.FiniteType k B] [_root_.IsReduced B]
    (hu : IsUnipotent k (Spec[k] B)) (x : Pt B) : ∃ n : ℕ, x ^ p^n = 1 := by
  obtain ⟨m,θ,_,hinj,_,_,h1,h2⟩ := exists_unitriangular_presentation hu
  have hlt : m + 1 < p ^ (m + 1) := Nat.lt_pow_self hp.out.one_lt
  refine ⟨m + 1,hinj ?_⟩
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst m
    exact Subsingleton.elim _ _
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hb : IsBanded 1 (θ x - 1) := by
    intro i j hij
    rw [Matrix.sub_apply]
    rcases lt_trichotomy j i with h | h | h
    · rw [h2 x i j h,Matrix.one_apply_ne h.ne',sub_zero]
    · rw [h,h1 x,Matrix.one_apply_eq,sub_self]
    · omega
  have he : θ (x ^ p ^ (m + 1)) = (1 + (θ x - 1)) ^ p ^ (m + 1) := by
    rw [map_pow,add_sub_cancel]
  rw [he,add_pow_char_pow_of_commute p (m + 1) (Commute.one_left _),one_pow,
    pow_eq_zero_of_le (by omega) hb.pow_eq_zero,add_zero,map_one]

end AlgebraicGeometry.GroupScheme
