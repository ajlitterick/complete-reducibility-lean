import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Factor
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.Diagonal.Families

/-! # Restriction of normaliser elements to the invariant diagonal -/

open AlgebraicGeometry
open LinearMap Submodule
universe u v w t

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal

open ClassicalGroups

noncomputable section

variable {k : Type u} [Field k] {W : Type v} [AddCommGroup W] [Module k W]
  {X : Type w} [AddCommGroup X] [Module k X] {Γ : Type t} [Group Γ]

open Subgroup
variable {ρ : Representation k Γ W} {D : ClassicalForm k W}
  {N : Subgroup ((W × W) ≃ₗ[k] (W × W))}

def FixesDiagonal (N : Subgroup ((W × W) ≃ₗ[k] (W × W))) : Prop :=
  ∀ n ∈ N, ∀ x, (n (x,x)).2 = (n (x,x)).1

namespace FixesDiagonal

variable (h : FixesDiagonal N)
include h

lemma pair (n : N) (x : W) : n.val (x,x) = ((n.val (x,x)).1,(n.val (x,x)).1) :=
  Prod.ext rfl (h _ n.property x)

lemma product (m n : N) (x : W) :
    (m.val ((n.val (x,x)).1,(n.val (x,x)).1)).1 = ((m*n).val (x,x)).1 := by
  rw [← h.pair n x]
  rfl

/-- Action on \(W_0\), identified with \(W\) by diagonal inclusion. -/
def restrict : N →* (W ≃ₗ[k] W) where
  toFun n :=
    { toFun := fun x => (n.val (x,x)).1
      map_add' := fun x y => by
        change (n.val ((x,x)+(y,y))).1 = _
        rw [map_add]
        rfl
      map_smul' := fun a x => by
        change (n.val (a • (x,x))).1 = _
        rw [map_smul]
        rfl
      invFun := fun x => ((n⁻¹).val (x,x)).1
      left_inv := fun x => (h.product n⁻¹ n x).trans (by rw [inv_mul_cancel]; rfl)
      right_inv := fun x => (h.product n n⁻¹ x).trans (by rw [mul_inv_cancel]; rfl) }
  map_one' := LinearEquiv.ext fun _ => rfl
  map_mul' m n := LinearEquiv.ext fun x => (h.product m n x).symm

lemma acts (n : N) (x : W) : n.val (x,x) = (h.restrict n x,h.restrict n x) :=
  h.pair n x

lemma stable : Stable (linear N.subtype) (slope W (1:k)) := by
  rintro n ⟨x,y⟩ hz
  have hy : y = x := by simpa using mem_slope.mp hz
  subst y
  exact mem_slope.mpr ((h n.val n.property x).trans (one_smul _ _).symm)

end FixesDiagonal

lemma fixes_diagonal_of_factor
    (h : ∀ n ∈ N, ∃ r ∈ isometries D, ∃ t : k, n = repeatMap k W r * shear W t) :
    FixesDiagonal N := by
  intro n hn x
  obtain ⟨r,_,t,rfl⟩ := h n hn
  simp [shear_apply]

lemma restrict_factor
    (h : ∀ n ∈ N, ∃ r ∈ isometries D, ∃ t : k, n = repeatMap k W r * shear W t)
    (n : N) :
    (fixes_diagonal_of_factor h).restrict n ∈ isometries D ∧
      ∃ t : k, n.val = repeatMap k W ((fixes_diagonal_of_factor h).restrict n) * shear W t := by
  obtain ⟨r,hr,t,he⟩ := h n.val n.property
  have hh : (fixes_diagonal_of_factor h).restrict n = r := by
    apply LinearEquiv.ext
    intro x
    change (n.val (x,x)).1 = _
    simp [he,shear_apply]
  rw [hh]
  exact ⟨hr,t,he⟩

lemma restrict_kernel
    (h : ∀ n ∈ N, ∃ r ∈ isometries D, ∃ t : k, n = repeatMap k W r * shear W t)
    (n : N) :
    (fixes_diagonal_of_factor h).restrict n = 1 ↔ ∃ t : k, n.val = shear W t := by
  constructor
  · intro he
    obtain ⟨t,ht⟩ := (restrict_factor h n).2
    exact ⟨t,by simpa [he] using ht⟩
  · rintro ⟨t,ht⟩
    apply LinearEquiv.ext
    intro x
    change (n.val (x,x)).1 = x
    simp [ht,shear_apply]

end

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Diagonal
