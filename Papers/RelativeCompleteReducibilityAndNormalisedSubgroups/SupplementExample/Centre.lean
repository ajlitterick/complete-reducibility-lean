import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Papers.RelativeCompleteReducibilityAndNormalisedSubgroups.SupplementExample.Subgroups

/-! # The centraliser in Remark 3.2

The additive group is the identity component of the centraliser. The
order-three centre of SL₃ must be included in the full centraliser.
-/

open AlgebraicGeometry WithConv Subgroup
universe u

namespace AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three

variable {k : Type u} [Field k] [IsAlgClosed k] [CharP k 2] (a : k)
local notation:max "N" => WithConv (Coords a →ₐ[k] k)

theorem centre_card : Nat.card (center (SL k)) = 3 := by
  have : NeZero ((3 : ℕ) : k) := by
    constructor
    rw [show (3 : ℕ) = 2 + 1 by rfl,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
      CharTwo.two_eq_zero,zero_add]
    exact one_ne_zero
  let e := Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity (n := Fin 3) (R := k)
  rw [Nat.card_congr e.toEquiv,Fintype.card_fin,show max 3 1 = 3 by decide]
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity k 3

theorem exists_centre : ∃ z : SL k, z ∈ center (SL k) ∧ z ≠ 1 := by
  by_contra! h
  have : Subsingleton (center (SL k)) :=
    ⟨fun x y => Subtype.ext ((h x.val x.property).trans (h y.val y.property).symm)⟩
  have hn := centre_card (k := k)
  rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,inferInstance⟩] at hn
  contradiction

theorem centre_fixed {z : SL k} (hz : z ∈ center (SL k)) (he : twist true z = z) :
    z = 1 := by
  have ht : z.transpose = z := by
    obtain ⟨r,_,hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hz
    apply Subtype.ext
    change z.val.transpose = z.val
    rw [← hr,Matrix.scalar_apply,Matrix.diagonal_transpose]
  have hi : z⁻¹ = z := by
    change (z⁻¹).transpose = z at he
    rwa [transpose_inv,ht] at he
  have hp : z ^ 3 = 1 := by
    have hh := pow_card_eq_one' (G := center (SL k)) (x := ⟨z,hz⟩)
    rw [centre_card] at hh
    exact congrArg Subtype.val hh
  have h2 := inv_mul_cancel z
  rw [hi] at h2
  rwa [pow_succ,sq,h2,one_mul] at hp

theorem g_C (i : Bool) (m : SL k) (z : k) :
    g a (i,m,z) ∈ C a ↔ i = false ∧ m ∈ center (SL k) := by
  rw [C,mem_centralizer_iff]
  have check (n : SL k) :
      embed a n * g a (i,m,z) = g a (i,m,z) * embed a n ↔ n*m = m*twist i n := by
    change g a (false,n,0) * g a _ = g a _ * g a (false,n,0) ↔ _
    rw [g_mul,g_mul,(g_inj a).eq_iff]
    simp [op,show ∀ t : SL k, twist false t = t from fun _ => rfl]
  constructor
  · intro h
    have he (n : SL k) := (check n).mp (h _ ⟨n,rfl⟩)
    cases i
    · exact ⟨rfl,mem_center_iff.mpr he⟩
    obtain ⟨t,ht,hne⟩ := exists_centre (k := k)
    exact (hne (centre_fixed ht (mul_left_cancel ((he t).symm.trans
      (mem_center_iff.mp ht m).symm)))).elim
  · rintro ⟨rfl,hm⟩ _ ⟨n,rfl⟩
    exact (check n).mpr (mem_center_iff.mp hm n)

theorem U_le_C : U a ≤ C a := by
  rintro _ ⟨x,rfl⟩
  exact (g_C a false 1 x.toAdd).mpr ⟨rfl,one_mem _⟩

theorem U_lt_C : U a < C a := by
  obtain ⟨t,ht,hne⟩ := exists_centre (k := k)
  exact lt_of_le_not_ge (U_le_C a) fun h =>
    hne ((g_U a false t 0).mp (h ((g_C a false t 0).mpr ⟨rfl,ht⟩))).2

end AlgebraicGeometry.GroupScheme.NormalisedSubgroups.Three
