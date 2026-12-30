import AlgGroups.LinearAlgebra.HyperbolicPair
import AlgGroups.Structure.G2.Integral.NullFibres

/-! # Counts on the split quadric, including characteristic two -/

open Matrix HyperbolicPair

namespace SplitG2

variable {k : Type*} [Field k]

/-- The polar radical contains no nonzero null vector. -/
lemma null_has_partner {x : V k} (hx : q x = 0) :
    (∃ y, B x y = 1) ↔ x ≠ 0 := by
  constructor
  · rintro ⟨y,hy⟩ he
    simp [he,B] at hy
  · intro h
    by_contra hn
    have hz (i : Fin 7) : B x (unitAxis k i) = 0 := by
      by_contra h'
      exact hn ⟨(B x (unitAxis k i))⁻¹ • unitAxis k i,by rw [B_smul,inv_mul_cancel₀ h']⟩
    have h0 : x 0 = 0 := by simpa [B,unitAxis] using hz 6
    have h1 : x 1 = 0 := by simpa [B,unitAxis] using hz 5
    have h2 : x 2 = 0 := by simpa [B,unitAxis] using hz 4
    have h3 : x 3 = 0 := by simpa [q,h0,h1,h2] using hx
    have h4 : x 4 = 0 := by simpa [B,unitAxis] using hz 2
    have h5 : x 5 = 0 := by simpa [B,unitAxis] using hz 1
    have h6 : x 6 = 0 := by simpa [B,unitAxis] using hz 0
    apply h
    ext i
    fin_cases i <;> simp [h0,h1,h2,h3,h4,h5,h6]

variable (k)

def pairedCoordinates : V k ≃ k × k × k × k × k × k × k where
  toFun x := (x 0,x 6,x 5,x 1,x 4,x 2,x 3)
  invFun y := ![y.1,y.2.2.2.1,y.2.2.2.2.2.1,y.2.2.2.2.2.2,y.2.2.2.2.1,y.2.2.1,y.2.1]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv _ := rfl

def quadricFibre (c : k) : Fibre q c ≃
    Fibre (addPair (addPair (addPair (fun d : k => d^2)))) c :=
  (pairedCoordinates k).subtypeEquiv fun x => by
    change q x = c ↔ x 0 * x 6 + (x 5 * x 1 + (x 4 * x 2 + x 3 ^ 2)) = c
    unfold q
    ring_nf

variable [Finite k]

theorem card_quadric_fibre (c : k) :
    Nat.card (Fibre q c) = (Nat.card k ^ 6 - Nat.card k ^ 3) +
      Nat.card k ^ 3 * Nat.card (Fibre (fun d : k => d^2) c) := by
  rw [Nat.card_congr (quadricFibre k c),card_fibre,card_fibre,card_fibre]
  simp only [Nat.card_prod]
  have hp := Nat.card_pos (α := k)
  have hn : Nat.card k = Nat.card k - 1 + 1 := (Nat.sub_add_cancel hp).symm
  have he : Nat.card k ^ 6 - Nat.card k ^ 3 =
      (Nat.card k - 1) * (Nat.card k ^ 5 + Nat.card k ^ 4 + Nat.card k ^ 3) := by
    apply Nat.sub_eq_of_eq_add
    generalize Nat.card k - 1 = m at *
    rw [hn]
    ring
  rw [he]
  ring

theorem card_null : Nat.card (Fibre (q (R := k)) 0) = Nat.card k ^ 6 := by
  have hs : Nat.card (Fibre (fun x : k => x ^ 2) 0) = 1 := by
    apply Nat.card_eq_one_iff_unique.mpr
    exact ⟨⟨fun x y => Subtype.ext ((sq_eq_zero_iff.mp x.property).trans
      (sq_eq_zero_iff.mp y.property).symm)⟩,⟨⟨0,by simp⟩⟩⟩
  rw [card_quadric_fibre,hs,mul_one,Nat.sub_add_cancel]
  exact Nat.pow_le_pow_right Nat.card_pos (by decide)

theorem card_primitiveNull : Nat.card (PrimitiveNull k) = Nat.card k ^ 6 - 1 := by
  classical
  let z : Fibre (q (R := k)) 0 := ⟨0,by simp [q]⟩
  let e : {x : Fibre (q (R := k)) 0 // x ≠ z} ≃ PrimitiveNull k :=
    (Equiv.subtypeEquivRight (q := fun x => (x.val : V k) ≠ 0)
      (fun _ => not_congr Subtype.ext_iff)).trans
      ((Equiv.subtypeSubtypeEquivSubtypeInter _ _).trans
        (Equiv.subtypeEquivRight fun _ => and_congr_right fun h => (null_has_partner h).symm))
  let := Fintype.ofFinite (PrimitiveNull k)
  have he := Nat.card_congr (((Equiv.optionCongr e).symm).trans (Equiv.optionSubtypeNe z))
  rw [card_null,Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card] at he
  exact Nat.eq_sub_of_add_eq he

end SplitG2
