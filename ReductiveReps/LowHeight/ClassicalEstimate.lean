import ReductiveReps.SmallModules.TypeBCD

/-!
# The height inequalities in types B, C and D

We use twice the standard coordinates and pair against twice the
half sum of positive coroots. Only the first two terms of this pairing
are needed in the linkage argument.
-/

namespace IntVector

variable {n : ℕ} {e : ℤ} {W Z : Fin (n + 3) → ℤ}

/-- Twice the Serre height, in twice-the-weight coordinates. -/
def twiceHeight (e : ℤ) (Z : Fin (n + 3) → ℤ) : ℤ :=
  ∑ i, Z i * rhoVec (n + 3) (if e = 0 then 0 else 3 - e) i

theorem twiceHeight_simple (he : e = 0 ∨ e = 1 ∨ e = 2) (hz : SimpleVec e id Z) :
    twiceHeight e Z = 4 := by
  change Z ⬝ᵥ _ = (4 : ℤ)
  rcases hz with ⟨i,j,h,rfl⟩ | ⟨hne,i,h,rfl⟩ | ⟨rfl,i,j,hi,hj,rfl⟩
  · simp only [id,sub_dotProduct,single_dotProduct,rhoVec,h]
    push_cast
    ring
  · rcases he with rfl | rfl | rfl
    · exact (hne rfl).elim
    all_goals simp only [id,single_dotProduct,rhoVec]; norm_num; omega
  · simp only [id,add_dotProduct,single_dotProduct,rhoVec]
    norm_num
    omega

theorem DominantBCD.lower_height (h : DominantBCD e Z) (he : e = 0 ∨ e = 1 ∨ e = 2) :
    let d : ℤ := if e = 0 then 0 else 3 - e
    Z 0 * (2 * n + 4 + d) + Z (i1 n) * (2 * n + 2 + d) ≤ twiceHeight e Z := by
  intro d
  have hd : 0 ≤ d := by unfold d; split <;> omega
  have h₀ (i : Fin (n + 3)) : 0 ≤ Z i * rhoVec (n + 3) d i := by
    by_cases hi : i = Fin.last (n + 2)
    · by_cases hne : e = 0
      · simp [hi,d,hne,rhoVec]
        ring_nf
        exact le_rfl
      exact mul_nonneg (h.nonneg hne i) (rhoVec_nonneg hd i)
    have h₁ := h.abs_le i _ (Fin.lt_last_iff_ne_last.mpr hi)
    exact mul_nonneg ((abs_nonneg _).trans h₁) (rhoVec_nonneg hd i)
  unfold twiceHeight
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  have ht := Finset.sum_nonneg (s := Finset.univ)
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n + 1)))) => h₀ i.succ.succ)
  change _ ≤ Z 0 * rhoVec (n + 3) d 0 +
    (Z (i1 n) * rhoVec (n + 3) d (i1 n) + _)
  rw [show rhoVec (n + 3) d 0 = 2 * n + 4 + d by simp [rhoVec]; ring,
    show rhoVec (n + 3) d (i1 n) = 2 * n + 2 + d by simp [rhoVec,i1]; ring]
  exact add_le_add_right (le_add_of_nonneg_right ht) _

theorem LinkedPair.height_ge {p : ℕ} (h : LinkedPair p e W Z) (he : e = 0 ∨ e = 1 ∨ e = 2)
    (h₂ : W 0 + W (i1 n) ≤ Z 0 + Z (i1 n)) (hlt : twiceHeight e Z + 2 ≤ 2 * (p : ℤ)) :
    False := by
  have hz := h.dom_right
  have hw := h.dom_left
  have hz0 : 2 ≤ Z 0 := by
    have hne : Z 0 ≠ 0 := fun h0 => h.ne
      ((hw.eq_zero (le_antisymm (h.first_le.trans h0.le) hw.zero_nonneg)).trans (hz.eq_zero h0).symm)
    have := h.zero_ne_one
    have := hz.zero_nonneg
    omega
  have h₀ := hz.lower_height he
  have h₁ := h.lt
  simp only [rhoBCD,Fin.val_zero,Nat.cast_zero] at h₁
  have hn := mul_nonneg (show (0 : ℤ) ≤ n by omega)
    (show 0 ≤ Z 0 + Z (i1 n) - 2 by have := hz.i1_nonneg; omega)
  obtain ⟨hN,hE,hL⟩ : Z 0 = 2 ∧ Z (i1 n) = 0 ∧ e ≠ 1 := by
    have := hz.i1_nonneg
    have hi : i1 n = 1 := rfl
    rw [hi] at hn this ⊢
    rcases he with rfl | rfl | rfl <;> norm_num at h₀ ⊢ <;>
      ring_nf at h₀ hn <;> omega
  have hzt := hz.tail_zero (hz.i2_zero hE)
  have hw0 := hw.zero_nonneg
  have hw1 := hw.i1_nonneg
  have hs0 := h.sub 0
  rcases (show W 0 = 0 ∨ W 0 = 2 by omega) with hW | hW
  · have hW0 := hw.eq_zero hW
    have hl := h.lattice hL
    rw [sum_eq_of_zero _ (fun i => by rw [hzt,hW0]; rfl),hE,hN,hW0] at hl
    norm_num at hl
  · have hW1 : W (i1 n) = 0 := by omega
    exact h.ne (ext_of_tail (hW.trans hN.symm) (hW1.trans hE.symm)
      (hw.tail_zero (hw.i2_zero hW1)) hzt)

end IntVector
