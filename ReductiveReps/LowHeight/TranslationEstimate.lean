import ReductiveReps.LowHeight.TranslationData

/-!
# Simple root coefficients at a translation step

Use the columns of the inverse Cartan matrix to control the number
of translations. In particular eight times the distinguished coefficient
of a difference of dominant weights is at most the Serre height of
the larger weight.
-/

namespace IntVector.Dat

variable {D : Dat} {r : ℕ} {t : Fin r} {c : Fin r → ℤ} {w : List ℤ} {L : List (List ℤ)}

/-- Numerical bounds for the coefficients of the difference `w - v`. -/
structure Step (D : Dat) (c : Fin r → ℤ) (t : Fin r) (w : List ℤ)
    (v : Fin r → ℤ) (g : Fin r → ℕ) : Prop where
  pos : 0 < g t ∨ v = vec r w
  le : g t ≤ 4
  pair : ∀ i, 2 * (g i : ℤ) * D.qq r i ≤ c i
  quad : (∑ i, (g i : ℤ) * D.qq r i * (vec r w i - v i + 2)) ≤
      2 * ∑ i, (g i : ℤ) + 8 * (g t : ℤ)

theorem LowData.estimate (h : D.LowData c t w L) (hD : D.Valid r) (hw : w.length = r)
    {v : Fin r → ℤ} (hv : v = 0 ∨ List.ofFn v ∈ L) {g : Fin r → ℕ}
    (hg : vec r w - v = ∑ i, (g i : ℤ) • D.cart r i) : D.Step c t w v g := by
  have hm : List.ofFn v ∈ List.replicate r 0 :: L := by
    rw [List.mem_cons]
    rcases hv with rfl | h'
    · left
      exact List.ofFn_const r 0
    · exact .inr h'
  have he (i : Fin r) : (D.up w).getD i 0 - (D.up (List.ofFn v)).getD i 0 =
      (D.d : ℤ) * (g i : ℤ) := by
    rw [hD.up_eq hw i,hD.up_eq List.length_ofFn i,vec_ofFn]
    exact hD.coeff hg i
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  have hstep := h.step _ hm
  simp only [StepCheck,he,vec_ofFn] at hstep
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hstep
  refine ⟨?_,?_,?_,?_⟩
  · rcases h₁ with h₁ | h₁
    · exact Or.inl (Nat.pos_of_ne_zero fun hz => by rw [hz,Nat.cast_zero,mul_zero] at h₁; omega)
    · exact Or.inr (h₁ ▸ (vec_ofFn v).symm)
  · have hi := le_of_mul_le_mul_left (h₂.trans_eq (mul_comm _ _)) hd
    exact_mod_cast hi
  · intro i
    refine le_of_mul_le_mul_left ?_ hd
    exact (show (D.d : ℤ) * (2 * g i * D.qq r i) = _ by ring).trans_le (h₃ i)
  · apply le_of_mul_le_mul_left _ hd
    rw [Finset.mul_sum,mul_add,mul_left_comm _ 2,mul_left_comm _ 8,Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,← mul_assoc]).trans_le h₄

theorem LowData.coeff_le (h : D.LowData c t w L) (hD : D.Valid r) {x y : Fin r → ℤ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) {n : Fin r → ℕ}
    (hn : x - y = ∑ i, (n i : ℤ) • D.cart r i) :
    8 * (n t : ℤ) ≤ ∑ i, x i * c i := by
  have hd : (0 : ℤ) < D.d := by exact_mod_cast hD.dpos
  apply le_of_mul_le_mul_left _ hd
  rw [mul_left_comm,← hD.coeff hn]
  apply le_trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (Finset.sum_nonneg fun i _ => mul_nonneg (hy i) (hD.Gnn i t))) (by decide))
  rw [Finset.mul_sum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by
    rw [mul_left_comm,mul_left_comm (D.d : ℤ)]
    exact mul_le_mul_of_nonneg_left (h.column i) (hx i)

end IntVector.Dat
