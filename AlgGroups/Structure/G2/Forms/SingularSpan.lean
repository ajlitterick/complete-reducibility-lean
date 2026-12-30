import AlgGroups.Structure.G2.Forms.SingularLines
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The invariant subspaces of the seven-dimensional form module -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U : Space k} {x : V k}

open Submodule

def Invariant (U : Space k) : Prop := ∀ g : Transform k, Preserves g → ∀ x ∈ U, g x ∈ U

lemma Invariant.has_all_singular (h : Invariant U) (hx : x ∈ U) (hn : x ≠ 0)
    (hq : q x = 0) (y : V k) (hy : q y = 0) : y ∈ U := by
  by_cases hz : y = 0
  · rw [hz]
    exact U.zero_mem
  obtain ⟨g,hg,a,ha,he⟩ := reduce_line hq hn
  obtain ⟨f,hf,b,_,ht⟩ := reduce_line hy hz
  have h0 := (U.smul_mem_iff ha).mp (he ▸ h _ hg _ hx : a • axis k 0 ∈ U)
  have hfy : f y ∈ U := ht.symm ▸ U.smul_mem b h0
  simpa only [f.symm_apply_apply] using h _ hf.symm _ hfy

lemma Invariant.top_of_singular (h : Invariant U) (hx : x ∈ U) (hn : x ≠ 0)
    (hq : q x = 0) : U = ⊤ := by
  have hs := h.has_all_singular hx hn hq
  have h3 : axis k 3 ∈ U := by
    let y := axis k 3 + axis k 0 - axis k 6
    have hy : q y = 0 := by simp [q,y]
    simpa [y] using U.sub_mem (U.add_mem (hs y hy) (hs (axis k 6) (by simp [q])))
      (hs (axis k 0) (by simp [q]))
  have he (i : Fin 7) : axis k i ∈ U := by
    by_cases hi : i = 3
    · exact hi.symm ▸ h3
    · apply hs
      fin_cases i <;> first | exact (hi rfl).elim | simp [q]
  apply top_unique
  intro y _
  have hy : ∑ i, y i • axis k i = y := by
    ext i
    simp [Finset.sum_apply]
  exact hy ▸ U.sum_mem (fun i _ => U.smul_mem (y i) (he i))

lemma Invariant.fix_of_null_difference (h : Invariant U) (ht : U ≠ ⊤)
    (hx : x ∈ U) {g : Transform k} (hg : Preserves g) (hq : q (g x - x) = 0) : g x = x :=
  sub_eq_zero.mp (by_contra fun hn => ht (h.top_of_singular (U.sub_mem (h _ hg _ hx) hx) hn hq))

lemma Invariant.outer_zero (h : Invariant U) (ht : U ≠ ⊤) (hx : x ∈ U) :
    x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  have ha := h.fix_of_null_difference ht hx (preserves_longFirst 1)
    (by simp [q,longFirst_apply])
  have hb := h.fix_of_null_difference ht hx (preserves_longSecond 1)
    (by simp [q,longSecond_apply])
  have hc := h.fix_of_null_difference ht (h _ preserves_swapAB _ hx) (preserves_longFirst 1)
    (by simp [q,longFirst_apply])
  have hd := h.fix_of_null_difference ht (h _ preserves_swapAB _ hx) (preserves_longSecond 1)
    (by simp [q,longSecond_apply])
  exact ⟨by simpa [longFirst_apply,swapAB_apply] using congrFun hc 1,
    by simpa [longFirst_apply,swapAB_apply] using congrFun hc 0,
    by simpa [longSecond_apply,swapAB_apply] using congrFun hd 0,
    by simpa [longSecond_apply] using congrFun hb 0,
    by simpa [longFirst_apply] using congrFun ha 0,
    by simpa [longFirst_apply] using congrFun ha 1⟩

lemma Invariant.middle (h : Invariant U) (ht : U ≠ ⊤) (hx : x ∈ U) :
    x = x 3 • axis k 3 ∧ 2 * x 3 = 0 := by
  obtain ⟨h0,h1,h2,h4,h5,h6⟩ := h.outer_zero ht hx
  have hp := (h.outer_zero ht (h _ (preserves_shortA 1) _ hx)).1
  constructor
  · ext i
    fin_cases i <;> simp [h0,h1,h2,h4,h5,h6]
  · simp [shortA_apply,h0,h6] at hp
    rw [two_mul]
    exact neg_eq_zero.mp ((show -(x 3 + x 3) = -x 3 - x 3 by ring).trans hp)

end SplitG2
