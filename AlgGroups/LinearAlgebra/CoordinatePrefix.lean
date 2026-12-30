import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Initial coordinate segments in a finite free space -/

namespace Submodule

variable {k : Type*} [Field k] {n m : ℕ} {x : Fin n → k}

/-- The first m coordinates, capped at n. -/
def coordinatePrefix (k : Type*) [Field k] (n m : ℕ) : Submodule k (Fin n → k) where
  carrier := {x | ∀ i : Fin n, m ≤ i.val → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' hx hy i hi := by rw [Pi.add_apply, hx i hi, hy i hi, add_zero]
  smul_mem' r _ hx i hi := by rw [Pi.smul_apply, hx i hi, smul_zero]

lemma mem_coordinatePrefix : x ∈ coordinatePrefix k n m ↔ ∀ i : Fin n, m ≤ i.val → x i = 0 :=
  Iff.rfl

lemma coordinatePrefix_mono {l : ℕ} (h : m ≤ l) :
    coordinatePrefix k n m ≤ coordinatePrefix k n l := fun _ hx i hi => hx i (h.trans hi)

@[simp] lemma coordinatePrefix_zero (k : Type*) [Field k] (n : ℕ) : coordinatePrefix k n 0 = ⊥ :=
  bot_unique fun _ hx => funext fun i => hx i (Nat.zero_le _)

lemma single_mem_coordinatePrefix_iff (i : Fin n) :
    Pi.single i (1 : k) ∈ coordinatePrefix k n m ↔ i.val < m := by
  refine ⟨fun h => lt_of_not_ge fun hle => one_ne_zero (by simpa only [Pi.single_eq_same] using h i hle), ?_⟩
  intro hi j hj
  exact Pi.single_eq_of_ne (show j ≠ i from fun he => hi.not_ge (he ▸ hj)) _

lemma coordinatePrefix_succ (hm : m < n) :
    coordinatePrefix k n (m+1) = coordinatePrefix k n m ⊔ span k {Pi.single ⟨m, hm⟩ 1} := by
  refine le_antisymm ?_ (sup_le (coordinatePrefix_mono (Nat.le_succ m))
    ((span_singleton_le_iff_mem _ _).mpr ((single_mem_coordinatePrefix_iff _).mpr (Nat.lt_succ_self m))))
  intro x hx
  let i : Fin n := ⟨m, hm⟩
  refine mem_sup.mpr ⟨x - x i • Pi.single i (1 : k), ?_, _, smul_mem _ (x i)
    (mem_span_singleton_self _), sub_add_cancel _ _⟩
  intro j hj
  by_cases he : j = i
  · simp [he]
  have hl : m+1 ≤ j.val := by
    have : j.val ≠ m := fun heq => he (Fin.ext heq)
    omega
  simp [Pi.single_eq_of_ne he, hx j hl]

lemma finrank_coordinatePrefix (k : Type*) [Field k] (hm : m ≤ n) :
    Module.finrank k (coordinatePrefix k n m) = m := by
  induction m with
  | zero => rw [coordinatePrefix_zero, finrank_bot]
  | succ m ih =>
    have hn : Pi.single (⟨m, hm⟩ : Fin n) (1 : k) ∉ coordinatePrefix k n m :=
      fun hx => lt_irrefl m ((single_mem_coordinatePrefix_iff _).mp hx)
    rw [coordinatePrefix_succ hm, finrank_sup_span_singleton hn, ih (Nat.le_of_succ_le hm)]

end Submodule
