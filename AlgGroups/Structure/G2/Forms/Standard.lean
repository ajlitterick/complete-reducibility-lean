import AlgGroups.LinearAlgebra.CoordinatePrefix
import AlgGroups.Structure.G2.Forms.Subspaces

/-! # The standard split flags -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

abbrev front (k : Type*) [Field k] (m : ℕ) := coordinatePrefix k 7 m

lemma axis_mem_front {i : Fin 7} {m : ℕ} (h : i.val < m) : axis k i ∈ front k m :=
  (single_mem_coordinatePrefix_iff _).mpr h

lemma dim_front {m : ℕ} (hm : m ≤ 7) : Module.finrank k (front k m) = m :=
  finrank_coordinatePrefix k hm

lemma front_one : front k 1 = span k {axis k 0} := by
  rw [front, coordinatePrefix_succ (show 0 < 7 by decide), coordinatePrefix_zero, bot_sup_eq]
  rfl

lemma front_two : front k 2 = front k 1 ⊔ span k {axis k 1} :=
  coordinatePrefix_succ (show 1 < 7 by decide)

lemma mem_front_1 : x ∈ front k 1 ↔ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma mem_front_2 : x ∈ front k 2 ↔ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma mem_front_3 : x ∈ front k 3 ↔ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma mem_front_4 : x ∈ front k 4 ↔ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma mem_front_5 : x ∈ front k 5 ↔ x 5 = 0 ∧ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma mem_front_6 : x ∈ front k 6 ↔ x 6 = 0 := by
  simp [front, mem_coordinatePrefix, Fin.forall_fin_succ]

lemma front_singular_two : Singular (front k 2) := by
  constructor
  · intro x hx
    obtain ⟨h2,h3,h4,h5,h6⟩ := mem_front_2.mp hx
    simp [q, h2,h3,h4,h5,h6]
  · intro y hy x hx z
    obtain ⟨h2,h3,h4,h5,h6⟩ := mem_front_2.mp hx
    obtain ⟨k2,k3,k4,k5,k6⟩ := mem_front_2.mp hy
    simp [f, volume, h2,h3,h4,h5,h6,k2,k3,k4,k5,k6]

lemma Singular.mono (hw : Singular W) (hle : U ≤ W) : Singular U :=
  ⟨fun _ hx => hw.quad _ (hle hx), fun _ hy _ hx => hw.tri (hle hy) _ (hle hx)⟩

lemma front_singular_one : Singular (front k 1) :=
  front_singular_two.mono (coordinatePrefix_mono (by decide))

lemma perp_front_1 : perp (front k 1) = front k 6 := by
  ext y
  rw [mem_front_6]
  constructor
  · intro h
    have h0 := h _ (axis_mem_front (i := 0) (by decide))
    simp [B] at h0
    exact h0
  · intro hy x hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_front_1.mp hx
    simp [B, h1, h2, h3, h4, h5, h6, hy]

lemma perp_front_2 : perp (front k 2) = front k 5 := by
  ext y
  rw [mem_front_5]
  constructor
  · intro h
    have h0 := h _ (axis_mem_front (i := 0) (by decide))
    have h1 := h _ (axis_mem_front (i := 1) (by decide))
    simp [B] at h0 h1
    exact ⟨h1, h0⟩
  · intro hy x hx
    obtain ⟨g5, g6⟩ := hy
    obtain ⟨h2, h3, h4, h5, h6⟩ := mem_front_2.mp hx
    simp [B, h2, h3, h4, h5, h6, g5, g6]

lemma perp_front_3 : perp (front k 3) = front k 4 := by
  ext y
  rw [mem_front_4]
  constructor
  · intro h
    have h0 := h _ (axis_mem_front (i := 0) (by decide))
    have h1 := h _ (axis_mem_front (i := 1) (by decide))
    have h2 := h _ (axis_mem_front (i := 2) (by decide))
    simp [B] at h0 h1 h2
    exact ⟨h2, h1, h0⟩
  · intro hy x hx
    obtain ⟨g4, g5, g6⟩ := hy
    obtain ⟨h3, h4, h5, h6⟩ := mem_front_3.mp hx
    simp [B, h3, h4, h5, h6, g4, g5, g6]

lemma delta_front_one : delta (front k 1) = front k 3 := by
  ext y
  rw [mem_delta_of_line (dim_front (by decide)) (axis_mem_front (i := 0) (by decide))
    (axis_ne_zero _), mem_front_3]
  constructor
  · intro h
    have h3 := h (axis k 6)
    have h4 := h (axis k 5)
    have h5 := h (axis k 4)
    have h6 := h (axis k 3)
    simp [f, volume] at h3 h4 h5 h6
    exact ⟨h3, h4, h5, h6⟩
  · rintro ⟨h3,h4,h5,h6⟩ z
    simp [f, volume, h3,h4,h5,h6]

end SplitG2
