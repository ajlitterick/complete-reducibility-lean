import AlgGroups.Structure.G2.Forms.Standard

/-! # Coordinate flags at both ends of the basis -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

abbrev rear (k : Type*) [Field k] (m : ℕ) := send swapAB (front k m)

lemma swap_axis_zero : swapAB (axis k 0) = -axis k 6 := by
  ext i
  fin_cases i <;> simp [swapAB_apply]

lemma swap_axis_one : swapAB (axis k 1) = -axis k 5 := by
  ext i
  fin_cases i <;> simp [swapAB_apply]

lemma swap_symm : (swapAB (R := k)).symm = swapAB := by
  ext x
  rfl

lemma dim_rear {m : ℕ} (hm : m ≤ 7) : Module.finrank k (rear k m) = m :=
  (finrank_send _ _).trans (dim_front hm)

lemma front_one_le : front k 1 ≤ U ↔ axis k 0 ∈ U := by
  rw [front_one, span_singleton_le_iff_mem]

lemma front_two_le : front k 2 ≤ U ↔ axis k 0 ∈ U ∧ axis k 1 ∈ U := by
  rw [front_two, sup_le_iff, front_one_le, span_singleton_le_iff_mem]

lemma rear_one_le : rear k 1 ≤ U ↔ axis k 6 ∈ U := by
  rw [rear, front_one, send, orderIsoMapComap_apply, Submodule.map_span,
    Set.image_singleton, span_singleton_le_iff_mem]
  change swapAB (axis k 0) ∈ U ↔ _
  rw [swap_axis_zero, neg_mem_iff]

lemma rear_two_le : rear k 2 ≤ U ↔ axis k 6 ∈ U ∧ axis k 5 ∈ U := by
  rw [rear, front_two, (send (swapAB (R := k))).map_sup, sup_le_iff, show send swapAB (front k 1) =
    rear k 1 from rfl, rear_one_le, send, orderIsoMapComap_apply, Submodule.map_span,
    Set.image_singleton, span_singleton_le_iff_mem]
  change _ ∧ swapAB (axis k 1) ∈ U ↔ _
  rw [swap_axis_one, neg_mem_iff]

lemma mem_rear_3 : x ∈ rear k 3 ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 := by
  rw [rear, mem_send, swap_symm, mem_front_3]
  simp [swapAB_apply, and_comm, and_assoc]

lemma Singular.le_front_three (h : Singular U) (hx : axis k 0 ∈ U) : U ≤ front k 3 := by
  rw [← delta_front_one]
  exact fun _ hy _ ht => h.tri hy _ (front_one_le.mpr hx ht)

lemma Singular.le_rear_three (h : Singular U) (hx : axis k 6 ∈ U) : U ≤ rear k 3 := by
  rw [rear, ← delta_front_one, preserves_swapAB.send_delta]
  exact fun _ hy _ ht => h.tri hy _ (rear_one_le.mpr hx ht)

lemma front_one_eq (h : Module.finrank k U = 1) (hx : axis k 0 ∈ U) : U = front k 1 :=
  (Submodule.eq_of_le_of_finrank_eq (front_one_le.mpr hx) ((dim_front (by decide)).trans h.symm)).symm

lemma rear_one_eq (h : Module.finrank k U = 1) (hx : axis k 6 ∈ U) : U = rear k 1 :=
  (Submodule.eq_of_le_of_finrank_eq (rear_one_le.mpr hx) ((dim_rear (by decide)).trans h.symm)).symm

lemma front_two_eq (h : Module.finrank k U = 2) (hx : axis k 0 ∈ U) (hy : axis k 1 ∈ U) :
    U = front k 2 :=
  (Submodule.eq_of_le_of_finrank_eq (front_two_le.mpr ⟨hx,hy⟩) ((dim_front (by decide)).trans h.symm)).symm

lemma rear_two_eq (h : Module.finrank k U = 2) (hx : axis k 6 ∈ U) (hy : axis k 5 ∈ U) :
    U = rear k 2 :=
  (Submodule.eq_of_le_of_finrank_eq (rear_two_le.mpr ⟨hx,hy⟩) ((dim_rear (by decide)).trans h.symm)).symm

lemma axis_mem_send {r : k} {i : Fin 7} (hx : x ∈ U) (hr : r ≠ 0)
    (he : g x = r • axis k i) : axis k i ∈ send g U :=
  ((send g U).smul_mem_iff hr).mp (he ▸ send_mem.mpr hx : r • axis k i ∈ send g U)

lemma exists_pair (h : Disjoint U (perp W)) (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ y ∈ W, B x y ≠ 0 := by
  by_contra! hh
  exact hn (Submodule.disjoint_def.mp h _ hx fun y hy => (B_comm _ _).trans (hh y hy))

theorem singular_line (hu : Singular U) (hd : Module.finrank k U = 1) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 1 := by
  obtain ⟨x, hx, hn⟩ := exists_nonzero_of_dim hd
  obtain ⟨g, hg, a, ha, he⟩ := reduce_line (hu.quad _ hx) hn
  exact ⟨g, hg, front_one_eq ((finrank_send _ _).trans hd) (axis_mem_send hx ha he)⟩

theorem singular_lines (hu : Singular U) (hd : Module.finrank k U = 1)
    (hw : Singular W) (he : Module.finrank k W = 1) (hc : Disjoint U (perp W)) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 1 ∧ send g W = rear k 1 := by
  obtain ⟨x, hx, hn⟩ := exists_nonzero_of_dim hd
  obtain ⟨y, hy, hb⟩ := exists_pair hc hx hn
  obtain ⟨g, hg, a, b, ha, hb, hx', hy'⟩ := reduce_lines (hu.quad _ hx) (hw.quad _ hy) hb
  exact ⟨g, hg, front_one_eq ((finrank_send _ _).trans hd) (axis_mem_send hx ha hx'),
    rear_one_eq ((finrank_send _ _).trans he) (axis_mem_send hy hb hy')⟩

end SplitG2
