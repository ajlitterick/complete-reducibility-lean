import AlgGroups.Structure.G2.Forms.PairedAxes

/-! # Normalising a singular plane through the first coordinate line -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

lemma not_singular_front_three : ¬ Singular (front k 3) := by
  intro h
  have he := h.tri (axis_mem_front (i := 2) (by decide)) _
    (axis_mem_front (i := 1) (by decide)) (axis k 6)
  simp [f, volume] at he

/-- A doubly singular subspace of the split module has dimension at
most two, over any field. -/
theorem Singular.dim_le_two (hu : Singular U) : Module.finrank k U ≤ 2 := by
  by_contra! ht
  have hn : U ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at ht
    omega
  obtain ⟨x, hx, hx'⟩ := exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨g, hg, r, hr, he⟩ := reduce_line (hu.quad _ hx) hx'
  have h := hg.send_singular hu
  have hle := h.le_front_three (axis_mem_send hx hr he)
  have heq : send g U = front k 3 := eq_of_le_of_finrank_le hle (by
    rw [finrank_send, dim_front (by decide)]
    omega)
  exact not_singular_front_three (heq ▸ h)

lemma pivot_front (hu : Singular U) (hd : Module.finrank k U = 2) (he : axis k 0 ∈ U) :
    ∃ x ∈ U, x 1 ≠ 0 ∨ x 2 ≠ 0 := by
  by_contra! h
  have hle : U ≤ front k 1 := by
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    exact mem_front_1.mpr ⟨h1,h2,mem_front_3.mp (hu.le_front_three he hx)⟩
  have := Submodule.finrank_mono hle
  rw [hd, dim_front (by decide)] at this
  omega

lemma normalize_first (hu : Singular U) (hd : Module.finrank k U = 2)
    (he : axis k 0 ∈ U) (hx : x ∈ U) (hx' : x 1 ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ g (axis k 0) = axis k 0 ∧ g (axis k 6) = axis k 6 ∧
      send g U = front k 2 := by
  let g := down (-(x 2 / x 1))
  have h0 : g (axis k 0) = axis k 0 := by
    ext i
    fin_cases i <;> simp [g, down_apply]
  have h6 : g (axis k 6) = axis k 6 := by
    ext i
    fin_cases i <;> simp [g, down_apply]
  have hg : axis k 0 ∈ send g U := h0 ▸ send_mem.mpr he
  refine ⟨g, preserves_down _, h0, h6, front_two_eq ((finrank_send _ _).trans hd) hg ?_⟩
  obtain ⟨h3,h4,h5,h6'⟩ := mem_front_3.mp (hu.le_front_three he hx)
  have h : g x - x 0 • axis k 0 = x 1 • axis k 1 := by
    ext i
    fin_cases i <;> simp [g, down_apply, h3,h4,h5,h6', div_mul_cancel₀ _ hx']
  exact ((send g U).smul_mem_iff hx').mp (h ▸
    (send g U).sub_mem (send_mem.mpr hx) ((send g U).smul_mem (x 0) hg))

lemma normalize_front (hu : Singular U) (hd : Module.finrank k U = 2) (he : axis k 0 ∈ U) :
    ∃ g : Transform k, Preserves g ∧ g (axis k 0) = axis k 0 ∧ g (axis k 6) = axis k 6 ∧
      send g U = front k 2 := by
  obtain ⟨x, hx, hx'|hx'⟩ := pivot_front hu hd he
  · exact normalize_first hu hd he hx hx'
  have h0 : mirror (axis k 0) = axis k 0 := by
    ext i
    fin_cases i <;> simp [mirror_apply]
  have h6 : mirror (axis k 6) = axis k 6 := by
    ext i
    fin_cases i <;> simp [mirror_apply]
  obtain ⟨g,hg,hg0,hg6,hgU⟩ := normalize_first (preserves_mirror.send_singular hu)
    ((finrank_send _ _).trans hd) (h0 ▸ send_mem.mpr he) (send_mem.mpr hx) hx'
  exact ⟨mirror.trans g, preserves_mirror.trans hg, by rw [LinearEquiv.trans_apply, h0, hg0],
    by rw [LinearEquiv.trans_apply, h6, hg6], by rw [send_trans, hgU]⟩

end SplitG2
