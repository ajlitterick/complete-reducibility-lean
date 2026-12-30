import AlgGroups.Structure.G2.Forms.FrontPlane

/-! # Ordered pairs of opposite singular planes in the split module -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {U W : Space k} {x : V k} {g h : Transform k}

open Submodule

lemma normalize_rear (hw : Singular W) (hd : Module.finrank k W = 2)
    (he : axis k 6 ∈ W) (hc : Disjoint (front k 2) (perp W)) :
    ∃ g : Transform k, Preserves g ∧ g (axis k 0) = axis k 0 ∧ g (axis k 6) = axis k 6 ∧
      send g (front k 2) = front k 2 ∧ send g W = rear k 2 := by
  obtain ⟨y, hy, hb⟩ := exists_pair hc (axis_mem_front (i := 1) (by decide)) (axis_ne_zero _)
  have h5 : y 5 ≠ 0 := by simpa [B] using hb
  let g := up (y 4 / y 5)
  have h0 : g (axis k 0) = axis k 0 := by
    ext i
    fin_cases i <;> simp [g, up_apply]
  have h1 : g (axis k 1) = axis k 1 := by
    ext i
    fin_cases i <;> simp [g, up_apply]
  have h6 : g (axis k 6) = axis k 6 := by
    ext i
    fin_cases i <;> simp [g, up_apply]
  have hg : axis k 6 ∈ send g W := h6 ▸ send_mem.mpr he
  refine ⟨g, preserves_up _, h0, h6,
    front_two_eq ((finrank_send _ _).trans (dim_front (by decide)))
      (h0 ▸ send_mem.mpr (axis_mem_front (by decide))) (h1 ▸ send_mem.mpr (axis_mem_front (by decide))),
    rear_two_eq ((finrank_send _ _).trans hd) hg ?_⟩
  obtain ⟨h0',h1',h2,h3⟩ := mem_rear_3.mp (hw.le_rear_three he hy)
  have h : g y - y 6 • axis k 6 = y 5 • axis k 5 := by
    ext i
    fin_cases i <;> simp [g, up_apply, h0',h1',h2,h3, div_mul_cancel₀ _ h5]
  exact ((send g W).smul_mem_iff h5).mp (h ▸
    (send g W).sub_mem (send_mem.mpr hy) ((send g W).smul_mem (y 6) hg))

/-- Transitivity on a plane with a marked line. -/
theorem singular_plane_at (hu : Singular U) (hd : Module.finrank k U = 2)
    (hx : x ∈ U) (hn : x ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 2 ∧
      ∃ a : k, a ≠ 0 ∧ g x = a • axis k 0 := by
  obtain ⟨g, hg, a, ha, he⟩ := reduce_line (hu.quad _ hx) hn
  obtain ⟨u,hu',h0,-,huU⟩ := normalize_front (hg.send_singular hu)
    ((finrank_send _ _).trans hd) (axis_mem_send hx ha he)
  exact ⟨g.trans u, hg.trans hu', by rw [send_trans, huU], a, ha,
    by rw [LinearEquiv.trans_apply, he, map_smul, h0]⟩

theorem singular_plane (hu : Singular U) (hd : Module.finrank k U = 2) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 2 := by
  obtain ⟨x, hx, hn⟩ := exists_nonzero_of_dim hd
  obtain ⟨g, hg, he, -⟩ := singular_plane_at hu hd hx hn
  exact ⟨g, hg, he⟩

/-- Simultaneous normalisation also preserves marked lines, provided
the two marked lines are paired nontrivially. One disjointness
condition suffices. -/
theorem singular_planes_at {y : V k} (hu : Singular U) (hd : Module.finrank k U = 2)
    (hw : Singular W) (he : Module.finrank k W = 2) (hc : Disjoint U (perp W))
    (hx : x ∈ U) (hy : y ∈ W) (hb : B x y ≠ 0) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 2 ∧ send g W = rear k 2 ∧
      ∃ a b : k, a ≠ 0 ∧ b ≠ 0 ∧ g x = a • axis k 0 ∧ g y = b • axis k 6 := by
  obtain ⟨g,hg,a,b,ha,hb,hx',hy'⟩ := reduce_lines (hu.quad _ hx) (hw.quad _ hy) hb
  obtain ⟨u,hu',h0,h6,huU⟩ := normalize_front (hg.send_singular hu)
    ((finrank_send _ _).trans hd) (axis_mem_send hx ha hx')
  have hgU : send (g.trans u) U = front k 2 := (send_trans _ _ _).trans huU
  have hu6 : (g.trans u) y = b • axis k 6 := by rw [LinearEquiv.trans_apply, hy', map_smul, h6]
  have hp := hg.trans hu'
  obtain ⟨v,hv,hv0,hv6,hvU,hvW⟩ := normalize_rear (hp.send_singular hw)
    ((finrank_send _ _).trans he) (axis_mem_send hy hb hu6)
    (hgU ▸ (send_perp_disjoint hp).mpr hc)
  exact ⟨(g.trans u).trans v, hp.trans hv, by rw [send_trans, hgU, hvU],
    by rw [send_trans, hvW], a, b, ha, hb,
    by rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hx', map_smul, h0, map_smul, hv0],
    by rw [LinearEquiv.trans_apply, hu6, map_smul, hv6]⟩

theorem singular_planes (hu : Singular U) (hd : Module.finrank k U = 2)
    (hw : Singular W) (he : Module.finrank k W = 2) (hc : Disjoint U (perp W)) :
    ∃ g : Transform k, Preserves g ∧ send g U = front k 2 ∧ send g W = rear k 2 := by
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim hd
  obtain ⟨y,hy,hb⟩ := exists_pair hc hx hn
  obtain ⟨g,hg,h1,h2,-⟩ := singular_planes_at hu hd hw he hc hx hy hb
  exact ⟨g,hg,h1,h2⟩

end SplitG2
