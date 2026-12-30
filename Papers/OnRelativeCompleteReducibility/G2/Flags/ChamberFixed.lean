import Papers.OnRelativeCompleteReducibility.G2.Flags.Incidence

/-! # The singular subspaces fixed by a chamber -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k] {F : Set (Space k)} {U W : Space k} {x : V k}

/-- Two short operations suffice on the first three coordinates. -/
lemma Forced.front_zero (h : Forced (standardChamber k) U)
    (hn : axis k 0 ∉ U) (hx : x ∈ U) (hf : x ∈ front k 3) : x = 0 := by
  obtain ⟨a,b,c,d⟩ := mem_front_3.mp hf
  have h0 {s : k} (he : s • axis k 0 ∈ U) : s = 0 :=
    by_contra fun hs => hn ((U.smul_mem_iff hs).mp he)
  have h1 : x 1 = 0 := by
    apply h0
    have he : x 1 • axis k 0 = positive .short2 1 x - x := by
      ext i
      fin_cases i <;> simp [positive,shortC_apply,a,b,c,d]
    rw [he]
    exact U.sub_mem (h.positive_mem _ _ hx) hx
  have h2 : x 2 = 0 := by
    apply h0
    have he : x 2 • axis k 0 = x - positive .short1 1 x := by
      ext i
      fin_cases i <;> simp [positive,shortB_apply,a,b,c,d]
    rw [he]
    exact U.sub_mem hx (h.positive_mem _ _ hx)
  have he : x = x 0 • axis k 0 := by
    ext i
    fin_cases i <;> simp [a,b,c,d,h1,h2]
  have hz : x 0 = 0 := h0 (he ▸ hx)
  rw [he,hz,zero_smul]

lemma Forced.first_axis (h : Forced (standardChamber k) U)
    (hx : x ∈ U) (hn : x ≠ 0) (hq : q x = 0) : axis k 0 ∈ U := by
  by_contra ha
  have he := h.front_zero ha (U.sub_mem (h.positive_mem .longA 1 hx) hx)
    (mem_front_3.mpr (by simp [positive,longFirst_apply]))
  have hd := h.front_zero ha (U.sub_mem (h.positive_mem .longB 1 hx) hx)
    (mem_front_3.mpr (by simp [positive,longSecond_apply]))
  have h5 : x 5 = 0 := by simpa [positive,longFirst_apply] using congrFun he 0
  have h6 : x 6 = 0 := by simpa [positive,longFirst_apply] using congrFun he 1
  have h4 : x 4 = 0 := by simpa [positive,longSecond_apply] using congrFun hd 0
  have h3 : x 3 = 0 := by simpa [q,h4,h5,h6] using hq
  exact hn (h.front_zero ha hx (mem_front_3.mpr ⟨h3,h4,h5,h6⟩))

lemma Forced.standard_line (h : Forced (standardChamber k) U) (hu : IsLine U) :
    U = front k 1 := by
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim hu.2
  exact front_one_eq hu.2 (h.first_axis hx hn (hu.1.quad _ hx))

lemma Forced.standard_plane (h : Forced (standardChamber k) U) (hu : IsPlane U) :
    U = front k 2 := by
  obtain ⟨x,hx,hn⟩ := exists_nonzero_of_dim hu.2
  have ha := h.first_axis hx hn (hu.1.quad _ hx)
  have hf := hu.1.le_front_three ha
  by_cases hb : axis k 1 ∈ U
  · exact front_two_eq hu.2 ha hb
  apply Submodule.eq_of_le_of_finrank_eq _ (hu.2.trans (dim_front (by decide)).symm)
  intro y hy
  obtain ⟨a,b,c,d⟩ := mem_front_3.mp (hf hy)
  refine mem_front_2.mpr ⟨?_,a,b,c,d⟩
  by_contra hs
  apply hb
  apply (U.smul_mem_iff hs).mp
  have he : y 2 • axis k 1 = positive .longC 1 y - y := by
    ext i
    fin_cases i <;> simp [positive,up_apply,c]
  rw [he]
  exact U.sub_mem (h.positive_mem _ _ hy) hy

theorem Chamber.unique_singular (hu : IsLine U) (hw : IsPlane W) (hle : U ≤ W)
    {Z : Space k} (h : Forced (lineFlag U ∪ planeFlag W) Z) :
    (IsLine Z → Z = U) ∧ (IsPlane Z → Z = W) := by
  obtain ⟨v,hv,h1,h2⟩ := incident_normal_form hu hw hle
  have hh := h.send_by hv
  rw [Set.image_union,hv.send_lineFlag,hv.send_planeFlag,h1,h2] at hh
  change Forced (standardChamber k) (send v Z) at hh
  exact ⟨fun hz => (send v).injective ((hh.standard_line (hz.send_by hv)).trans h1.symm),
    fun hz => (send v).injective ((hh.standard_plane (hz.send_by hv)).trans h2.symm)⟩

end SplitG2
