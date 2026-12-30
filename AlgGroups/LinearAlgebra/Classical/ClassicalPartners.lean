import AlgGroups.LinearAlgebra.Classical.ClassicalForm

/-! # Null partners without restrictions on the characteristic -/

open LinearMap Module Submodule

universe u v

namespace AlgebraicGeometry.GroupScheme

variable {k : Type u} [Field k] {V : Type v} [AddCommGroup V] [Module k V]

namespace ClassicalForm

variable {D : ClassicalForm k V} {U W : Submodule k V} {x y : V}
variable [FiniteDimensional k V]

lemma double_orthogonal (D : ClassicalForm k V) (U : Submodule k V) :
    D.B.orthogonal (D.B.orthogonal U) = U ⊔ D.B.orthogonal ⊤ := by
  have hr : D.B.orthogonal ⊤ ≤ D.B.orthogonal U := BilinForm.orthogonal_le le_top
  have h1 := BilinForm.finrank_add_finrank_orthogonal D.refl U
  have h2 := BilinForm.finrank_add_finrank_orthogonal D.refl (D.B.orthogonal U)
  rw [inf_eq_right.mpr hr] at h2
  have h3 := finrank_sup_add_finrank_inf_eq U (D.B.orthogonal ⊤)
  symm
  exact eq_of_le_of_finrank_le (sup_le (BilinForm.le_orthogonal_orthogonal D.refl)
    (BilinForm.orthogonal_le le_top)) (by omega)

/-- On singular vectors double orthogonality really is involutive. -/
lemma Null.of_double (h : D.Null U) (hx : D.Q x = 0)
    (ho : x ∈ D.B.orthogonal (D.B.orthogonal U)) : x ∈ U := by
  rw [double_orthogonal] at ho
  obtain ⟨u, hu, r, hr, rfl⟩ := mem_sup.mp ho
  rw [add_of_orthogonal (hr u mem_top), h.2 _ hu, zero_add] at hx
  have hz : r = 0 := D.regular _ hx fun y => D.refl _ _ (hr y mem_top)
  rwa [hz, add_zero]

lemma Null.rank (h : D.Null U) :
    finrank k U + finrank k (D.B.orthogonal U) = finrank k V := by
  rw [BilinForm.finrank_add_finrank_orthogonal D.refl, h.radical.eq_bot, finrank_bot, add_zero]

lemma Null.orthogonal_injective (h : D.Null U) (h' : D.Null W)
    (he : D.B.orthogonal U = D.B.orthogonal W) : U = W := by
  have aux {X Y : Submodule k V} (hx : D.Null X) (hy : D.Null Y)
      (he : D.B.orthogonal X = D.B.orthogonal Y) : X ≤ Y := by
    intro x hm
    apply hy.of_double (hx.2 _ hm)
    rw [← he]
    exact BilinForm.le_orthogonal_orthogonal D.refl hm
  exact le_antisymm (aux h h' he) (aux h' h he.symm)

/-- Perfect pairing gives both direct sums, even when the bilinear
form itself is degenerate. -/
lemma compl_of_disjoint (h : Disjoint U (D.B.orthogonal W))
    (h' : Disjoint W (D.B.orthogonal U)) : IsCompl U (D.B.orthogonal W) := by
  have h1 := BilinForm.finrank_add_finrank_orthogonal D.refl U
  have h2 := BilinForm.finrank_add_finrank_orthogonal D.refl W
  have h3 := finrank_sup_add_finrank_inf_eq U (D.B.orthogonal W)
  have h4 := finrank_sup_add_finrank_inf_eq W (D.B.orthogonal U)
  rw [h.eq_bot, finrank_bot] at h3
  rw [h'.eq_bot, finrank_bot] at h4
  have h5 := finrank_le (W ⊔ D.B.orthogonal U)
  exact ⟨h, codisjoint_iff.mpr (eq_top_of_finrank_eq ((finrank_le _).antisymm (by omega)))⟩

omit [FiniteDimensional k V] in
lemma disjoint_line (h : Disjoint W (D.B.orthogonal U))
    (hx : x ∈ U) (ho : x ∈ D.B.orthogonal W) (he : D.B x y ≠ 0) :
    Disjoint (W ⊔ k ∙ y) (D.B.orthogonal U) := by
  apply Submodule.disjoint_def.mpr
  intro v hv hv'
  obtain ⟨w, hw, z, hz, rfl⟩ := mem_sup.mp hv
  obtain ⟨a, rfl⟩ := mem_span_singleton.mp hz
  have hh := hv' x hx
  rw [map_add, D.refl _ _ (ho w hw), zero_add, map_smul, smul_eq_mul] at hh
  have ha := (mul_eq_zero.mp hh).resolve_right he
  rw [ha, zero_smul, add_zero] at hv' ⊢
  exact Submodule.disjoint_def.mp h w hw hv'

/-- Every partial null partner can be extended to a full one. -/
theorem Null.extend_partner (hu : D.Null U) (hw : D.Null W)
    (hd : Disjoint W (D.B.orthogonal U)) :
    ∃ Z, W ≤ Z ∧ D.Null Z ∧ IsCompl Z (D.B.orthogonal U) ∧ IsCompl U (D.B.orthogonal Z) := by
  let S := {Z | W ≤ Z ∧ D.Null Z ∧ Disjoint Z (D.B.orthogonal U)}
  obtain ⟨Z, ⟨hle, hz, hz'⟩, hmax⟩ := wellFounded_gt.has_min S ⟨W, le_rfl, hw, hd⟩
  suffices ht : Disjoint U (D.B.orthogonal Z) from
    ⟨Z, hle, hz, compl_of_disjoint hz' ht, compl_of_disjoint ht hz'⟩
  apply Submodule.disjoint_def.mpr
  intro v hv ho
  by_contra hn
  have he : ∃ y ∈ D.B.orthogonal Z, D.B v y ≠ 0 := by
    by_contra! h
    have hm := hz.of_double (hu.2 v hv) (fun y hy => D.refl _ _ (h y hy))
    exact hn (Submodule.disjoint_def.mp hz' v hm (hu.1 hv))
  obtain ⟨y, hy, hy'⟩ := he
  obtain ⟨a, ha⟩ := adjust (hu.2 v hv) hy'
  have hp : D.B v (a • v + y) ≠ 0 := by
    rwa [map_add, map_smul, self (hu.2 v hv), smul_zero, zero_add]
  apply hmax (Z ⊔ k ∙ (a • v + y))
    ⟨hle.trans le_sup_left, hz.line ha ((D.B.orthogonal Z).add_mem
      ((D.B.orthogonal Z).smul_mem _ ho) hy), disjoint_line hz' hv ho hp⟩
  refine lt_of_le_not_ge le_sup_left fun hle' => hp (D.refl _ _ (ho _ (hle' ?_)))
  exact mem_sup_right (mem_span_singleton_self _)

theorem Null.partner (hu : D.Null U) :
    ∃ W, D.Null W ∧ IsCompl W (D.B.orthogonal U) ∧ IsCompl U (D.B.orthogonal W) := by
  obtain ⟨W, -, hw⟩ := hu.extend_partner D.null_bot disjoint_bot_left
  exact ⟨W, hw⟩

end ClassicalForm

end AlgebraicGeometry.GroupScheme
