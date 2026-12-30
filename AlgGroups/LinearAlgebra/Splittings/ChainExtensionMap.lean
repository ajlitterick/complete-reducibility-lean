import AlgGroups.LinearAlgebra.Splittings.ChainTransport

/-! # Existence of the change of splitting over an arbitrary ring -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- Extend the transport on a lower chain across its last cut U.
The first term acts on U and the second identifies both complements
of U with the same quotient. -/
lemma ChangesSplitting.extend (h : ChangesSplitting F D E f)
    (hmax : ∀ Y ∈ F, Y ≤ U) (hd : IsChain (· ≤ ·) D) (he : IsChain (· ≤ ·) E)
    (hw : W ∈ D) (hz : Z ∈ E) (ha : IsCompl U W) (hb : IsCompl U Z) :
    ChangesSplitting (insert U F) D E
      (f.comp (U.projection W ha) + Z.projection U hb.symm) := by
  have hpres {x : V} (hx : x ∈ U) : f x ∈ U := by
    by_cases hn : x = 0
    · simp [hn]
    obtain ⟨Y,hy,_,ht⟩ := h.unitriangular x hn
    have hl : Y ≤ U := hy.elim (fun he => he ▸ bot_le) (hmax Y)
    simpa using U.add_mem (hl ht) hx
  constructor
  · intro x hn
    rw [LinearMap.add_apply,LinearMap.comp_apply]
    by_cases hx : x ∈ U
    · rw [projection_apply_of_mem_left ha hx,
        (projection_apply_eq_zero_iff hb.symm).mpr hx,add_zero]
      exact h.unitriangular.mono (Set.subset_insert _ _) x hn
    refine ⟨U,.inr (.inl rfl),hx,?_⟩
    have ht := U.sub_mem (hpres (projection_apply_mem ha x)) (sub_projection_mem hb.symm x)
    rwa [sub_sub_eq_add_sub] at ht
  intro Y hy W' hw' Z' hz' hW hZ x hx
  have hle : Y ≤ U := hy.elim (fun h => h.le) (hmax Y)
  have hd' : W ≤ W' := chain_complement_anti hd hw' hw hW ha hle
  have he' : Z ≤ Z' := chain_complement_anti he hz' hz hZ hb hle
  apply Z'.add_mem _ (he' (projection_apply_mem hb.symm x))
  rcases hy with rfl|hy
  · have ht : W' ≤ W := chain_complement_anti hd hw hw' ha hW le_rfl
    rw [LinearMap.comp_apply,(projection_apply_eq_zero_iff ha).mpr (ht hx),map_zero]
    exact Z'.zero_mem
  have hmem : U.projection W ha x ∈ W' := by
    simpa using W'.sub_mem hx (hd' (sub_projection_mem ha x))
  exact h.sends Y hy W' hw' Z' hz' hW hZ _ hmem

theorem exists_change_of_splitting (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E) :
    ∃ f, ChangesSplitting F D E f := by
  revert hd he
  apply h.chain_induction hc
  · exact fun _ _ => ⟨LinearMap.id,.id _,by simp⟩
  intro U B hmax ih hd he
  obtain ⟨f,hf⟩ := ih (hd.subflag (Set.subset_insert _ _)) (he.subflag (Set.subset_insert _ _))
  obtain ⟨W,hw,ha⟩ := hd.complement U (.inl rfl)
  obtain ⟨Z,hz,hb⟩ := he.complement U (.inl rfl)
  exact ⟨_,hf.extend hmax hd.chain he.chain hw hz ha hb⟩

theorem existsUnique_change_of_splitting (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E) :
    ∃! f, ChangesSplitting F D E f := by
  obtain ⟨f,hf⟩ := exists_change_of_splitting h hc hd he
  exact ⟨f,hf,fun _ hg => hg.unique hf h hc hd he⟩

end Submodule
