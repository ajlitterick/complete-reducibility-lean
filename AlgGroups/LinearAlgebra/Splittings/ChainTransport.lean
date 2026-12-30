import AlgGroups.LinearAlgebra.Splittings.ChainUnitriangular

/-! # Changing the splitting of a chain -/

namespace Submodule

variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
    {F D E B : Set (Submodule R V)} {f g : V →ₗ[R] V}
    {U W Y Z : Submodule R V}

/-- D contains a choice of complement for every member of F.
Additional members of D are harmless. -/
structure SplitsChain (F D : Set (Submodule R V)) : Prop where
  chain : IsChain (· ≤ ·) D
  complement : ∀ U ∈ F, ∃ W ∈ D, IsCompl U W

lemma SplitsChain.subflag (h : SplitsChain F D) (hb : B ⊆ F) : SplitsChain B D :=
  ⟨h.chain,fun U hu => h.complement U (hb hu)⟩

/-- In any chain, complements are automatically antitone. -/
lemma chain_complement_anti (hc : IsChain (· ≤ ·) D)
    (hw : W ∈ D) (hz : Z ∈ D) (hy : IsCompl Y W) (hu : IsCompl U Z)
    (h : Y ≤ U) : Z ≤ W := by
  rcases hc.total hz hw with h' | h'
  · exact h'
  have he := (le_iff_eq_of_codisjoint_of_disjoint hy.symm.codisjoint
    (hu.disjoint.mono_left h)).mp h'
  exact he.ge

/-- A map inducing the identity on the graded module and respecting
the prescribed complements. -/
structure ChangesSplitting (F D E : Set (Submodule R V)) (f : V →ₗ[R] V) : Prop where
  unitriangular : UnitriangularOn F f
  sends : ∀ U ∈ F, ∀ W ∈ D, ∀ Z ∈ E, IsCompl U W → IsCompl U Z → ∀ x ∈ W, f x ∈ Z

lemma ChangesSplitting.id (F : Set (Submodule R V)) (hd : IsChain (· ≤ ·) D) :
    ChangesSplitting F D D (LinearMap.id : V →ₗ[R] V) :=
  ⟨.id F,fun _ _ _ hw _ hz h h' _ hx => chain_complement_anti hd hz hw h' h le_rfl hx⟩

lemma ChangesSplitting.comp (hg : ChangesSplitting F E B g)
    (hf : ChangesSplitting F D E f) (hc : IsChain (· ≤ ·) F) (he : SplitsChain F E) :
    ChangesSplitting F D B (g.comp f) := by
  refine ⟨hg.unitriangular.comp hf.unitriangular hc,?_⟩
  intro U hu W hw Z hz h h' x hx
  obtain ⟨Y,hy,ht⟩ := he.complement U hu
  exact hg.sends U hu _ hy _ hz ht h' _ (hf.sends U hu _ hw _ hy h ht x hx)

/-- Uniqueness only needs a minimal step on which two maps differ.
At such a step their difference is in a smaller step and also
in its chosen complement. -/
theorem eq_of_splitting_difference (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hdelta : ∀ x, x ≠ 0 → ∃ U ∈ insert ⊥ F, x ∉ U ∧ f x - g x ∈ U)
    (hsplit : ∀ U ∈ F, ∃ W Z, IsCompl U W ∧ IsCompl U Z ∧ ∀ x ∈ W, f x - g x ∈ Z) :
    f = g := by
  by_contra hne
  let S := {U ∈ insert (⊤ : Submodule R V) F | ∃ x ∈ U, f x ≠ g x}
  have hs : S.Nonempty := by
    by_contra h0
    apply hne
    apply LinearMap.ext
    intro x
    by_contra hm
    exact h0 ⟨⊤,.inl rfl,x,mem_top,hm⟩
  obtain ⟨U,⟨hu,x,hx,hne⟩,hmin⟩ :=
    ((h.insert ⊤).subset (show S ⊆ insert ⊤ F from fun _ hh => hh.1)).exists_minimal hs
  have hx0 : x ≠ 0 := fun h => hne (by simp [h])
  obtain ⟨W,hw,hn,ht⟩ := hdelta x hx0
  rcases hw with rfl|hw
  · exact hne (sub_eq_zero.mp ht)
  have hwu : W ≤ U :=
    ((hc.insert (a := ⊤) fun _ _ _ => .inr le_top).total (.inr hw) hu).resolve_right
      fun h => hn (h hx)
  obtain ⟨Y,Z,hy',hz',hmap⟩ := hsplit W hw
  obtain ⟨w,hw',y,hyw,rfl⟩ := mem_sup.mp (hy'.sup_eq_top.ge (mem_top (x := x)))
  have hfg : f w = g w := by
    by_contra hn'
    exact hn (hmin ⟨.inr hw,w,hw',hn'⟩ hwu hx)
  have hdiff : f y - g y ∈ W := by simpa only [map_add,hfg,add_sub_add_left_eq_sub] using ht
  have heq := sub_eq_zero.mp (disjoint_def.mp hz'.disjoint _ hdiff (hmap y hyw))
  exact hne (by rw [map_add,map_add,hfg,heq])

theorem ChangesSplitting.unique (hf : ChangesSplitting F D E f)
    (hg : ChangesSplitting F D E g) (h : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : SplitsChain F D) (he : SplitsChain F E) : f = g := by
  apply eq_of_splitting_difference h hc (fun _ => hf.unitriangular.difference hg.unitriangular hc)
  intro U hu
  obtain ⟨W,hw,ha⟩ := hd.complement U hu
  obtain ⟨Z,hz,hb⟩ := he.complement U hu
  exact ⟨W,Z,ha,hb,fun x hx => Z.sub_mem (hf.sends U hu W hw Z hz ha hb x hx)
    (hg.sends U hu W hw Z hz ha hb x hx)⟩

end Submodule
