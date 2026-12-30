import AlgGroups.LinearAlgebra.Flags.ChainComplements

/-! # Extending a partial choice of complements -/

variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]

/-- A prescribed antitone choice on any subchain extends. Only the
elements of F must have complements in the chosen sublattice. -/
theorem Set.Finite.antitone_complements_extending {F D : Set α}
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    {p : α → Prop} (hi : ∀ {x y}, p x → p y → p (x ⊓ y)) (hs : ∀ {x y}, p x → p y → p (x ⊔ y))
    (hp : ∀ x ∈ F, p x ∧ ∃ y, p y ∧ IsCompl x y)
    (hd : D ⊆ F) {g : α → α} (hg : AntitoneOn g D)
    (he : ∀ x ∈ D, p (g x) ∧ IsCompl x (g x)) :
    ∃ f : α → α, Antitone f ∧ (∀ x ∈ F, p (f x) ∧ IsCompl x (f x)) ∧ Set.EqOn f g D := by
  classical
  apply Set.Finite.induction_on_subset (motive := fun E _ =>
    ∃ f : α → α, Antitone f ∧ (∀ x ∈ F, p (f x) ∧ IsCompl x (f x)) ∧ Set.EqOn f g E)
    D (hf.subset hd)
  · obtain ⟨f,hf,hy⟩ := hf.antitone_complements hc hi hs hp
    exact ⟨f,hf,hy,Set.eqOn_empty _ _⟩
  · intro u E hu hE _ ih
    obtain ⟨f,hf,hy,heq⟩ := ih
    have hpu := (hp u (hd hu)).1
    obtain ⟨hv,hc'⟩ := he u hu
    let t (x : α) := if x ≤ u then f x ⊓ u ⊔ g u else (f x ⊔ u) ⊓ g u
    refine ⟨t,?_,?_,?_⟩
    · intro x y hxy
      unfold t
      by_cases h : y ≤ u
      · rw [ite_eq_left h,ite_eq_left (hxy.trans h)]
        exact sup_le_sup (inf_le_inf (hf hxy) le_rfl) le_rfl
      · rw [ite_eq_right h]
        split
        · exact inf_le_right.trans le_sup_right
        · exact inf_le_inf (sup_le_sup (hf hxy) le_rfl) le_rfl
    · intro x hx
      unfold t
      obtain ⟨hfx,hcx⟩ := hy x hx
      split
      · next hl => exact ⟨hs (hi hfx hpu) hv,hcx.fit hc' hl⟩
      · next hl =>
          have hle := (hc.total hx (hd hu)).resolve_left hl
          exact ⟨hi (hs hfx hpu) hv,(hcx.dual.fit hc'.dual hle).ofDual⟩
    · rintro x (rfl|hx)
      · unfold t
        rw [ite_eq_left le_rfl,(hy _ (hd hu)).2.symm.inf_eq_bot,bot_sup_eq]
      · unfold t
        rw [heq hx]
        split
        · next hl => rw [inf_sup_assoc_of_le _ (hg (hE hx) hu hl),hc'.sup_eq_top,inf_top_eq]
        · next hl =>
          have hle := (hc.total (hd (hE hx)) (hd hu)).resolve_left hl
          rw [sup_inf_assoc_of_le _ (hg hu (hE hx) hle),hc'.inf_eq_bot,sup_bot_eq]
