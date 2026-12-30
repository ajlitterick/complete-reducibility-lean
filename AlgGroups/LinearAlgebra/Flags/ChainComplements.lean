import AlgGroups.LinearAlgebra.Flags.ChainExtension

/-! # Choosing compatible complements along a finite chain -/

variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]

/-- Adjust a complement of x to contain a chosen complement of the upper step u. -/
theorem IsCompl.fit {x y u v : α} (h : IsCompl x y) (hu : IsCompl u v) (hle : x ≤ u) :
    IsCompl x (y ⊓ u ⊔ v) := by
  have he : x ⊔ y ⊓ u = u := by rw [← sup_inf_assoc_of_le _ hle,h.sup_eq_top,top_inf_eq]
  refine ⟨(h.disjoint.mono_right inf_le_left).disjoint_sup_right_of_disjoint_sup_left ?_,?_⟩
  · rw [he]
    exact hu.disjoint
  · rw [codisjoint_iff,← sup_assoc,he,hu.sup_eq_top]

/-- In a bounded modular lattice, a finite chain whose elements have
complements in a sublattice admits an antitone choice of such complements.
The sublattice need not be complemented outside the given chain. -/
theorem Set.Finite.antitone_complements {F : Set α} (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    {p : α → Prop} (hi : ∀ {x y}, p x → p y → p (x ⊓ y)) (hs : ∀ {x y}, p x → p y → p (x ⊔ y))
    (hp : ∀ x ∈ F, p x ∧ ∃ y, p y ∧ IsCompl x y) :
    ∃ f : α → α, Antitone f ∧ ∀ x ∈ F, p (f x) ∧ IsCompl x (f x) := by
  classical
  revert hp
  apply hf.chain_induction hc
  · exact fun _ => ⟨fun _ => ⊥,fun _ _ _ => le_rfl,by simp⟩
  · intro u D hmax ih h
    obtain ⟨f,hf,he⟩ := ih fun x hx => h x (.inr hx)
    obtain ⟨hu,v,hv,hc⟩ := h u (.inl rfl)
    refine ⟨(fun x => if x < u then f x ⊓ u ⊔ v else v),?_,?_⟩
    · intro x y hxy
      by_cases hy : y < u
      · simp only [ite_eq_left hy,ite_eq_left (hxy.trans_lt hy)]
        exact sup_le_sup (inf_le_inf (hf hxy) le_rfl) le_rfl
      · simp only [ite_eq_right hy]
        split
        · exact le_sup_right
        · exact le_rfl
    · intro x hx
      rcases (show x ≤ u from hx.elim (fun h => h.le) (hmax x)).eq_or_lt with rfl | hlt
      · simpa only [lt_self_iff_false,ite_false] using And.intro hv hc
      · obtain ⟨hfx,hcx⟩ := he x (hx.resolve_left hlt.ne)
        simp only [ite_eq_left hlt]
        exact ⟨hs (hi hfx hu) hv,hcx.fit hc hlt.le⟩
