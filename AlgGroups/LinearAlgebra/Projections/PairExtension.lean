import AlgGroups.LinearAlgebra.Flags.ChainComplements

/-! # Extending a partial choice subject to restrictions on each pair -/

namespace Set.Finite

variable {α : Type*} [Lattice α] {F D : Set α} {r : α → α → Prop}

/-- A single closure operation suffices to turn independent choices
into an antitone selection. Neither modularity nor a condition on the
individual coordinates is needed. -/
theorem antitone_of_fit [Nonempty α] (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (fit : ∀ {x y u v}, r x y → r u v → x ≤ u → r x (y ⊓ u ⊔ v))
    (hp : ∀ x ∈ F, ∃ y, r x y) :
    ∃ f : α → α, Antitone f ∧ ∀ x ∈ F, r x (f x) := by
  classical
  revert hp
  apply hf.chain_induction hc
  · exact fun _ => ⟨fun _ => Classical.arbitrary α,fun _ _ _ => le_rfl,by simp⟩
  intro u E hmax ih h
  obtain ⟨f,ha,he⟩ := ih fun x hx => h x (.inr hx)
  obtain ⟨v,hv⟩ := h u (.inl rfl)
  refine ⟨fun x => if x < u then f x ⊓ u ⊔ v else v,?_,?_⟩
  · intro x y hxy
    by_cases hy : y < u
    · simp only [ite_eq_left hy,ite_eq_left (hxy.trans_lt hy)]
      exact sup_le_sup (inf_le_inf (ha hxy) le_rfl) le_rfl
    simp only [ite_eq_right hy]
    split
    · exact le_sup_right
    · exact le_rfl
  intro x hx
  rcases (show x ≤ u from hx.elim (fun h => h.le) (hmax x)).eq_or_lt with rfl | hlt
  · simpa only [lt_self_iff_false,ite_false] using hv
  simp only [ite_eq_left hlt]
  exact fit (he _ (hx.resolve_left hlt.ne)) hv hlt.le

variable [BoundedOrder α] [IsModularLattice α]

/-- For a pair relation whose second coordinates are complements,
closure under the dual fit allows a partial choice to be prescribed.
At each step it suffices to respect the greatest prescribed lower step. -/
theorem antitone_pairs_extending (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hcomp : ∀ {x y}, r x y → IsCompl x y)
    (fit : ∀ {x y u v}, r x y → r u v → x ≤ u → r x (y ⊓ u ⊔ v))
    (dual : ∀ {x y u v}, r x y → r u v → u ≤ x → r x ((y ⊔ u) ⊓ v))
    (hp : ∀ x ∈ F, ∃ y, r x y) (hd : D ⊆ F) {g : α → α}
    (hg : AntitoneOn g D) (he : ∀ x ∈ D, r x (g x)) :
    ∃ f : α → α, Antitone f ∧ (∀ x ∈ F, r x (f x)) ∧ Set.EqOn f g D := by
  let s (x y : α) := r x y ∧ ∀ a ∈ D, a ≤ x → y ≤ g a
  have hs : ∀ x ∈ F, ∃ y, s x y := by
    intro x hx
    obtain ⟨y,hy⟩ := hp x hx
    have hfin : (D ∩ Set.Iic x).Finite := (hf.subset hd).inter_of_left _
    by_cases hn : (D ∩ Set.Iic x).Nonempty
    · obtain ⟨u,hu,hm⟩ := hfin.exists_maximal hn
      refine ⟨_,dual hy (he u hu.1) hu.2,?_⟩
      intro a ha hl
      have hal := (hc.total (hd ha) (hd hu.1)).elim id (hm ⟨ha,hl⟩)
      exact inf_le_right.trans (hg ha hu.1 hal)
    exact ⟨y,hy,fun a ha hl => (hn ⟨a,ha,hl⟩).elim⟩
  have hf' : ∀ {x y u v}, s x y → s u v → x ≤ u → s x (y ⊓ u ⊔ v) := by
    rintro x y u v ⟨hy,ha⟩ ⟨hv,hb⟩ hl
    exact ⟨fit hy hv hl,fun a hd h => sup_le (inf_le_left.trans (ha _ hd h))
      (hb _ hd (h.trans hl))⟩
  obtain ⟨f,ha,hy⟩ := hf.antitone_of_fit hc hf' hs
  refine ⟨f,ha,fun x hx => (hy x hx).1,?_⟩
  intro x hx
  have hy' := hy x (hd hx)
  exact (le_iff_eq_of_codisjoint_of_disjoint (hcomp hy'.1).symm.codisjoint
    (hcomp (he x hx)).disjoint).mp (hy'.2 x hx le_rfl)

end Set.Finite
