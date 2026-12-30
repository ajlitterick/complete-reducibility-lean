import AlgGroups.LinearAlgebra.Flags.ChainExtension

/-! # One basis adapted to a pair of finite flags -/

open Module

namespace Submodule

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
  {F D : Set (Submodule k V)}

private def grid (F D : Set (Submodule k V)) : Prop :=
  ∃ (W : Submodule k V) (s : Set V), (W = ⊥ ∨ W ∈ F) ∧ s ⊆ W ∧ LinearIndepOn k id s ∧
    ∀ U ∈ F, ∀ Z ∈ D, SpansInside s (U ⊓ Z)

private theorem build_grid (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    (hd : D.Finite) (he : IsChain (· ≤ ·) D) : grid F D := by
  apply hf.chain_induction hc (P := fun E => grid E D)
  · exact ⟨⊥,∅,.inl rfl,Set.empty_subset _,linearIndepOn_empty _ _,by simp⟩
  · rintro U E hmax ⟨W,s,hw,hs,hi,h⟩
    have hle : W ≤ U := hw.elim (fun h => h.symm ▸ bot_le) (hmax W)
    have hrow (Z) (hz : Z ∈ D) : SpansInside s (W ⊓ Z) := by
      rcases hw with rfl | hw
      · rw [bot_inf_eq]
        exact SpansInside.bot s
      · exact h W hw Z hz
    obtain ⟨b,hsb,hb,hb',hg⟩ := extend_row hd he hi hs hle hrow
    refine ⟨U,b,.inr (.inl rfl),?_,hb,?_⟩
    · intro x hx
      rcases hb' x hx with hx | ⟨_,_,hx⟩
      · exact hle (hs hx)
      · exact hx.1
    · rintro X (rfl|hx) Z hz
      · exact hg Z hz
      · exact (h X hx Z hz).mono hsb

/-- A common basis for all pairwise intersections of two finite chains.
Adding the ambient space to both chains recovers their individual steps.
The division ring may be noncommutative and V need not have finite dimension. -/
theorem exists_grid_basis {ι : Type*} (a : Basis ι k V)
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : D.Finite) (he : IsChain (· ≤ ·) D) :
    ∃ b : Basis ι k V, ∀ U ∈ insert ⊤ F, ∀ W ∈ insert ⊤ D,
      SpansInside (Set.range b) (U ⊓ W) := by
  classical
  obtain ⟨_,s,-,-,hi,h⟩ := build_grid (hf.insert ⊤) (hc.insert fun _ _ _ => .inr le_top)
    (hd.insert ⊤) (he.insert fun _ _ _ => .inr le_top)
  let c := Basis.extend hi
  let e := c.indexEquiv a
  have hs : s ⊆ Set.range (c.reindex e) := by
    intro x hx
    have hx' : x ∈ Set.range c := by
      rw [show c = Basis.extend hi from rfl,Basis.range_extend]
      exact hi.subset_extend _ hx
    obtain ⟨i,rfl⟩ := hx'
    exact ⟨e i,by simp⟩
  exact ⟨_,fun U hu W hw => (h U hu W hw).mono hs⟩

/-- Simultaneous version of the adapted basis theorem. -/
theorem exists_pair_adapted_basis {ι : Type*} (a : Basis ι k V)
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F) (hd : D.Finite) (he : IsChain (· ≤ ·) D) :
    ∃ b : Basis ι k V, ∀ U ∈ F ∪ D, U ≤ span k (Set.range b ∩ (U : Set V)) := by
  obtain ⟨b,h⟩ := exists_grid_basis a hf hc hd he
  refine ⟨b,?_⟩
  rintro U (hu|hu)
  · simpa only [inf_top_eq,SpansInside] using h U (.inr hu) ⊤ (.inl rfl)
  · simpa only [top_inf_eq,SpansInside] using h ⊤ (.inl rfl) U (.inr hu)

end Submodule
