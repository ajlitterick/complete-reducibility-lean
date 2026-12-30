import Mathlib.Data.Set.Card
import Mathlib.Order.Preorder.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Splitting two finite chains simultaneously

No bound on the dimension of the vector space is needed. We first
extend a basis along one row of the grid of pairwise intersections.
-/

open Module Submodule

namespace Set.Finite

theorem chain_induction {α : Type*} [PartialOrder α] {F : Set α}
    (hf : F.Finite) (hc : IsChain (· ≤ ·) F)
    {P : Set α → Prop} (empty : P ∅)
    (step : ∀ U D, (∀ W ∈ D, W ≤ U) → P D → P (insert U D)) : P F := by
  by_cases hn : F.Nonempty
  · obtain ⟨U,hu,hmax⟩ := hf.exists_maximal hn
    have hs : F \ {U} ⊂ F := Set.sdiff_singleton_ssubset.mpr hu
    have hi := chain_induction (hf.subset hs.1) (hc.mono hs.1) empty step
    have he : insert U (F \ {U}) = F := by
      rw [Set.insert_sdiff_singleton,Set.insert_eq_of_mem hu]
    exact he ▸ step U _ (fun W hw => (hc.total hw.1 hu).elim id (hmax hw.1)) hi
  · rwa [Set.not_nonempty_iff_eq_empty.mp hn]
termination_by F.ncard
decreasing_by exact Set.ncard_lt_ncard hs hf

end Set.Finite

namespace Submodule

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]
  {s t : Set V} {W U : Submodule k V} {F D : Set (Submodule k V)}

/-- Those elements of the set which lie in the subspace suffice to span it. -/
def SpansInside (s : Set V) (W : Submodule k V) : Prop :=
  W ≤ span k (s ∩ (W : Set V))

lemma SpansInside.mono (h : SpansInside s W) (hst : s ⊆ t) : SpansInside t W :=
  le_trans h (span_mono (Set.inter_subset_inter_left _ hst))

lemma SpansInside.bot (s : Set V) : SpansInside s (⊥ : Submodule k V) := bot_le

/-- The additions to s all lie in U. In a linear combination giving an
element of U the contribution from s must lie in W ∩ U. -/
lemma SpansInside.extend (h : SpansInside s (W ⊓ U)) (hw : s ⊆ W)
    (hst : s ⊆ t) (ht : t ⊆ s ∪ (U : Set V)) (hu : U ≤ span k t) :
    SpansInside t U := by
  let L := span k (t ∩ (U : Set V))
  have hlu : L ≤ U := span_le.mpr Set.inter_subset_right
  have hle : span k t ≤ W ⊔ L := by
    apply span_le.mpr
    intro x hx
    rcases ht hx with hs | hz
    · exact mem_sup_left (hw hs)
    · exact mem_sup_right (subset_span ⟨hx,hz⟩)
  have hi : W ⊓ U ≤ L := le_trans h (span_mono fun _ hx => ⟨hst hx.1,hx.2.2⟩)
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (hle (hu hx))
  have hyu : y ∈ U := by simpa using U.sub_mem hx (hlu hz)
  exact L.add_mem (hi ⟨hy,hyu⟩) hz

lemma extend_row (hf : D.Finite) (hc : IsChain (· ≤ ·) D)
    (hi : LinearIndepOn k id s) (hw : s ⊆ W) (hle : W ≤ U)
    (h : ∀ Z ∈ D, SpansInside s (W ⊓ Z)) :
    ∃ b : Set V, s ⊆ b ∧ LinearIndepOn k id b ∧
      (∀ x ∈ b, x ∈ s ∨ ∃ Z ∈ D, x ∈ U ⊓ Z) ∧
      ∀ Z ∈ D, SpansInside b (U ⊓ Z) := by
  revert h
  refine hf.chain_induction hc (P := fun E => (∀ Z ∈ E, SpansInside s (W ⊓ Z)) →
    ∃ b : Set V, s ⊆ b ∧ LinearIndepOn k id b ∧
      (∀ x ∈ b, x ∈ s ∨ ∃ Z ∈ E, x ∈ U ⊓ Z) ∧
      ∀ Z ∈ E, SpansInside b (U ⊓ Z)) ?_ ?_
  · intro _
    exact ⟨s,le_rfl,hi,fun _ hx => .inl hx,by simp⟩
  · intro Z E hmax ih h
    obtain ⟨b,hsb,hb,hb',hg⟩ := ih (fun X hx => h X (.inr hx))
    let P := U ⊓ Z
    have hbP : b ⊆ s ∪ (P : Set V) := by
      intro x hx
      rcases hb' x hx with hs | ⟨X,hX,hx⟩
      · exact .inl hs
      · exact .inr ⟨hx.1,hmax X hX hx.2⟩
    obtain ⟨t,ht,hbt,hpt,hit⟩ := exists_linearIndepOn_id_extension hb hbP
    have hst := hsb.trans hbt
    refine ⟨t,hst,hit,?_,?_⟩
    · intro x hx
      exact (ht hx).imp_right fun hy => ⟨Z,.inl rfl,hy⟩
    · rintro X (rfl|hx)
      · have hs : SpansInside s (W ⊓ (U ⊓ X)) := by
          rw [← inf_assoc,inf_eq_left.mpr hle]
          exact h X (.inl rfl)
        exact hs.extend hw hst ht (fun _ hy => hpt (.inr hy))
      · exact (hg X hx).mono hbt

end Submodule
