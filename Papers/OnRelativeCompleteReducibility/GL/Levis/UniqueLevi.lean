import Papers.OnRelativeCompleteReducibility.GL.Levis.UniqueOpposite
import Papers.OnRelativeCompleteReducibility.GL.Levis.ExceptionalShear

/-! # Sharp uniqueness criterion for Levi-stable opposite flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

variable {w : n → ℤ} {m : ℤ} {i j : n}

/-- Classification of the exceptional cuts, in both directions. -/
theorem exceptional_cut_iff :
    (∃ W, Stable (dynamicLevi k _ (cocharOfWeights k w)) {W} ∧
      IsCompl (levelGE k w m) W ∧ W ≠ levelGE k (-w) (1-m)) ↔
    Subsingleton kˣ ∧ ∃ i j, SingleWeight w i ∧ SingleWeight w j ∧ w i < m ∧ m ≤ w j := by
  constructor
  · rintro ⟨W,hs,hc,hn⟩
    exact exceptional_cut hs hc hn
  · rintro ⟨h,i,j,hi,hj,hl,hu⟩
    exact alternate_complement hi hj hl hu

lemma stable_low_cut (h : levelGE k w m ∈ steps (dynamicParabolic k _ (cocharOfWeights k w))) :
    Stable (dynamicLevi k _ (cocharOfWeights k w)) {levelGE k (-w) (1-m)} := by
  obtain ⟨W,hw,hc⟩ := (opposite_weights w).1 _ h
  obtain ⟨_,_,l,rfl⟩ := (steps_weights _).mp hw
  rw [← dynamicParabolic_inter_neg,neg_cocharOfWeights,← level_compl_unique _ _ _ _ hc]
  exact stable_of_step (steps_anti inf_le_right hw)

/-- Exactly one Levi-stable opposite exists unless the field has only
one unit and there are two different one-dimensional weight spaces. -/
theorem unique_levi_opposite_iff (k : Type u) [Field k] (w : n → ℤ) :
    (∃! D, IsStepFlag D ∧ Opposite (steps (dynamicParabolic k _ (cocharOfWeights k w))) D ∧
      D ⊆ steps (dynamicLevi k _ (cocharOfWeights k w))) ↔
    Nontrivial kˣ ∨ {i | SingleWeight w i}.Subsingleton := by
  rw [unique_opposite_iff_unique_cuts (flag_weights w)
    (steps_anti (dynamicLevi_le_dynamicParabolic _ _ _))]
  constructor
  · intro h
    rcases subsingleton_or_nontrivial kˣ with hk|hk
    · right
      have hle (i j : n) (hi : SingleWeight w i) (hj : SingleWeight w j) : w j ≤ w i := by
        by_contra! hl
        have hb : levelGE k w (w j) ≠ ⊥ := by
          intro he
          have he' := (single_mem_level_iff (k := k) w (w j) j).mpr le_rfl
          rw [he] at he'
          simpa using congrFun (show (Pi.single j (1 : k) : n → k) = 0 from he') j
        have ht : levelGE k w (w j) ≠ ⊤ :=
          fun he => hl.not_ge ((single_mem_level_iff (k := k) w (w j) i).mp (by rw [he]; trivial))
        have hu := (steps_weights w).mpr ⟨hb,ht,w j,rfl⟩
        obtain ⟨W,hs,hc,hn⟩ := alternate_complement (k := k) hi hj hl le_rfl
        exact hn ((h _ hu).unique ⟨hs,hc⟩ ⟨stable_low_cut hu,level_compl _ _⟩)
      intro i hi j hj
      exact (show SingleWeight w j from hj) i (le_antisymm (hle j i hj hi) (hle i j hi hj))
    · exact .inl hk
  · intro h U hu
    obtain ⟨_,_,m,rfl⟩ := (steps_weights w).mp hu
    refine ⟨_,⟨stable_low_cut hu,level_compl w m⟩,?_⟩
    rintro W ⟨hs,hc⟩
    by_contra hn
    obtain ⟨hk,i,j,hi,hj,hl,hj'⟩ := exceptional_cut hs hc hn
    rcases h with h|h
    · obtain ⟨x,y,hxy⟩ := h
      exact hxy (hk.elim x y)
    · exact (hl.trans_le hj').ne (congrArg w (h hi hj))

end AlgebraicGeometry.GroupScheme.«GL»
