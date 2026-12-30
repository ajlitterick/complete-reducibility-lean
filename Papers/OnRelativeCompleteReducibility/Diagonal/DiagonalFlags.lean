import Papers.OnRelativeCompleteReducibility.GL.Flags.SubspaceTest
import Papers.OnRelativeCompleteReducibility.Diagonal.TwoWeightTest

/-! # Complement tests for diagonal subgroup schemes over arbitrary fields -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

lemma stable_weights (w : Fin d → ℤ) :
    Stable H (steps (dynamicParabolic k _ (cocharOfWeights k w))) ↔
      H ≤ dynamicParabolic k _ (cocharOfWeights k w) := by
  rw [stable_iff, flagStab_steps_weights]

lemma diagonal_appears (hk : K ≤ diagonalTorus k d) :
    Appears K U ↔ U ≠ ⊥ ∧ U ≠ ⊤ ∧
      ∃ w ∈ allowedWeights K, ∃ m, U = levelGE k w m := by
  constructor
  · rintro ⟨_, ⟨P, hp, rfl⟩, hu⟩
    obtain ⟨w, hw, rfl⟩ := (diagonalSubgroup_parabolic_iff hk).mp hp
    exact ⟨hu.1, hu.2.1, w, hw, ((steps_weights w).mp hu).2.2⟩
  · rintro ⟨hb, ht, w, hw, he⟩
    exact ⟨_, ⟨_, (diagonalSubgroup_parabolic_iff hk).mpr ⟨w, hw, rfl⟩, rfl⟩,
      (steps_weights w).mpr ⟨hb, ht, he⟩⟩

/-- Even without the singleton hypothesis a stable allowed complement
for every appearing invariant subspace implies relative CR. -/
theorem ComplementTest.diagonal (h : ComplementTest K H) (hk : K ≤ diagonalTorus k d) :
    IsRelativelyGCompletelyReducible k _ K H := by
  apply (diagonalSubgroup_relativeCR_iff hk).mpr
  intro w hw hp
  rw [← dynamicParabolic_inter_neg, neg_cocharOfWeights]
  refine le_inf hp ((stable_weights _).mp ?_)
  intro W hw'
  obtain ⟨U, hu, hc⟩ := (opposite_weights w).2 W hw'
  have ha : Appears K U := ⟨_, ⟨_, (diagonalSubgroup_parabolic_iff hk).mpr
    ⟨w, hw, rfl⟩, rfl⟩, hu⟩
  obtain ⟨V, hv, hs, hc'⟩ := h U ha (((stable_weights w).mpr hp).subfamily
    (Set.singleton_subset_iff.mpr hu))
  obtain ⟨-, -, v, -, l, rfl⟩ := (diagonal_appears hk).mp hv
  obtain ⟨-, -, m, rfl⟩ := (steps_weights w).mp hu
  obtain ⟨-, -, r, rfl⟩ := (steps_weights (-w)).mp hw'
  rw [level_compl_unique w (-w) m r hc.symm, ← level_compl_unique w v m l hc']
  exact hs _ rfl

theorem SingleSteps.diagonal_iff (h : SingleSteps K) (hk : K ≤ diagonalTorus k d) :
    IsRelativelyGCompletelyReducible k _ K H ↔ ComplementTest K H := by
  refine ⟨?_, fun hc => hc.diagonal hk⟩
  intro hc U hu hs
  obtain ⟨P, hp, he⟩ := h U hu
  obtain ⟨w, hw, rfl⟩ := (diagonalSubgroup_parabolic_iff hk).mp hp
  rw [← he] at hs
  have hh := (diagonalSubgroup_relativeCR_iff hk).mp hc w hw ((stable_weights w).mp hs)
  have hn := ((le_dynamicLevi_iff _).mp hh).2
  rw [neg_cocharOfWeights] at hn
  obtain ⟨W, hw', hcompl⟩ := (opposite_weights w).1 U (by rw [he]; exact rfl)
  exact ⟨W, ⟨_, ⟨_, (diagonalSubgroup_parabolic_iff hk).mpr
    ⟨-w, (allowedWeights K).neg_mem hw, rfl⟩, rfl⟩, hw'⟩,
    ((stable_weights _).mpr hn).subfamily (Set.singleton_subset_iff.mpr hw'), hcompl⟩

/-- A binary cut, with the two levels possibly shifted and rescaled. -/
lemma steps_binary {w v : Fin d → ℤ} {m a b : ℤ} (hab : a < b)
    (hv : ∀ i, v i = if w i < m then a else b)
    (hb : levelGE k w m ≠ ⊥) (ht : levelGE k w m ≠ ⊤) :
    steps (dynamicParabolic k _ (cocharOfWeights k v)) = {levelGE k w m} := by
  have he (r : ℤ) (ha : a < r) (hr : r ≤ b) : levelGE k v r = levelGE k w m := by
    ext x
    rw [mem_levelGE, mem_levelGE]
    have hi (i) : v i < r ↔ w i < m := by rw [hv]; split <;> omega
    simp only [hi]
  ext W
  rw [steps_weights, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hn, hn', r, rfl⟩
    rcases le_or_gt r a with hl|hl
    · exact (hn' (top_unique (fun _ _ i hi => by
        have := hv i
        split at this <;> omega))).elim
    rcases le_or_gt r b with hr|hr
    · exact he r hl hr
    · exact (hn (le_bot_iff.mp (fun x hx => show x = 0 from
        (funext fun i => mem_levelGE.mp hx i (by rw [hv]; split <;> omega))))).elim
  · rintro rfl
    exact ⟨hb, ht, b, (he b hab le_rfl).symm⟩

lemma cut_weight (hk : K ≤ diagonalTorus k d) (hc : TwoWeightTest K) : SingleSteps K := by
  intro U hu
  obtain ⟨hb, ht, w, hw, m, rfl⟩ := (diagonal_appears hk).mp hu
  obtain ⟨a, b, ha, hv⟩ := ((twoWeightTest_iff_coarsenings hk).mp hc).cut hw (m - 1)
  refine ⟨_, (diagonalSubgroup_parabolic_iff hk).mpr ⟨_, hv, rfl⟩,
    steps_binary (a := b) (b := a + b) (by omega) ?_ hb ht⟩
  intro i
  by_cases hi : w i < m
  · simp [hi, show w i ≤ m - 1 by omega]
  · simp [hi, show ¬ w i ≤ m - 1 by omega]

end AlgebraicGeometry.GroupScheme.«GL»
