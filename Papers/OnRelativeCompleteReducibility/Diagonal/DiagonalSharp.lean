import Papers.OnRelativeCompleteReducibility.Diagonal.DiagonalFlags

/-! # Which diagonal subgroups admit the uniform complement criterion? -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

lemma level_proper {w : Fin d → ℤ} {i j : Fin d} {m : ℤ}
    (hi : w i < m) (hj : m ≤ w j) : levelGE k w m ≠ ⊥ ∧ levelGE k w m ≠ ⊤ := by
  constructor
  · intro he
    have hm := (single_mem_level_iff (k := k) w m j).mpr hj
    rw [he] at hm
    exact one_ne_zero (α := k) (by simpa using congrFun (show (Pi.single j (1 : k) : Fin d → k) = 0 from hm) j)
  · intro he
    exact hi.not_ge ((single_mem_level_iff (k := k) w m i).mp (by rw [he]; exact Submodule.mem_top))

/-- Take the stabiliser of any one nontrivial cut of w. The uniform
implication forces it to lie in a proper allowed parabolic. -/
lemma exists_cut_overgroup (hk : K ≤ diagonalTorus k d)
    (h : ∀ H, IsRelativelyGCompletelyReducible k _ K H → ComplementTest K H)
    {w : Fin d → ℤ} (hw : w ∈ allowedWeights K) {m : ℤ} {i j : Fin d}
    (hi : w i < m) (hj : m ≤ w j) :
    ∃ v ∈ allowedWeights K, v i < v j ∧
      ∀ a, v a = if w a < m then v i else v j := by
  let z (a) : ℤ := if w a < m then 0 else 1
  let P := dynamicParabolic k _ (cocharOfWeights k z)
  obtain ⟨hb, ht⟩ := level_proper (k := k) hi hj
  have he : steps P = {levelGE k w m} := steps_binary (a := 0) (b := 1)
    (by decide) (fun _ => rfl) hb ht
  have hf : ¬ IsRelativelyGIrreducible k _ K P := by
    intro hir
    have hu : Appears K (levelGE k w m) := (diagonal_appears hk).mpr ⟨hb, ht, w, hw, m, rfl⟩
    have hs : Stable P {levelGE k w m} := by rw [← he]; exact stable_iff.mpr (le_flagStab_steps _)
    obtain ⟨W, hw', hsw, hc⟩ := h P hir.isRelativelyGCompletelyReducible _ hu hs
    obtain ⟨hwb, hwt, -⟩ := (diagonal_appears hk).mp hw'
    have hm : W ∈ steps P := ⟨hwb, hwt, hsw W rfl⟩
    rw [he, Set.mem_singleton_iff] at hm
    exact hb (by simpa only [hm, inf_idem] using hc.inf_eq_bot)
  unfold IsRelativelyGIrreducible at hf
  push Not at hf
  obtain ⟨c, hp, hn⟩ := hf
  obtain ⟨v, hv, heq⟩ := diagonalSubgroup_weights hk c
  rw [heq] at hp hn
  have hle := (parabolic_le_iff_weights z v).mp hp
  have ha (a) : v a = if w a < m then v i else v j := by
    split
    · next hlt => exact le_antisymm (hle _ _ (by simp [z, hlt, hi])) (hle _ _ (by simp [z, hlt, hi]))
    · next hge =>
      exact le_antisymm (hle a j (by simp [z, hge, hj.not_gt]))
        (hle j a (by simp [z, hge, hj.not_gt]))
  refine ⟨v, hv, lt_of_not_ge fun hji => ?_, ha⟩
  have hij := hle i j (by simp [z, hi, hj.not_gt])
  apply hn
  exact (parabolic_eq_top_iff_weights _).mpr fun a b => by
    rw [ha a, ha b]
    split_ifs <;> omega

theorem diagonal_uniform_iff_twoWeight (hk : K ≤ diagonalTorus k d) :
    (∀ H, IsRelativelyGCompletelyReducible k _ K H → ComplementTest K H) ↔ TwoWeightTest K := by
  refine ⟨?_, fun ht H => ((cut_weight hk ht).diagonal_iff hk).mp⟩
  intro h
  apply (twoWeightTest_iff_coarsenings hk).mpr
  rintro w hw ⟨i, j, hij⟩
  obtain ⟨v, hv, hvij, he⟩ := exists_cut_overgroup hk h hw hij (le_refl (w j))
  refine ⟨v, hv, ⟨i, j, hvij, fun a => ?_⟩, weightOrder_le_iff.mpr ?_⟩
  · rw [he a]
    split <;> simp
  · intro a b hab
    rw [he a, he b]
    split_ifs <;> omega

theorem diagonal_singleSteps_iff (hk : K ≤ diagonalTorus k d) :
    SingleSteps K ↔ TwoWeightTest K :=
  ⟨fun hs => (diagonal_uniform_iff_twoWeight hk).mp fun _ => (hs.diagonal_iff hk).mp, cut_weight hk⟩

/-- The rational span condition on the lattice decides the full
subspace criterion uniformly, including over finite fields. -/
theorem diagonal_complement_iff_lattice (hk : K ≤ diagonalTorus k d) :
    (∀ H, IsRelativelyGCompletelyReducible k _ K H ↔ ComplementTest K H) ↔
      ∀ z : Fin d → ℤ, (∀ i j, (∀ v ∈ allowedWeights K, v i = v j) → z i = z j) →
        z ∈ weightsModScalars (allowedWeights K) := by
  rw [← twoWeightTest_iff hk, ← diagonal_uniform_iff_twoWeight hk]
  exact ⟨fun h H => (h H).mp, fun h H => ⟨h H, fun hc => hc.diagonal hk⟩⟩

end AlgebraicGeometry.GroupScheme.«GL»
