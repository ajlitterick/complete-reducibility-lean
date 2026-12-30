import Papers.OnRelativeCompleteReducibility.GL.Levis.BlockOrbit

/-! # Exact invariant-subspace test for the full block subgroup -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {d : ℕ}
  {I : Type*} [DecidableEq I] {D : I → Submodule k (Fin d → k)}
  {U W : Submodule k (Fin d → k)} {i : I}

variable (h : IsInternal D)
include h

/-- Over an arbitrary field a summand with trivial automorphism
group is exceptional. Any mixture of such summands is fixed pointwise. -/
theorem stable_full_blocks_iff :
    Stable (flagStab (Set.range D)) {U} ↔
      ∀ i, D i ≤ U ∨ U ≤ others D i ∨ Subsingleton (D i ≃ₗ[k] D i) := by
  constructor
  · intro hs i
    by_cases hi : D i ≤ U
    · exact .inl hi
    by_cases hu : U ≤ others D i
    · exact .inr (.inl hu)
    exact .inr (.inr (stable_block_or_trivial h hs hu hi))
  · intro ht L hL g hg v hv
    change L = U at hL
    subst L
    obtain ⟨s,hs⟩ := active_blocks h
    let p := fun i => (D i).projection (others D i) (compl_others h i) v
    have he : ∑ i ∈ s, p i = v := sum_blockProjections h s hs v
    have hd (i : I) : act g (p i) - p i ∈ U := by
      have hp : p i ∈ D i := projection_apply_mem _ _
      rcases ht i with hi|hi|hi
      · exact U.sub_mem (hi ((stable_iff.mpr le_rfl) _ (Set.mem_range_self i) g hg _ hp)) (hi hp)
      · have hz : p i = 0 := projection_apply_of_mem_right _ (hi hv)
        rw [hz,map_zero,sub_zero]
        exact U.zero_mem
      · have hfix : act g (p i) = p i := by
          change act (⟨g,hg⟩ : flagStab (Set.range D)).val (⟨p i,hp⟩ : D i).val = _
          rw [← blockRestriction_apply, hi.elim (blockRestriction D ⟨g,hg⟩ i) 1]
          rfl
        rw [hfix,sub_self]
        exact U.zero_mem
    have hh := U.sum_mem (t := s) (fun i _ => hd i)
    rw [Finset.sum_sub_distrib, ← map_sum, he] at hh
    simpa only [sub_add_cancel] using U.add_mem hh hv

omit h in
lemma dim_le_one_of_trivial_aut {M : Type*} [AddCommGroup M] [Module k M]
    (ht : Subsingleton (M ≃ₗ[k] M)) : Module.finrank k M ≤ 1 := by
  rcases subsingleton_or_nontrivial M with h | h
  · rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le _
  obtain ⟨x,hx⟩ := exists_ne (0 : M)
  have he : span k {x} = ⊤ := by
    apply top_unique
    intro y _
    by_cases hy : y = 0
    · rw [hy]
      exact zero_mem _
    obtain ⟨f,hf⟩ := LinearEquiv.exists_apply_eq_of_ne_zero k hx hy
    rw [ht.elim f 1] at hf
    rw [← hf]
    exact mem_span_singleton_self x
  have hd := finrank_span_singleton (K := k) hx
  rw [he,finrank_top] at hd
  exact hd.le

/-- In particular, if each block has dimension at least r ≥ 2,
the same is true of each nonzero invariant subspace. -/
theorem stable_dim_lower_bound {r : ℕ} (hr : 2 ≤ r) (hd : ∀ i, r ≤ Module.finrank k (D i))
    (hs : Stable (flagStab (Set.range D)) {U}) (hu : U ≠ ⊥) : r ≤ Module.finrank k U := by
  obtain ⟨v,hv,hn⟩ := exists_mem_ne_zero_of_ne_bot hu
  by_contra! he
  obtain ⟨s,hss⟩ := active_blocks h
  apply hn
  rw [← sum_blockProjections h s hss v]
  apply Finset.sum_eq_zero
  intro i _
  rcases (stable_full_blocks_iff h).mp hs i with hi|hi|hi
  · exact (he.not_ge ((hd i).trans (Submodule.finrank_mono hi))).elim
  · exact projection_apply_of_mem_right _ (hi hv)
  · have hh := dim_le_one_of_trivial_aut hi
    have := hd i
    omega

end AlgebraicGeometry.GroupScheme.«GL»
