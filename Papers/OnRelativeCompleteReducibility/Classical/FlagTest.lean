import Papers.OnRelativeCompleteReducibility.Classical.Flags

/-! # The two annihilator conditions of Corollary 1.7 -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {c a : Cocharacter k (Spec[k] (GLHopf k (Fin d)))}
  {ρ σ : kˣ → Pt k (Fin d)} {x y : Pt k (Fin d)} {Z : Submodule k (Fin d → k)}

variable {J : ClassicalForm k (Fin d → k)} {m l : ℤ}
open Submodule

def NullTest (J : ClassicalForm k (Fin d → k)) (H : Subgroup (Pt k (Fin d))) : Prop :=
  ∀ U, J.Null U → Stable H {U, J.B.orthogonal U} →
    ∃ W, J.Null W ∧ Stable H {W, J.B.orthogonal W} ∧
      IsCompl W (J.B.orthogonal U) ∧ IsCompl U (J.B.orthogonal W)

omit [IsAlgClosed k] in
/-- The first direct sum forces the second. Nullity of W is unnecessary
for this implication. -/
lemma complement_swap (hu : J.Null U) (hc : IsCompl W (J.B.orthogonal U)) :
    IsCompl U (J.B.orthogonal W) := by
  apply ClassicalForm.compl_of_disjoint _ hc.disjoint
  apply Submodule.disjoint_def.mpr
  intro u hv hh
  apply J.regular _ (hu.2 _ hv)
  intro v
  obtain ⟨w, hw, z, hz, rfl⟩ := split_vector hc v
  rw [map_add, J.refl _ _ (hh w hw), hz u hv, zero_add]

omit [IsAlgClosed k] in
lemma nullTest_iff_one_sum :
    NullTest J H ↔ ∀ U, J.Null U → Stable H {U, J.B.orthogonal U} →
      ∃ W, J.Null W ∧ Stable H {W, J.B.orthogonal W} ∧ IsCompl W (J.B.orthogonal U) := by
  constructor
  · intro ht U hu hh
    obtain ⟨W, hw, hp, hc, -⟩ := ht U hu hh
    exact ⟨W, hw, hp, hc⟩
  · intro ht U hu hh
    obtain ⟨W, hw, hp, hc⟩ := ht U hu hh
    exact ⟨W, hw, hp, hc, complement_swap hu hc⟩

/-- Corollary 1.7 in terms of the properties of the cocharacter family.
No assumption on H, even containment in a similitude group, is used. -/
theorem ClassicalActions.relativeCR_iff (h : ClassicalActions J K) :
    IsRelativelyGCompletelyReducible k _ K H ↔ NullTest J H := by
  rw [relativeCR_iff_minimal_flags_torus]
  constructor
  · intro hr U hs hh
    by_cases hu : U = ⊥
    · subst U
      exact ⟨⊥, hs, hh, by simp [isCompl_iff], by simp [isCompl_iff]⟩
    obtain ⟨F, hf, hp, ho, -⟩ := hr _ (h.minimal_iff.mpr ⟨U, hs, hu, rfl⟩) hh
    obtain ⟨W, hw, -, rfl⟩ := h.minimal_iff.mp hf
    obtain ⟨h1, h2⟩ := (paired_opposite_iff hs.1 hw.1).mp ho
    exact ⟨W, hw, hp, h2, h1⟩
  · intro ht F hf hh
    obtain ⟨U, hs, hu, rfl⟩ := h.minimal_iff.mp hf
    obtain ⟨W, hw, hp, h1, h2⟩ := ht U hs hh
    have hn : W ≠ ⊥ := fun he => hs.orthogonal_ne_top hu
      (by simpa only [he, bot_sup_eq] using h1.sup_eq_top)
    exact ⟨_, h.minimal_iff.mpr ⟨W, hw, hn, rfl⟩, hp,
      (paired_opposite_iff hs.1 hw.1).mpr ⟨h2,h1⟩,
      (h.partner ⟨hs, hw, h2, h1⟩ hu).containsMaxTorusOf⟩

end AlgebraicGeometry.GroupScheme.«GL»
