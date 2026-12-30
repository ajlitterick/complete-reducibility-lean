import Papers.OnRelativeCompleteReducibility.GL.Levis.StableCuts

/-! # Uniqueness of an invariant opposite is a separate condition at each cut -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

omit [Fintype n] [DecidableEq n] in
lemma IsStepFlag.complement_unique (hd : IsStepFlag D) {V : Submodule k (n → k)}
    (hw : W ∈ D) (hv : V ∈ D) (hc : IsCompl U W) (hc' : IsCompl U V) : W = V := by
  rcases hd.1.total hw hv with h|h
  · exact (le_iff_eq_of_codisjoint_of_disjoint hc.symm.codisjoint hc'.disjoint).mp h
  · exact ((le_iff_eq_of_codisjoint_of_disjoint hc'.symm.codisjoint hc.disjoint).mp h).symm

theorem unique_opposite_iff_unique_cuts (hf : IsStepFlag F) (hs : F ⊆ steps H) :
    (∃! D, IsStepFlag D ∧ Opposite F D ∧ D ⊆ steps H) ↔
      ∀ U ∈ F, ∃! W, Stable H {W} ∧ IsCompl U W := by
  constructor
  · rintro ⟨D,⟨hd,ho,hD⟩,uniq⟩ U hu
    obtain ⟨W,hw,hc⟩ := ho.1 _ hu
    refine ⟨W,⟨stable_of_step (hD hw),hc⟩,?_⟩
    rintro V ⟨hv,hc'⟩
    have split (X) (hx : X ∈ F) : ∃ Y ∈ steps H, IsCompl X Y := by
      obtain ⟨Y,hy,hc⟩ := ho.1 _ hx
      exact ⟨Y,hD hy,hc⟩
    obtain ⟨E,he,he',hs,hV⟩ := stable_opposite_through hf hs split hu hv hc'
    exact hd.complement_unique (uniq E ⟨he,he',hs⟩ ▸ hV) hw hc' hc
  · intro h
    have split (U) (hu : U ∈ F) : ∃ W ∈ steps H, IsCompl U W := by
      obtain ⟨W,hw,hc⟩ := (h _ hu).exists
      exact ⟨W,compl_step (hs hu) hw hc,hc⟩
    obtain ⟨D,hd,ho,hD⟩ := stable_opposite_of_splittings hf hs split
    have le {A B : Set (Submodule k (n → k))} (ha : Opposite F A) (hb : Opposite F B)
        (hA : A ⊆ steps H) (hB : B ⊆ steps H) : A ⊆ B := by
      intro V hv
      obtain ⟨U,hu,hv'⟩ := ha.2 _ hv
      obtain ⟨W,hw,hw'⟩ := hb.1 _ hu
      have he : V = W :=
        (h _ hu).unique ⟨stable_of_step (hA hv),hv'.symm⟩ ⟨stable_of_step (hB hw),hw'⟩
      rwa [he]
    refine ⟨D,⟨hd,ho,hD⟩,?_⟩
    rintro E ⟨-,he,hE⟩
    exact Set.Subset.antisymm (le he ho hE hD) (le ho he hD hE)

end AlgebraicGeometry.GroupScheme.«GL»
