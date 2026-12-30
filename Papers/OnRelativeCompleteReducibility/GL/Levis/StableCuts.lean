import AlgGroups.LinearAlgebra.Flags.PrescribedComplements
import Papers.OnRelativeCompleteReducibility.GL.Flags.Opposition

/-! # Invariant complements and complete reducibility in GL over any field -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

lemma stable_one_iff : Stable H {U} ↔ ∀ g ∈ H, move g U = U := by
  rw [stable_iff]
  constructor
  · exact fun h g hg => h hg _ rfl
  · rintro h g hg _ rfl
    exact h g hg

lemma Stable.inf_step (h : Stable H {U}) (h' : Stable H {W}) : Stable H {U ⊓ W} := by
  apply stable_one_iff.mpr
  intro g hg
  rw [(move g).map_inf,stable_one_iff.mp h g hg,stable_one_iff.mp h' g hg]

lemma Stable.sup_step (h : Stable H {U}) (h' : Stable H {W}) : Stable H {U ⊔ W} := by
  apply stable_one_iff.mpr
  intro g hg
  rw [(move g).map_sup,stable_one_iff.mp h g hg,stable_one_iff.mp h' g hg]

lemma stable_of_step (h : U ∈ steps H) : Stable H {U} := by
  rintro _ rfl
  exact h.2.2

lemma compl_step (hu : U ∈ steps H) (hw : Stable H {W}) (hc : IsCompl U W) :
    W ∈ steps H := by
  refine ⟨?_,?_,hw W rfl⟩
  · intro h
    exact hu.2.1 (by simpa only [h,sup_bot_eq] using hc.sup_eq_top)
  · intro h
    exact hu.1 (by simpa only [h,inf_top_eq] using hc.inf_eq_bot)

/-- Realise prescribed invariant complements on a subflag. The prescribed
choices must reverse inclusions, the remaining steps only need to split. -/
theorem stable_opposite_extending (hf : IsStepFlag F) (hs : F ⊆ steps H)
    (h : ∀ U ∈ F, ∃ W ∈ steps H, IsCompl U W)
    (hd : D ⊆ F) {g : Submodule k (n → k) → Submodule k (n → k)}
    (hg : AntitoneOn g D) (he : ∀ U ∈ D, Stable H {g U} ∧ IsCompl U (g U)) :
    ∃ E, IsStepFlag E ∧ Opposite F E ∧ E ⊆ steps H ∧ g '' D ⊆ E := by
  obtain ⟨f,hf',hc,heq⟩ := (Submodule.chain_finite hf.1).antitone_complements_extending hf.1
    (p := fun W => Stable H {W}) (fun h g => h.inf_step g) (fun h g => h.sup_step g)
    (fun U hu => ⟨stable_of_step (hs hu),by
      obtain ⟨W,hw,hc⟩ := h U hu
      exact ⟨W,stable_of_step hw,hc⟩⟩) hd hg he
  have hd' : f '' F ⊆ steps H := by
    rintro _ ⟨U,hu,rfl⟩
    exact compl_step (hs hu) (hc _ hu).1 (hc _ hu).2
  refine ⟨f '' F,⟨?_,fun _ hw => ⟨(hd' hw).1,(hd' hw).2.1⟩⟩,⟨?_,?_⟩,hd',?_⟩
  · rintro _ ⟨U,hu,rfl⟩ _ ⟨W,hw,rfl⟩ _
    exact (hf.1.total hw hu).imp (fun h => hf' h) (fun h => hf' h)
  · intro U hu
    exact ⟨_,Set.mem_image_of_mem f hu,(hc _ hu).2⟩
  · rintro _ ⟨U,hu,rfl⟩
    exact ⟨_,hu,(hc _ hu).2.symm⟩
  · rintro _ ⟨U,hu,rfl⟩
    exact ⟨U,hd hu,heq hu⟩

/-- Separate invariant splittings already provide a whole invariant
opposite flag, with no restrictions on the subgroup or the field. -/
theorem stable_opposite_of_splittings (hf : IsStepFlag F) (hs : F ⊆ steps H)
    (h : ∀ U ∈ F, ∃ W ∈ steps H, IsCompl U W) :
    ∃ D, IsStepFlag D ∧ Opposite F D ∧ D ⊆ steps H := by
  obtain ⟨D,hd,ho,hs,-⟩ := stable_opposite_extending hf hs h (Set.empty_subset F)
    (g := id) (by simp [AntitoneOn]) (by simp)
  exact ⟨D,hd,ho,hs⟩

theorem stable_opposite_through (hf : IsStepFlag F) (hs : F ⊆ steps H)
    (h : ∀ U ∈ F, ∃ W ∈ steps H, IsCompl U W)
    (hu : U ∈ F) (hw : Stable H {W}) (hc : IsCompl U W) :
    ∃ E, IsStepFlag E ∧ Opposite F E ∧ E ⊆ steps H ∧ W ∈ E := by
  obtain ⟨E,he,ho,hs,hW⟩ := stable_opposite_extending hf hs h (Set.singleton_subset_iff.mpr hu)
    (g := fun _ => W) (fun _ _ _ _ _ => le_rfl) (by rintro _ rfl; exact ⟨hw,hc⟩)
  exact ⟨E,he,ho,hs,hW ⟨U,rfl,rfl⟩⟩

theorem le_levi_iff_splittings (hp : IsRParabolic k _ P) (hle : H ≤ P) :
    (∃ L, IsRLeviOf k _ L P ∧ H ≤ L) ↔
      ∀ U ∈ steps P, ∃ W ∈ steps H, IsCompl U W := by
  constructor
  · rintro ⟨L,hl,hL⟩ _ hu
    exact complement_of_le_levi hl hL hu
  · intro h
    obtain ⟨D,hd,ho,hs⟩ := stable_opposite_of_splittings (isStepFlag_steps hp) (steps_anti hle) h
    obtain ⟨Q,hq,rfl⟩ := isStepFlag_iff.mp hd
    exact ⟨_,((opposite_iff_commonLevi hp hq).mp ho).1,le_inf hle ((steps_subset_iff hq).mp hs)⟩

/-- The natural module criterion for GL, including finite ground fields.
All subgroups here are subgroups of rational points. -/
theorem gcr_iff_splittings : IsGCompletelyReducible k _ H ↔
    ∀ U ∈ steps H, ∃ W ∈ steps H, IsCompl U W := by
  constructor
  · intro h U hu
    have hf : IsStepFlag ({U} : Set (Submodule k (n → k))) :=
      ⟨by simp,by simpa only [Set.forall_mem_singleton] using And.intro hu.1 hu.2.1⟩
    obtain ⟨c,he⟩ := hf.realize
    have hp : IsRParabolic k (GLHopf k n) (dynamicParabolic k _ c) := ⟨c,rfl⟩
    have hle := (steps_subset_iff hp).mp (he.le.trans (Set.singleton_subset_iff.mpr hu))
    exact (le_levi_iff_splittings hp hle).mp (h _ hle) U (by rw [he]; exact rfl)
  · intro h c hle
    exact (le_levi_iff_splittings ⟨c,rfl⟩ hle).mpr fun U hu => h U (steps_anti hle hu)

end AlgebraicGeometry.GroupScheme.«GL»
