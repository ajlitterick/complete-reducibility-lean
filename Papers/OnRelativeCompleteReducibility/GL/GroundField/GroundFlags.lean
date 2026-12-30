import Papers.OnRelativeCompleteReducibility.GL.GroundField.ScalarFlags
import Papers.OnRelativeCompleteReducibility.GL.Flags.Complements

/-! # Flag stabilisers, base extension and arbitrary ground fields -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics Submodule

variable {F : Type u} (k : Type u) [Field F] [Field k] [Algebra F k]
  {n : Type} [Fintype n] [DecidableEq n]

section Ground

variable {P Q : Subgroup (Pt F n)} {D : Set (Submodule F (n → F))}

-- The ground-field results now live in GLFlags and GLAdapted.
alias diagonalize_field := diagonalize
alias flagStab_steps_field := flagStab_steps
alias steps_flag_field := isStepFlag_steps
alias IsStepFlag.stabilizer_field := IsStepFlag.stabilizer

noncomputable def fieldFlagOrderIso (F : Type u) [Field F] (n : Type) [Fintype n] [DecidableEq n] :
    {D : Set (Submodule F (n → F)) // IsStepFlag D} ≃o
      OrderDual {P : Subgroup (Pt F n) // IsRParabolic F _ P} := by
  refine ⟨⟨fun D => OrderDual.toDual ⟨flagStab D.val, D.property.stabilizer_field.1⟩,
    fun P => ⟨steps (OrderDual.ofDual P).val, steps_flag_field (OrderDual.ofDual P).property⟩,
    fun D => Subtype.ext D.property.stabilizer_field.2,
    fun P => congrArg OrderDual.toDual (Subtype.ext (flagStab_steps_field
      (OrderDual.ofDual P).property))⟩,?_⟩
  intro E D
  change flagStab D.val ≤ flagStab E.val ↔ E.val ⊆ D.val
  refine ⟨fun h => ?_,flagStab_anti⟩
  simpa only [E.property.stabilizer_field.2,D.property.stabilizer_field.2] using steps_anti h

end Ground

variable {D E : Set (Submodule F (n → F))}

omit [DecidableEq n] in
lemma extendSpace_flag_iff : IsStepFlag (extendSpace k '' D) ↔ IsStepFlag D := by
  constructor
  · intro h
    refine ⟨fun U hu W hw _ => ?_, fun U hu => ?_⟩
    · exact (h.1.total (Set.mem_image_of_mem _ hu) (Set.mem_image_of_mem _ hw)).imp
        (extendSpace_le_iff k).mp (extendSpace_le_iff k).mp
    · obtain ⟨hb,ht⟩ := h.2 _ (Set.mem_image_of_mem _ hu)
      exact ⟨fun he => hb (by rw [he,extendSpace_bot]),fun he => ht (by rw [he,extendSpace_top])⟩
  · intro h
    refine ⟨?_,?_⟩
    · rintro _ ⟨U,hu,rfl⟩ _ ⟨W,hw,rfl⟩ _
      exact (h.1.total hu hw).imp (extendSpace_mono k) (extendSpace_mono k)
    · rintro _ ⟨U,hu,rfl⟩
      obtain ⟨hb,ht⟩ := h.2 U hu
      exact ⟨fun h => hb (extendSpace_injective k (h.trans (extendSpace_bot k).symm)),
        fun h => ht (extendSpace_injective k (h.trans (extendSpace_top k).symm))⟩

omit [DecidableEq n] in
lemma extendSpace_opposite_iff :
    Opposite (extendSpace k '' D) (extendSpace k '' E) ↔ Opposite D E := by
  have dir (A B : Set (Submodule F (n → F))) :
      (∀ U ∈ extendSpace k '' A, ∃ W ∈ extendSpace k '' B, IsCompl U W) ↔
        ∀ U ∈ A, ∃ W ∈ B, IsCompl U W := by
    constructor
    · intro h U hu
      obtain ⟨_,⟨W,hw,rfl⟩,hc⟩ := h _ (Set.mem_image_of_mem _ hu)
      exact ⟨W,hw,(isCompl_extendSpace k).mp hc⟩
    · rintro h _ ⟨U,hu,rfl⟩
      obtain ⟨W,hw,hc⟩ := h U hu
      exact ⟨_,Set.mem_image_of_mem _ hw,(isCompl_extendSpace k).mpr hc⟩
  exact and_congr (dir D E) (dir E D)

theorem stable_extendPoint_iff (H : Subgroup (Pt F n)) :
    Stable (H.map (extendPoint (F := F) (n := n) k)) (extendSpace k '' D) ↔ Stable H D := by
  rw [stable_iff,stable_iff,Subgroup.map_le_iff_le_comap]
  constructor
  · intro h g hg W hw
    exact extendSpace_injective k ((move_extendPoint k g W).symm.trans
      (h hg _ (Set.mem_image_of_mem _ hw)))
  · rintro h g hg _ ⟨W,hw,rfl⟩
    rw [move_extendPoint,h hg W hw]

end AlgebraicGeometry.GroupScheme.«GL»
