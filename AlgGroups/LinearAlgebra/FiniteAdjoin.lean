import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fintype.EquivFin

/-! # Efficient finite generating subfamilies in associative algebras -/

namespace Algebra

theorem finrank_lt_of_subalgebra_lt {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] {S T : Subalgebra k A} (h : S < T) :
    Module.finrank k S < Module.finrank k T := by
  rw [← S.finrank_toSubmodule, ← T.finrank_toSubmodule]
  exact Submodule.finrank_lt_finrank_of_lt (Subalgebra.toSubmodule.strictMono h)

theorem finrank_subalgebra_le {k A : Type*} [Field k] [Ring A] [Algebra k A]
    [FiniteDimensional k A] (S : Subalgebra k A) :
    Module.finrank k S ≤ Module.finrank k A :=
  S.finrank_toSubmodule.ge.trans S.toSubmodule.finrank_le

/-- In a finite-dimensional associative algebra, extract distinct
indices generating the same unital subalgebra. The identity is free,
so the generated algebra's dimension minus one suffices. -/
theorem exists_subfamily_adjoin_eq (k : Type*) [Field k] {A I : Type*} [Ring A]
    [Algebra k A] [FiniteDimensional k A] (f : I → A) :
    ∃ (m : ℕ) (t : Fin m → I), Function.Injective t ∧
      m ≤ Module.finrank k (adjoin k (Set.range f)) - 1 ∧
      adjoin k (Set.range (f ∘ t)) = adjoin k (Set.range f) := by
  classical
  let B (s : Finset I) := adjoin k (f '' (s : Set I))
  let r (s : Finset I) := Module.finrank k (B s)
  let D : Set (Finset I) := {s | s.card + r ∅ ≤ r s}
  have h0 : ∅ ∈ D := by simp [D]
  have hfin : (r '' D).Finite := by
    apply (Set.finite_Iic (Module.finrank k A)).subset
    rintro _ ⟨s, -, rfl⟩
    exact finrank_subalgebra_le (B s)
  obtain ⟨_, ⟨s, hs, rfl⟩, hmax⟩ := Set.exists_max_image (r '' D) (fun n => n) hfin
    ⟨_, Set.mem_image_of_mem _ h0⟩
  have he : B s = adjoin k (Set.range f) := by
    refine le_antisymm (adjoin_mono (Set.image_subset_range f _)) (adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    by_contra hn
    have hlt : B s < B (insert i s) := by
      refine lt_of_le_not_ge (adjoin_mono (Set.image_mono ?_)) (fun h => hn (h ?_))
      · exact Finset.coe_subset.mpr (Finset.subset_insert i s)
      · exact subset_adjoin ⟨i, Finset.mem_insert_self _ _, rfl⟩
    have hr : r s < r (insert i s) :=
      finrank_lt_of_subalgebra_lt hlt
    have hi : insert i s ∈ D := by
      change s.card + r ∅ ≤ r s at hs
      change (insert i s).card + r ∅ ≤ r (insert i s)
      have := Finset.card_insert_le i s
      omega
    exact hr.not_ge (hmax _ (Set.mem_image_of_mem r hi))
  let t : Fin s.card → I := fun i => (s.equivFin.symm i).val
  have ht : Set.range t = (s : Set I) := by
    ext i
    exact ⟨fun ⟨j, hj⟩ => hj ▸ (s.equivFin.symm j).property,
      fun hi => ⟨s.equivFin ⟨i, hi⟩, by simp [t]⟩⟩
  refine ⟨s.card, t, Subtype.val_injective.comp s.equivFin.symm.injective, ?_, ?_⟩
  · rw [← he]
    change s.card + r ∅ ≤ r s at hs
    change s.card ≤ r s - 1
    rcases subsingleton_or_nontrivial A with h | h
    · have hz : r s = 0 := Module.finrank_zero_of_subsingleton
      omega
    · have hz : 0 < r ∅ := Module.finrank_pos
      omega
  · rw [Set.range_comp, ht]
    exact he

end Algebra
