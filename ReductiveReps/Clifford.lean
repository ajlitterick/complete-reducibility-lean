/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.Group
import Mathlib.Order.Atoms.Finite

/-!
# Clifford's theorem

The restriction of a finite-dimensional semisimple representation of a group `G` to a normal subgroup `N` is
semisimple (`Representation.IsSemisimpleRepresentation.restrict_normal`).

An element `g ∈ G` permutes the `N`-invariant subspaces, and this is an automorphism of the lattice. So the sum of
the simple `N`-submodules is `G`-invariant. A `G`-invariant complement to it contains no simple `N`-submodule, so it
is zero.
-/

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)
  (N : Subgroup G)

/-- The restriction of a representation to a subgroup. -/
abbrev restrict : Representation k N V := ρ.comp N.subtype

variable {N}

/-- An element of `G` maps `N`-invariant subspaces to `N`-invariant subspaces, for `N` normal in `G`. -/
def translate [hN : N.Normal] (g : G) (W : Subrepresentation (ρ.restrict N)) :
    Subrepresentation (ρ.restrict N) where
  toSubmodule := W.toSubmodule.map (ρ g)
  apply_mem_toSubmodule := by
    rintro n _ ⟨w, hw, rfl⟩
    refine ⟨ρ (g⁻¹ * n * g) w, W.apply_mem_toSubmodule ⟨g⁻¹ * n * g, ?_⟩ hw, ?_⟩
    · simpa using hN.conj_mem n n.2 g⁻¹
    · change ρ g (ρ (g⁻¹ * n * g) w) = ρ n (ρ g w)
      simp only [← mul_apply_eq_comp, ← map_mul]
      congr 2
      group

lemma translate_mul [N.Normal] (g h : G) (W : Subrepresentation (ρ.restrict N)) :
    ρ.translate (g * h) W = ρ.translate g (ρ.translate h W) := by
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule.map (ρ (g * h)) = (W.toSubmodule.map (ρ h)).map (ρ g)
  rw [← Submodule.map_comp, map_mul]
  rfl

lemma translate_one [N.Normal] (W : Subrepresentation (ρ.restrict N)) : ρ.translate 1 W = W := by
  apply Subrepresentation.toSubmodule_injective
  change W.toSubmodule.map (ρ 1) = _
  rw [map_one]
  exact Submodule.map_id _

/-- `translate` as an automorphism of the lattice of `N`-invariant subspaces. -/
def translateIso [N.Normal] (g : G) :
    Subrepresentation (ρ.restrict N) ≃o Subrepresentation (ρ.restrict N) where
  toFun := ρ.translate g
  invFun := ρ.translate g⁻¹
  left_inv W := by rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv W := by rw [← translate_mul, mul_inv_cancel, translate_one]
  map_rel_iff' := by
    have mono : ∀ (g : G) {W W' : Subrepresentation (ρ.restrict N)}, W ≤ W' →
        ρ.translate g W ≤ ρ.translate g W' := by
      rintro g W W' h _ ⟨w, hw, rfl⟩
      exact ⟨w, h hw, rfl⟩
    intro W W'
    refine ⟨fun h => ?_, mono g⟩
    have := mono g⁻¹ h
    rwa [Equiv.coe_fn_mk, ← translate_mul, ← translate_mul, inv_mul_cancel, translate_one, translate_one] at this

variable {ρ}

/-- **Clifford's theorem**: a finite-dimensional semisimple representation of `G` is semisimple for every normal
subgroup of `G`. -/
theorem IsSemisimpleRepresentation.restrict_normal [FiniteDimensional k V]
    (h : ρ.IsSemisimpleRepresentation) (N : Subgroup G) [N.Normal] :
    (ρ.restrict N).IsSemisimpleRepresentation := by
  let L := Submodule (MonoidAlgebra k N) (ρ.restrict N).asModule
  let e : Subrepresentation (ρ.restrict N) ≃o L := Subrepresentation.subrepresentationSubmoduleOrderIso
  have hart : IsArtinian (MonoidAlgebra k N) (ρ.restrict N).asModule := by
    have : FiniteDimensional k (ρ.restrict N).asModule := inferInstanceAs (FiniteDimensional k V)
    exact isArtinian_of_tower k inferInstance
  let S : L := sSup {a | IsAtom a}
  -- `S` is fixed by the action of `G` on the lattice
  have hS : ∀ g : G, ρ.translate g (e.symm S) = e.symm S := by
    intro g
    let ψ : L ≃o L := (e.symm.trans (ρ.translateIso g)).trans e
    have hψ : ψ S = S := by
      change ψ (sSup {a | IsAtom a}) = sSup {a | IsAtom a}
      rw [ψ.map_sSup_eq_sSup_symm_preimage]
      congr 1
      ext a
      exact ψ.symm.isAtom_iff a
    exact e.injective (by rw [e.apply_symm_apply]; exact hψ)
  -- so it is `G`-invariant and has a `G`-invariant complement
  obtain ⟨F, hF⟩ := h.exists_isCompl (⟨(e.symm S).toSubmodule, fun g v hv => by
    have : ρ g v ∈ (ρ.translate g (e.symm S)).toSubmodule := ⟨v, hv, rfl⟩
    rwa [hS g] at this⟩ : Subrepresentation ρ)
  let F' : Subrepresentation (ρ.restrict N) := ⟨F.toSubmodule, fun n _ hv => F.apply_mem_toSubmodule n hv⟩
  have hinf : (e.symm S).toSubmodule ⊓ F.toSubmodule = ⊥ := by
    exact congrArg Subrepresentation.toSubmodule hF.inf_eq_bot
  have hsup : (e.symm S).toSubmodule ⊔ F.toSubmodule = ⊤ := by
    exact congrArg Subrepresentation.toSubmodule hF.sup_eq_top
  have hF'0 : e F' = ⊥ := by
    by_contra hne
    obtain ⟨a, ha, hle⟩ := (IsAtomic.eq_bot_or_exists_atom_le (e F')).resolve_left hne
    have h1 : e.symm a ≤ e.symm S := e.symm.monotone (le_sSup ha)
    have h2 : e.symm a ≤ F' := by simpa using e.symm.monotone hle
    refine ha.1 (e.symm.injective ?_)
    rw [map_bot]
    apply Subrepresentation.toSubmodule_injective
    refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
    exact (Submodule.eq_bot_iff _).1 hinf v ⟨h1 hv, h2 hv⟩
  have hStop : S = ⊤ := by
    have : F' = ⊥ := e.injective (by rw [hF'0, map_bot])
    have hF0 : F.toSubmodule = ⊥ := congrArg Subrepresentation.toSubmodule this
    rw [hF0, sup_bot_eq] at hsup
    apply e.symm.injective
    rw [map_top]
    exact Subrepresentation.toSubmodule_injective hsup
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, isSemisimpleModule_iff]
  exact complementedLattice_of_sSup_atoms_eq_top hStop

end Representation
