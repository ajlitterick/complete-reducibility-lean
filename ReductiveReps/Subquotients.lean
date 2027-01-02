/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import ReductiveReps.Intervals
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Subrepresentations and subquotients of monoid representations

For invariant subspaces `X ≤ Y`, `subquotRep X Y` is the action on the
quotient. This module also provides modularity of the lattice of
subrepresentations and both chain conditions in finite dimension.
-/

open LatticeIntervals

namespace AlgebraicGeometry.GroupScheme

section Lattice

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V] {ρ : Representation k G V}

instance : IsModularLattice (Subrepresentation ρ) := ⟨fun {X} Y {Z} h => by
  have h1 : X.toSubmodule ≤ Z.toSubmodule := h
  have h2 := IsModularLattice.sup_inf_le_assoc_of_le Y.toSubmodule h1
  exact h2⟩

theorem finrank_strictMono [FiniteDimensional k V] : StrictMono fun X : Subrepresentation ρ => Module.finrank k X.toSubmodule := fun X Y h =>
  Submodule.finrank_lt_finrank_of_lt (show X.toSubmodule < Y.toSubmodule from
    lt_of_le_of_ne h.le fun h0 => h.ne (Subrepresentation.toSubmodule_injective h0))

instance [FiniteDimensional k V] : WellFoundedLT (Subrepresentation ρ) := finrank_strictMono.wellFoundedLT

instance [FiniteDimensional k V] : WellFoundedGT (Subrepresentation ρ) :=
  StrictMono.wellFoundedGT (β := Submodule k V) (f := fun X => X.toSubmodule) fun _ _ h =>
    lt_of_le_of_ne h.le fun h0 => h.ne (Subrepresentation.toSubmodule_injective h0)

theorem finrank_sup_add_finrank_inf [FiniteDimensional k V] (X Y : Subrepresentation ρ) :
    Module.finrank k (X ⊔ Y).toSubmodule + Module.finrank k (X ⊓ Y).toSubmodule = Module.finrank k X.toSubmodule + Module.finrank k Y.toSubmodule :=
  Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- The module `Y / X`. -/
abbrev Subquot (X Y : Subrepresentation ρ) : Type _ := Y.toSubmodule ⧸ X.toSubmodule.comap Y.toSubmodule.subtype

/-- The action on `Y / X`. -/
abbrev subquotRep (X Y : Subrepresentation ρ) : Representation k G (Subquot X Y) :=
  (ρ.subrepresentation Y.toSubmodule fun g _ hw => Y.apply_mem_toSubmodule g hw).quotient (X.toSubmodule.comap Y.toSubmodule.subtype)
    fun g _ hw => X.apply_mem_toSubmodule g hw

theorem finrank_subquot [FiniteDimensional k V] {X Y : Subrepresentation ρ} (h : X ≤ Y) :
    Module.finrank k (Subquot X Y) + Module.finrank k X.toSubmodule = Module.finrank k Y.toSubmodule := by
  rw [← Submodule.finrank_quotient_add_finrank (X.toSubmodule.comap Y.toSubmodule.subtype), (Submodule.comapSubtypeEquivOfLe h).finrank_eq]

/-- The submodule of `V` which corresponds to a submodule of `Y / X`. -/
def pullSub (X Y : Subrepresentation ρ) (N : Submodule k (Subquot X Y)) (hN : ∀ g, ∀ w ∈ N, subquotRep X Y g w ∈ N) : Subrepresentation ρ :=
  ⟨(N.comap (Submodule.mkQ _)).map Y.toSubmodule.subtype, by
    rintro g _ ⟨v, hv, rfl⟩
    exact ⟨⟨ρ g v, Y.apply_mem_toSubmodule g v.2⟩, hN g _ hv, rfl⟩⟩

/-- The submodule of `Y / X` which corresponds to a submodule of `V`. -/
def pushSub (X Y N : Subrepresentation ρ) : Submodule k (Subquot X Y) := (N.toSubmodule.comap Y.toSubmodule.subtype).map (Submodule.mkQ _)

theorem pushSub_stable (X Y N : Subrepresentation ρ) (g : G) (w : Subquot X Y) (hw : w ∈ pushSub X Y N) : subquotRep X Y g w ∈ pushSub X Y N := by
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨⟨ρ g v, Y.apply_mem_toSubmodule g v.2⟩, N.apply_mem_toSubmodule g hv, rfl⟩

theorem pullSub_pushSub {X Y N : Subrepresentation ρ} (h1 : X ≤ N) (h2 : N ≤ Y) : pullSub X Y (pushSub X Y N) (pushSub_stable X Y N) = N := by
  refine le_antisymm ?_ fun v hv => ⟨⟨v, h2 hv⟩, ⟨⟨v, h2 hv⟩, hv, rfl⟩, rfl⟩
  rintro _ ⟨v, ⟨w, hw, hvw⟩, rfl⟩
  have h3 : w - v ∈ X.toSubmodule.comap Y.toSubmodule.subtype := (Submodule.Quotient.eq _).1 hvw
  have h4 : (v : V) = w - (w - v : Y.toSubmodule) := by simp
  change (v : V) ∈ N.toSubmodule
  rw [h4]
  exact Submodule.sub_mem _ hw (h1 h3)

theorem mem_pullSub {X Y : Subrepresentation ρ} {N : Submodule k (Subquot X Y)} {hN} {v : V} :
    v ∈ pullSub X Y N hN ↔ ∃ h : v ∈ Y.toSubmodule, Submodule.Quotient.mk ⟨v, h⟩ ∈ N :=
  ⟨fun ⟨w, hw, h⟩ => by subst h; exact ⟨w.2, hw⟩, fun ⟨h, h'⟩ => ⟨⟨v, h⟩, h', rfl⟩⟩

theorem le_pullSub {X Y : Subrepresentation ρ} (h : X ≤ Y) (N : Submodule k (Subquot X Y)) (hN) : X ≤ pullSub X Y N hN := fun v hv =>
  mem_pullSub.2 ⟨h hv, by
    have : (Submodule.Quotient.mk ⟨v, h hv⟩ : Subquot X Y) = 0 := (Submodule.Quotient.mk_eq_zero _).2 hv
    rw [this]; exact N.zero_mem⟩

theorem pullSub_le {X Y : Subrepresentation ρ} (N : Submodule k (Subquot X Y)) (hN) : pullSub X Y N hN ≤ Y := fun _ hv => (mem_pullSub.1 hv).1

theorem mk_subquot_eq_zero {X Y : Subrepresentation ρ} {v : Y.toSubmodule} : (Submodule.Quotient.mk v : Subquot X Y) = 0 ↔ (v : V) ∈ X.toSubmodule :=
  Submodule.Quotient.mk_eq_zero _

theorem pullSub_bot {X Y : Subrepresentation ρ} (h : X ≤ Y) (hN) : pullSub X Y ⊥ hN = X :=
  le_antisymm (fun v hv => by
    obtain ⟨h1, h2⟩ := mem_pullSub.1 hv
    exact mk_subquot_eq_zero.1 ((Submodule.mem_bot k).1 h2)) (le_pullSub h _ _)

theorem pullSub_top {X Y : Subrepresentation ρ} (hN) : pullSub X Y ⊤ hN = Y :=
  le_antisymm (pullSub_le _ _) fun _ hv => mem_pullSub.2 ⟨hv, trivial⟩

theorem pullSub_injective {X Y : Subrepresentation ρ} {N N' : Submodule k (Subquot X Y)} {hN hN'} (h : pullSub X Y N hN = pullSub X Y N' hN') : N = N' := by
  ext v
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  have h1 : (v : V) ∈ pullSub X Y N hN ↔ (v : V) ∈ pullSub X Y N' hN' := by rw [h]
  rw [mem_pullSub, mem_pullSub] at h1
  exact ⟨fun h2 => (h1.1 ⟨v.2, h2⟩).2, fun h2 => (h1.2 ⟨v.2, h2⟩).2⟩

/-- A complement in `Y / X` gives a complement in the interval `[X, Y]`. -/
theorem exists_compl_of_isCompl {X Y N : Subrepresentation ρ} (h1 : X ≤ N) (h2 : N ≤ Y) {N' : Submodule k (Subquot X Y)}
    (hN' : ∀ g, ∀ w ∈ N', subquotRep X Y g w ∈ N') (h : IsCompl (pushSub X Y N) N') : ∃ N' : Subrepresentation ρ, N ⊓ N' = X ∧ N ⊔ N' = Y := by
  refine ⟨pullSub X Y N' hN', le_antisymm (fun v hv => ?_) (le_inf h1 (le_pullSub (h1.trans h2) _ _)), le_antisymm (sup_le h2 (pullSub_le _ _)) fun v hv => ?_⟩
  · obtain ⟨h3, h4⟩ := mem_pullSub.1 (show v ∈ pullSub X Y N' hN' from hv.2)
    have h5 : (Submodule.Quotient.mk ⟨v, h3⟩ : Subquot X Y) ∈ pushSub X Y N ⊓ N' := ⟨⟨⟨v, h3⟩, hv.1, rfl⟩, h4⟩
    rw [h.inf_eq_bot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero] at h5
    exact h5
  · have h5 : (Submodule.Quotient.mk ⟨v, hv⟩ : Subquot X Y) ∈ pushSub X Y N ⊔ N' := by rw [h.sup_eq_top]; trivial
    obtain ⟨_, ⟨a, ha, rfl⟩, b, hb, hab⟩ := Submodule.mem_sup.1 h5
    have h6 : (v : V) = a + (v - a) := by abel
    change v ∈ N.toSubmodule ⊔ (pullSub X Y N' hN').toSubmodule
    rw [h6]
    refine Submodule.add_mem_sup ha (mem_pullSub.2 ⟨Y.toSubmodule.sub_mem hv a.2, ?_⟩)
    have h7 : (Submodule.Quotient.mk ⟨v - a, Y.toSubmodule.sub_mem hv a.2⟩ : Subquot X Y) = b := by
      have h8 : (Submodule.Quotient.mk ⟨v - a, Y.toSubmodule.sub_mem hv a.2⟩ : Subquot X Y) = Submodule.Quotient.mk ⟨v, hv⟩ - Submodule.mkQ _ a := rfl
      rw [h8, ← hab]; abel
    rwa [h7]

/-- If `Y / X` is semisimple then the interval `[X, Y]` is complemented. -/
theorem compl_of_isSemisimple {X Y : Subrepresentation ρ} (h : (subquotRep X Y).IsSemisimpleRepresentation) : Compl X Y := fun N h1 h2 => by
  obtain ⟨T, hT⟩ := h.exists_isCompl (⟨pushSub X Y N, fun g w hw => pushSub_stable X Y N g w hw⟩ : Subrepresentation (subquotRep X Y))
  exact exists_compl_of_isCompl h1 h2 (N' := T.toSubmodule) (fun g w hw => T.apply_mem_toSubmodule g hw)
    ⟨disjoint_iff.2 (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot), codisjoint_iff.2 (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)⟩

theorem isSemisimple_of_compl (h : Compl (⊥ : Subrepresentation ρ) ⊤) : ρ.IsSemisimpleRepresentation :=
  ⟨fun N => by
    obtain ⟨N', h1, h2⟩ := h N bot_le le_top
    exact ⟨N', IsCompl.of_eq h1 h2⟩⟩

theorem simple_subquot {X Y : Subrepresentation ρ} (h : X ⋖ Y) (N : Submodule k (Subquot X Y)) (hN : ∀ g, ∀ w ∈ N, subquotRep X Y g w ∈ N) :
    N = ⊥ ∨ N = ⊤ := by
  rcases h.eq_or_eq (le_pullSub h.le N hN) (pullSub_le N hN) with h1 | h1
  · exact .inl (pullSub_injective (hN' := fun g w hw => by rw [Submodule.mem_bot] at hw ⊢; rw [hw, map_zero]) (h1.trans (pullSub_bot h.le _).symm))
  · exact .inr (pullSub_injective (hN' := fun _ _ _ => trivial) (h1.trans (pullSub_top _).symm))

end Lattice

end AlgebraicGeometry.GroupScheme
