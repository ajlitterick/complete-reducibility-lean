import Papers.OnRelativeCompleteReducibility.GL.Flags.Adapted
import Papers.OnRelativeCompleteReducibility.Parabolics.MinimalParabolic

/-! # Order duality for allowed flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

def Allowed (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (F : Set (Submodule k (Fin d → k))) : Prop :=
  ∃ P, IsRelativeRParabolic k _ K P ∧ steps P = F

def MinimalFlag (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (F : Set (Submodule k (Fin d → k))) : Prop :=
  Minimal (fun D => Allowed K D ∧ D.Nonempty) F

def MaximalStable (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d))))
    (H : Subgroup (Pt k (Fin d))) (F : Set (Submodule k (Fin d → k))) : Prop :=
  Maximal (fun D => Allowed K D ∧ Stable H D) F

lemma Allowed.flag (h : Allowed K F) : IsStepFlag F := by
  obtain ⟨P, hp, rfl⟩ := h
  exact isStepFlag_steps hp.isRParabolic

lemma Allowed.stab (h : Allowed K F) : IsRelativeRParabolic k _ K (flagStab F) := by
  obtain ⟨P, hp, rfl⟩ := h
  rwa [flagStab_steps hp.isRParabolic]

lemma allowed_iff : Allowed K F ↔ IsStepFlag F ∧ IsRelativeRParabolic k _ K (flagStab F) :=
  ⟨fun h => ⟨h.flag, h.stab⟩, fun h => ⟨_, h.2, h.1.stabilizer.2⟩⟩

lemma allowed_top : Allowed (ClosedSubgroupScheme.top (Spec[k] (GLHopf k (Fin d)))) F ↔ IsStepFlag F := by
  rw [allowed_iff, isRelativeRParabolic_top_iff]
  exact ⟨And.left, fun h => ⟨h, h.stabilizer.1⟩⟩

noncomputable def flagOrderIso (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))) :
    {F // Allowed K F} ≃o OrderDual {P // IsRelativeRParabolic k _ K P} where
  toFun F := OrderDual.toDual ⟨flagStab F.val, F.property.stab⟩
  invFun P := ⟨steps (OrderDual.ofDual P).val, _, (OrderDual.ofDual P).property, rfl⟩
  left_inv F := Subtype.ext F.property.flag.stabilizer.2
  right_inv P := congrArg OrderDual.toDual (Subtype.ext
    (flagStab_steps (OrderDual.ofDual P).property.isRParabolic))
  map_rel_iff' := by
    intro F D
    change flagStab D.val ≤ flagStab F.val ↔ F.val ⊆ D.val
    rw [← steps_subset_iff F.property.stab.isRParabolic,
      F.property.flag.stabilizer.2, D.property.flag.stabilizer.2]

lemma flagStab_empty : flagStab (∅ : Set (Submodule k (Fin d → k))) = ⊤ :=
  top_unique fun _ _ _ hw => hw.elim

lemma steps_top : steps (⊤ : Subgroup (Pt k (Fin d))) = ∅ := by
  have h : IsStepFlag (∅ : Set (Submodule k (Fin d → k))) := ⟨by simp, by simp⟩
  simpa only [flagStab_empty] using h.stabilizer.2

lemma steps_nonempty (hp : IsRParabolic k _ P) : (steps P).Nonempty ↔ P ≠ ⊤ := by
  rw [← Set.ne_empty_iff_nonempty, ← steps_top, ne_eq, ne_eq,
    steps_eq_iff hp (isRelativeRParabolic_top_iff.mp top_isRelativeRParabolic)]

lemma minimalFlag_steps (hp : IsRelativeRParabolic k _ K P) :
    MinimalFlag K (steps P) ↔ IsMaximalRelativeRParabolic k _ K P := by
  constructor
  · intro h
    refine ⟨⟨hp, (steps_nonempty hp.isRParabolic).mp h.1.2⟩, ?_⟩
    rintro Q ⟨hq, hn⟩ hle
    exact (steps_subset_iff hp.isRParabolic).mp (h.2 (y := steps Q)
      ⟨⟨_, hq, rfl⟩, (steps_nonempty hq.isRParabolic).mpr hn⟩ (steps_anti hle))
  · intro h
    refine ⟨⟨⟨_, hp, rfl⟩, (steps_nonempty hp.isRParabolic).mpr h.ne_top⟩, ?_⟩
    rintro D ⟨⟨Q, hq, rfl⟩, hn⟩ hs
    exact steps_anti (h.2 ⟨hq, (steps_nonempty hq.isRParabolic).mp hn⟩
      ((steps_subset_iff hq.isRParabolic).mp hs))

lemma maximalStable_steps (hp : IsRelativeRParabolic k _ K P) :
    MaximalStable K H (steps P) ↔ IsMinimalRelativeOvergroup k _ K H P := by
  constructor
  · intro h
    refine ⟨⟨hp, (stable_steps_iff hp.isRParabolic).mp h.1.2⟩, ?_⟩
    rintro Q ⟨hq, hh⟩ hle
    exact (steps_subset_iff hq.isRParabolic).mp (h.2 (y := steps Q)
      ⟨⟨_, hq, rfl⟩, (stable_steps_iff hq.isRParabolic).mpr hh⟩ (steps_anti hle))
  · intro h
    refine ⟨⟨⟨_, hp, rfl⟩, (stable_steps_iff hp.isRParabolic).mpr h.1.2⟩, ?_⟩
    rintro D ⟨⟨Q, hq, rfl⟩, hs⟩ hle
    exact steps_anti (h.2 ⟨hq, (stable_steps_iff hq.isRParabolic).mp hs⟩
      ((steps_subset_iff hp.isRParabolic).mp hle))

lemma minimalFlag_iff :
    MinimalFlag K F ↔ ∃ P, IsMaximalRelativeRParabolic k _ K P ∧ steps P = F := by
  constructor
  · intro h
    obtain ⟨P, hp, rfl⟩ := h.1.1
    exact ⟨_, (minimalFlag_steps hp).mp h, rfl⟩
  · rintro ⟨P, hp, rfl⟩
    exact (minimalFlag_steps hp.isRelativeRParabolic).mpr hp

lemma maximalStable_iff :
    MaximalStable K H F ↔ ∃ P, IsMinimalRelativeOvergroup k _ K H P ∧ steps P = F := by
  constructor
  · intro h
    obtain ⟨P, hp, rfl⟩ := h.1.1
    exact ⟨_, (maximalStable_steps hp).mp h, rfl⟩
  · rintro ⟨P, hp, rfl⟩
    exact (maximalStable_steps hp.1.1).mpr hp

end AlgebraicGeometry.GroupScheme.«GL»
