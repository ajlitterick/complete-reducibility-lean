import Papers.OnRelativeCompleteReducibility.Classical.PairedScale

/-! # Orthogonality of weight cuts for isometric cocharacters -/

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

def PreservesForm (J : ClassicalForm k (Fin d → k))
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) : Prop :=
  ∀ t, J.Isometry (act (atUnit c t))

namespace PreservesForm
variable (h : PreservesForm J c) {u w : Fin d → k}
include h

omit [IsAlgClosed k] in
lemma neg : PreservesForm J c.neg := by
  intro t
  rw [atUnit_neg, map_inv]
  change J.Isometry (act (atUnit c t)).symm
  constructor
  · intro x y
    simpa only [LinearEquiv.apply_symm_apply] using ((h t).1
      ((act (atUnit c t)).symm x) ((act (atUnit c t)).symm y)).symm
  · intro x
    simpa only [LinearEquiv.apply_symm_apply] using ((h t).2 ((act (atUnit c t)).symm x)).symm

omit [IsAlgClosed k] in
lemma orthogonal_power [Infinite k] (hm : m + l ≠ 0)
    (hu : PowerVector (atUnit c) m u) (hw : PowerVector (atUnit c) l w) : J.B u w = 0 := by
  obtain ⟨t, ht⟩ := exists_moved_scalar (k := k) hm
  have he := (h t).1 u w
  rw [hu t, hw t, map_smul J.B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← zpow_add₀ t.ne_zero] at he
  exact Classical.byContradiction fun hn => ht (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

omit [IsAlgClosed k] in
lemma singular_power [Infinite k] (hm : m ≠ 0)
    (hu : PowerVector (atUnit c) m u) : J.Q u = 0 := by
  obtain ⟨t, ht⟩ := exists_moved_scalar (k := k) (show m + m ≠ 0 by omega)
  have he := (h t).2 u
  rw [hu t, QuadraticMap.map_smul, smul_eq_mul, ← zpow_add₀ t.ne_zero] at he
  exact Classical.byContradiction fun hn => ht (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

omit [IsAlgClosed k] in
lemma orthogonal [Infinite k] (hm : 0 < m + l) :
    weightTail (atUnit c) l ≤ J.B.orthogonal (weightTail (atUnit c) m) := by
  apply span_le.mpr
  rintro w ⟨j, hj, hw⟩ u hu
  apply J.refl _ _
  suffices weightTail (atUnit c) m ≤ LinearMap.ker (J.B w) from this hu
  apply span_le.mpr
  rintro v ⟨i, hi, hv⟩
  exact h.orthogonal_power (by omega) hw hv

omit [IsAlgClosed k] in
lemma null [Infinite k] (hm : 0 < m) : J.Null (weightTail (atUnit c) m) := by
  have ho := h.orthogonal (show 0 < m + m by omega)
  refine ⟨ho, ?_⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, hp⟩ := hw
    exact h.singular_power (by omega) hp
  | zero => simp
  | add a b ha hb h1 h2 => rw [ClassicalForm.add_of_orthogonal (ho hb a ha), h1, h2, add_zero]
  | smul a v _ ih => rw [QuadraticMap.map_smul, ih, smul_zero]

/-- This direction of double orthogonality requires no hypothesis on the
dimension of the radical. The positive weight spaces are totally null. -/
theorem annihilator (hm : 0 < m) :
    J.B.orthogonal (weightTail (atUnit c) m) = weightTail (atUnit c) (1-m) := by
  have ho := h.orthogonal (show 0 < m + (1-m) by omega)
  apply le_antisymm _ ho
  intro v hv
  have hc := weightTail_compl c (1-m)
  rw [show 1 - (1 - m) = m by omega] at hc
  obtain ⟨x, hx, y, hy, rfl⟩ := split_vector hc v
  have hh : y ∈ J.B.orthogonal (weightTail (atUnit c) m) := by
    simpa only [add_sub_cancel_left] using (J.B.orthogonal _).sub_mem hv (ho hx)
  have hy' := h.neg.orthogonal (show 0 < (1-m) + m by omega) hy
  have he : y = 0 := by
    apply J.regular _ ((h.neg.null hm).2 y hy)
    intro z
    obtain ⟨a, ha, b, hb, rfl⟩ := split_vector (weightTail_compl c m) z
    rw [map_add, J.refl _ _ (hh a ha), J.refl _ _ (hy' b hb), zero_add]
  rwa [he, add_zero]

/-- Every proper nonzero step belongs to its entire two-step subflag. -/
theorem pair_at (hw : W ∈ steps (dynamicParabolic k _ c)) :
    ∃ U, J.Null U ∧ U ≠ ⊥ ∧ W ∈ ({U, J.B.orthogonal U} : Set _) ∧
      ({U, J.B.orthogonal U} : Set _) ⊆ steps (dynamicParabolic k _ c) := by
  obtain ⟨hb, ht, i, rfl⟩ := steps_weightTail.mp hw
  have aux (m : ℤ) (hm : 0 < m) (hn : weightTail (atUnit c) m ≠ ⊥) :
      ({weightTail (atUnit c) m, J.B.orthogonal (weightTail (atUnit c) m)} : Set _) ⊆
        steps (dynamicParabolic k _ c) := by
    have hu := h.null hm
    have hx := hu.orthogonal_ne_top hn
    rintro X (rfl|he)
    · exact steps_weightTail.mpr ⟨hn, fun he => hx (top_unique (he.ge.trans hu.1)), m, rfl⟩
    · change X = J.B.orthogonal (weightTail (atUnit c) m) at he
      subst X
      exact steps_weightTail.mpr ⟨fun he => hn (bot_unique (hu.1.trans he.le)), hx, _, h.annihilator hm⟩
  rcases lt_or_ge 0 i with hi|hi
  · exact ⟨_, h.null hi, hb, Set.mem_insert _ _, aux i hi hb⟩
  · have hm : 0 < 1-i := by omega
    have he := h.annihilator hm
    rw [show 1 - (1-i) = i by omega] at he
    have hn : weightTail (atUnit c) (1-i) ≠ ⊥ := fun ha =>
      ht (by rw [← he, ha, LinearMap.BilinForm.orthogonal_bot])
    exact ⟨_, h.null hm, hn, .inr he.symm, aux _ hm hn⟩

end PreservesForm

end AlgebraicGeometry.GroupScheme.«GL»
