import Papers.OnRelativeCompleteReducibility.GL.Flags.Adapted

/-! # Complementary cuts of two flags -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
variable {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

/-- Every step in either flag has a complement in the other. -/
def Opposite (F D : Set (Submodule k (n → k))) : Prop :=
  (∀ U ∈ F, ∃ W ∈ D, IsCompl U W) ∧ (∀ W ∈ D, ∃ U ∈ F, IsCompl W U)

omit [Fintype n] [DecidableEq n] in
lemma Opposite.symm (h : Opposite F D) : Opposite D F := ⟨h.2, h.1⟩

lemma opposite_conj (g : Pt k n) :
    Opposite (steps (P.map (MulAut.conj g).toMonoidHom))
      (steps (Q.map (MulAut.conj g).toMonoidHom)) ↔ Opposite (steps P) (steps Q) := by
  have dir (R S : Subgroup (Pt k n)) :
      (∀ U ∈ steps (R.map (MulAut.conj g).toMonoidHom),
        ∃ W ∈ steps (S.map (MulAut.conj g).toMonoidHom), IsCompl U W) ↔
      ∀ U ∈ steps R, ∃ W ∈ steps S, IsCompl U W := by
    constructor
    · intro h U hu
      obtain ⟨W, hw, hc⟩ := h _ ((move_mem_steps g).mpr hu)
      obtain ⟨V, rfl⟩ := (move g).surjective W
      exact ⟨V, (move_mem_steps g).mp hw, (move g).isCompl_iff.mpr hc⟩
    · intro h U hu
      obtain ⟨V, rfl⟩ := (move g).surjective U
      obtain ⟨W, hw, hc⟩ := h V ((move_mem_steps g).mp hu)
      exact ⟨_, (move_mem_steps g).mpr hw, (move g).isCompl_iff.mp hc⟩
  exact and_congr (dir P Q) (dir Q P)

omit [Fintype n] [DecidableEq n] in
lemma level_compl (w : n → ℤ) (m : ℤ) :
    IsCompl (levelGE k w m) (levelGE k (-w) (1 - m)) := by
  rw [isCompl_iff, Submodule.disjoint_def, codisjoint_iff, eq_top_iff]
  constructor
  · intro v hv hv'
    ext i
    by_cases hi : w i < m
    · exact mem_levelGE.mp hv i hi
    · exact mem_levelGE.mp hv' i (by simp only [Pi.neg_apply]; omega)
  · intro v _
    let x : n → k := fun i => if w i < m then 0 else v i
    refine Submodule.mem_sup.mpr ⟨x, ?_, v - x, ?_, add_sub_cancel _ _⟩
    · exact mem_levelGE.mpr fun i hi => ite_eq_left hi
    · apply mem_levelGE.mpr
      intro i hi
      simp only [Pi.neg_apply] at hi
      simp [x, show ¬w i < m by omega]

lemma level_compl_unique (w v : n → ℤ) (m l : ℤ)
    (h : IsCompl (levelGE k w m) (levelGE k v l)) :
    levelGE k v l = levelGE k (-w) (1 - m) := by
  apply le_antisymm
  · rw [level_le_iff]
    intro i hi
    apply (single_mem_level_iff _ _ _).mpr
    simp only [Pi.neg_apply]
    by_contra! hlt
    have hz := Submodule.disjoint_def.mp h.disjoint _
      ((single_mem_level_iff w m i).mpr (by omega)) ((single_mem_level_iff v l i).mpr hi)
    simpa using congrFun hz i
  · rw [level_le_iff]
    intro i hi
    apply (single_mem_level_iff _ _ _).mpr
    simp only [Pi.neg_apply] at hi
    by_contra! hlt
    obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp
      (h.sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : k))))
    have hz := congrFun he i
    simp [mem_levelGE.mp hx i (by omega), mem_levelGE.mp hy i hlt] at hz

lemma opposite_weights (w : n → ℤ) :
    Opposite (steps (dynamicParabolic k _ (cocharOfWeights k w)))
      (steps (dynamicParabolic k _ (cocharOfWeights k (-w)))) := by
  have dir (v : n → ℤ) : ∀ U ∈ steps (dynamicParabolic k _ (cocharOfWeights k v)),
      ∃ W ∈ steps (dynamicParabolic k _ (cocharOfWeights k (-v))), IsCompl U W := by
    intro U hu
    obtain ⟨hb, ht, m, rfl⟩ := (steps_weights _).mp hu
    have hc := level_compl (k := k) v m
    refine ⟨_, (steps_weights _).mpr ⟨?_, ?_, 1 - m, rfl⟩, hc⟩
    · intro he
      exact ht (by simpa only [he, sup_bot_eq] using hc.sup_eq_top)
    · intro he
      exact hb (by simpa only [he, inf_top_eq] using hc.inf_eq_bot)
  exact ⟨dir w, by simpa only [neg_neg] using dir (-w)⟩

lemma opposite_weights_iff (w v : n → ℤ) :
    Opposite (steps (dynamicParabolic k _ (cocharOfWeights k w)))
      (steps (dynamicParabolic k _ (cocharOfWeights k v))) ↔
    dynamicParabolic k _ (cocharOfWeights k v) =
      dynamicParabolic k _ (cocharOfWeights k (-w)) := by
  refine ⟨fun h => ?_, fun he => he.symm ▸ opposite_weights w⟩
  have unique (a b : n → ℤ)
      (ha : Opposite (steps (dynamicParabolic k _ (cocharOfWeights k w)))
        (steps (dynamicParabolic k _ (cocharOfWeights k a))))
      (hb : Opposite (steps (dynamicParabolic k _ (cocharOfWeights k w)))
        (steps (dynamicParabolic k _ (cocharOfWeights k b)))) :
      steps (dynamicParabolic k _ (cocharOfWeights k a)) ⊆
        steps (dynamicParabolic k _ (cocharOfWeights k b)) := by
    intro U hu
    obtain ⟨W, hw, hc⟩ := ha.2 U hu
    obtain ⟨V, hv, hc'⟩ := hb.1 W hw
    obtain ⟨-, -, l, rfl⟩ := (steps_weights _).mp hu
    obtain ⟨-, -, m, rfl⟩ := (steps_weights _).mp hw
    obtain ⟨-, -, r, rfl⟩ := (steps_weights _).mp hv
    rw [level_compl_unique w a m l hc.symm, ← level_compl_unique w b m r hc']
    exact hv
  have he := Set.Subset.antisymm (unique v (-w) h (opposite_weights w))
    (unique (-w) v (opposite_weights w) h)
  exact (flagStab_steps_weights v).symm.trans ((congrArg flagStab he).trans
    (flagStab_steps_weights _))

end AlgebraicGeometry.GroupScheme.«GL»
