import Papers.OnRelativeCompleteReducibility.GL.Flags.Adapted

/-! # Flags from direct sum decompositions and simultaneous eigenspaces -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
variable {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

variable {S : Subgroup (Pt k n)} {E : ℤ → Submodule k (n → k)}

/-- The joint eigenspace for a specified eigenvalue function. On a
nonzero space the group law forces the function to be multiplicative. -/
def jointSpace (S : Subgroup (Pt k n)) (χ : S → k) : Submodule k (n → k) where
  carrier := {v | ∀ s : S, act s.val v = χ s • v}
  zero_mem' := fun s => by simp
  add_mem' := fun {x y} hx hy s => by rw [map_add, hx s, hy s, smul_add]
  smul_mem' := fun a v hv s => by rw [map_smul, hv s, smul_comm]

def eigenBlocks (S : Subgroup (Pt k n)) : Set (Submodule k (n → k)) :=
  {W | W ≠ ⊥ ∧ ∃ χ, W = jointSpace S χ}

lemma stable_eigenBlocks (h : H ≤ Subgroup.centralizer (S : Set _)) :
    Stable H (eigenBlocks S) := by
  rintro _ ⟨-, χ, rfl⟩ x hx v hv s
  change act s.val (act x v) = χ s • act x v
  rw [← mul_apply_eq_comp, ← map_mul, Subgroup.mem_centralizer_iff.mp (h hx) _ s.property,
    map_mul, mul_apply_eq_comp, show act s.val v = χ s • v from hv s, map_smul]

noncomputable def tailSpace (E : ℤ → Submodule k (n → k)) (m : ℤ) :=
  ⨆ j, ⨆ (_ : m ≤ j), E j

/-- Integer labels order the summands. Zero terms allow gaps. -/
def GivesFlag (B F : Set (Submodule k (n → k))) : Prop :=
  ∃ E : ℤ → Submodule k (n → k), DirectSum.IsInternal E ∧
    (∀ W, W ∈ B ↔ W ≠ ⊥ ∧ ∃ j, W = E j) ∧
    ∀ W, W ∈ F ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = tailSpace E m

omit [Fintype n] [DecidableEq n] in
lemma tailSpace_anti (E : ℤ → Submodule k (n → k)) : Antitone (tailSpace E) := by
  intro i j h
  exact iSup_le fun l => iSup_le fun hl => le_iSup_of_le l
    (le_iSup_of_le (h.trans hl) le_rfl)

omit [Fintype n] [DecidableEq n] in
lemma GivesFlag.flag (h : GivesFlag D F) : IsStepFlag F := by
  obtain ⟨E, -, -, hf⟩ := h
  refine ⟨?_, fun W hw => ⟨((hf W).mp hw).1, ((hf W).mp hw).2.1⟩⟩
  intro U hu W hw _
  obtain ⟨-, -, m, rfl⟩ := (hf _).mp hu
  obtain ⟨-, -, l, rfl⟩ := (hf _).mp hw
  exact (le_total l m).imp (fun h => tailSpace_anti E h) (fun h => tailSpace_anti E h)

lemma GivesFlag.stable (h : GivesFlag D F) (hs : Stable H D) : Stable H F := by
  obtain ⟨E, -, hd, hf⟩ := h
  intro W hw x hx
  obtain ⟨-, -, m, rfl⟩ := (hf W).mp hw
  suffices tailSpace E m ≤ (tailSpace E m).comap (act x).toLinearMap from fun _ hv => this hv
  refine iSup_le fun i => iSup_le fun hi => ?_
  by_cases hb : E i = ⊥
  · rw [hb]
    exact bot_le
  intro v hv
  exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (hs _ ((hd _).mpr ⟨hb, i, rfl⟩) x hx v hv))

omit [Fintype n] [DecidableEq n] in
lemma levelEq_independent (w : n → ℤ) : iSupIndep (levelEq k w) := by
  intro m
  apply Submodule.disjoint_def.mpr
  intro x hx hy
  ext i
  by_cases hi : w i = m
  · let Z := LinearMap.ker (LinearMap.proj i : (n → k) →ₗ[k] k)
    have hz : (⨆ j, ⨆ (_ : j ≠ m), levelEq k w j) ≤ Z := by
      refine iSup_le fun j => iSup_le fun hj v hv => ?_
      exact mem_levelEq.mp hv i (hi ▸ hj.symm)
    exact hz hy
  · exact mem_levelEq.mp hx i hi

lemma tailSpace_levelEq (w : n → ℤ) (m : ℤ) :
    tailSpace (levelEq k w) m = levelGE k w m := by
  apply le_antisymm
  · refine iSup_le fun j => iSup_le fun hj x hx i hi => ?_
    exact mem_levelEq.mp hx i (by omega)
  · rw [level_le_iff]
    intro i hi
    refine Submodule.mem_iSup_of_mem (w i) (Submodule.mem_iSup_of_mem hi ?_)
    exact mem_levelEq.mpr fun j hj => Pi.single_eq_of_ne (ne_of_apply_ne w hj) _

lemma levelEq_internal (w : n → ℤ) : DirectSum.IsInternal (levelEq k w) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  obtain ⟨m, hm⟩ := (Set.finite_range w).bddBelow
  refine ⟨levelEq_independent w, top_unique ?_⟩
  have ht : ⊤ ≤ levelGE k w m := fun _ _ i hi =>
    (hi.not_ge (hm (Set.mem_range_self i))).elim
  rw [← tailSpace_levelEq] at ht
  exact ht.trans (iSup_le fun j => iSup_le fun _ => le_iSup _ j)

omit [Fintype n] [DecidableEq n] in
lemma internal_map (e : Submodule k (n → k) ≃o Submodule k (n → k))
    (h : DirectSum.IsInternal E) : DirectSum.IsInternal (fun i => e (E i)) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨fun i => ?_, by rw [← e.map_iSup, h.2, e.map_top]⟩
  rw [disjoint_iff]
  have hd := congrArg e (disjoint_iff.mp (h.1 i))
  simpa only [e.map_inf, e.map_iSup, e.map_bot] using hd

end AlgebraicGeometry.GroupScheme.«GL»
