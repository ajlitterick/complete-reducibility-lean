import Papers.OnRelativeCompleteReducibility.GL.Flags.Glue
import Papers.OnRelativeCompleteReducibility.Parabolics.Units.UnitSeparation

/-! # Cocharacters supported on one summand -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] [IsAlgClosed k] {d : ℕ}
  {F D : Set (Submodule k (Fin d → k))} {U W : Submodule k (Fin d → k)}
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin d)))}
  {H P Q : Subgroup (Pt k (Fin d))}

variable {Z : Submodule k (Fin d → k)}

/-- When U and Z are complementary this is exactly the embedded GL(U):
fix Z pointwise and induce the identity on the quotient by U. -/
def BlockAction (U Z : Submodule k (Fin d → k)) (x : Pt k (Fin d)) : Prop :=
  (∀ z ∈ Z, act x z = z) ∧ ∀ v, act x v - v ∈ U

omit [IsAlgClosed k] in
lemma act_eval (w : Fin d → ℤ) (t : kˣ) (v : Fin d → k) (i : Fin d) :
    act (Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k w) t)) v i =
      (t : k) ^ w i * v i := by
  let g := cocharEval (k := k) (cocharOfWeights k w) t
  have he : ofMatrix k (GLHopf.pointsEquiv k k _ g) = Spec.mapMulEquiv g := by simp [ofMatrix]
  rw [← he, act_matrix]
  unfold g cocharEval
  rw [matrix_cocharOfWeights, Matrix.mulVec_diagonal]
  change laurentEvalT k t (AddMonoidAlgebra.single (w i) 1) * v i = _
  rw [laurentEvalT_single, smul_eq_mul, mul_one]

omit [IsAlgClosed k] in
lemma act_conj (g x : Pt k (Fin d)) (v : Fin d → k) :
    act (g * x * g⁻¹) (act g v) = act g (act x v) := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

omit [IsAlgClosed k] in
lemma mem_move_act (g : Pt k (Fin d)) (v : Fin d → k) :
    act g v ∈ move g W ↔ v ∈ W := by
  rw [mem_move, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]

omit [IsAlgClosed k] in
lemma blockAction_conj (g x : Pt k (Fin d)) :
    BlockAction (move g U) (move g Z) (g * x * g⁻¹) ↔ BlockAction U Z x := by
  constructor
  · intro h
    refine ⟨fun z hz => (act g).injective ?_, fun v => (mem_move_act g _).mp ?_⟩
    · rw [← act_conj, h.1 _ ((mem_move_act g z).mpr hz)]
    · rw [map_sub, ← act_conj]
      exact h.2 _
  · intro h
    constructor
    · intro v hv
      obtain ⟨z, rfl⟩ := (act g).surjective v
      rw [act_conj, h.1 _ ((mem_move_act _ _).mp hv)]
    · intro v
      obtain ⟨z, rfl⟩ := (act g).surjective v
      rw [act_conj, ← map_sub]
      exact (mem_move_act _ _).mpr (h.2 z)

omit [IsAlgClosed k] in
lemma exists_moved_scalar [Infinite k] {a : ℤ} (ha : a ≠ 0) :
    ∃ t : kˣ, (t : k) ^ a ≠ 1 := by
  have : Infinite kˣ := infinite_units_of_infinite_field
  by_contra! h
  exact ha (eq_of_zpow_eq_on_infinite (Set.infinite_univ (α := kˣ)) fun t _ =>
    Units.ext (by simp [Units.val_zpow_eq_zpow_val, h t]))

omit [IsAlgClosed k] in
lemma block_cut [Infinite k] (w : Fin d → ℤ)
    (h : ∀ t : kˣ, BlockAction U Z
      (Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k w) t))) (m : ℤ) :
    levelGE k w m ≤ U ∨ Z ≤ levelGE k w m := by
  rcases lt_or_ge 0 m with hm|hm
  · left
    apply (level_le_iff w m).mpr
    intro i hi
    obtain ⟨t, ht⟩ := exists_moved_scalar (k := k) (show w i ≠ 0 by omega)
    let e := (Pi.single i (1 : k) : Fin d → k)
    have he : act (Spec.mapMulEquiv (cocharEval (k := k) (cocharOfWeights k w) t)) e - e =
        ((t : k) ^ w i - 1) • e := by
      ext j
      rw [Pi.sub_apply, act_eval, Pi.smul_apply, smul_eq_mul]
      by_cases hj : j = i
      · subst j; rw [sub_mul, one_mul]
      · simp [e, hj]
    have hu := (h t).2 e
    rw [he] at hu
    simpa only [inv_smul_smul₀ (sub_ne_zero.mpr ht)] using U.smul_mem ((t : k) ^ w i - 1)⁻¹ hu
  · right
    intro z hz i hi
    obtain ⟨t, ht⟩ := exists_moved_scalar (k := k) (show w i ≠ 0 by omega)
    have he := congrFun ((h t).1 z hz) i
    rw [act_eval] at he
    exact Classical.byContradiction fun hn => ht (mul_right_cancel₀ hn (he.trans (one_mul _).symm))

/-- Upper bound on the possible steps. It needs only one inclusion
of point groups, without assuming complementarity. -/
lemma Appears.block (h : Appears K W)
    (hk : ∀ x ∈ K.pointsSubgroup (baseSpec k), BlockAction U Z x) : W ≤ U ∨ Z ≤ W := by
  obtain ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, hw⟩ := h
  obtain ⟨g, w, he⟩ := diagonalize (K.cocharacter k c)
  let x := Spec.mapMulEquiv g
  have hm := (move_mem_steps x).mpr hw
  unfold x at hm
  rw [parabolic_conj, he, steps_weights] at hm
  obtain ⟨-, -, m, hm⟩ := hm
  rw [← (move x).le_iff_le, ← (move x).le_iff_le (x := Z)]
  unfold x
  rw [hm]
  apply block_cut
  intro t
  rw [← he, cocharEval_cocharConj, map_mul, map_mul, map_inv, blockAction_conj]
  exact hk _ (mapMulEquiv_cocharEval_mem K c t)

end AlgebraicGeometry.GroupScheme.«GL»
