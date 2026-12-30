import Papers.OnRelativeCompleteReducibility.GL.Summands.PowerBasis

/-! # The intrinsic filtration on the natural representation -/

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

open Submodule

/-- The span of vectors on which the prescribed point action has
one weight at least m. It includes the endpoint subspaces. -/
noncomputable def weightTail (ρ : kˣ → Pt k (Fin d)) (m : ℤ) : Submodule k (Fin d → k) :=
  span k {v | ∃ j, m ≤ j ∧ PowerVector ρ j v}

omit [IsAlgClosed k] in
lemma PowerVector.map {j : ℤ} {v : Fin d → k} (hv : PowerVector ρ j v)
    (f : Module.End k (Fin d → k))
    (hf : ∀ t v, f (act (ρ t) v) = act (σ t) (f v)) : PowerVector σ j (f v) := by
  intro t
  rw [← hf, hv t, map_smul]

omit [IsAlgClosed k] in
lemma map_weightTail (f : Module.End k (Fin d → k))
    (hf : ∀ t v, f (act (ρ t) v) = act (σ t) (f v)) (m : ℤ) :
    weightTail ρ m ≤ (weightTail σ m).comap f := by
  apply span_le.mpr
  rintro v ⟨j, hj, hv⟩
  exact subset_span (show f v ∈ {v | ∃ j, m ≤ j ∧ PowerVector σ j v} from ⟨j, hj, hv.map f hf⟩)

omit [IsAlgClosed k] in
lemma weightTail_weights [Infinite k] (w : Fin d → ℤ) (m : ℤ) :
    weightTail (atUnit (cocharOfWeights k w)) m = levelGE k w m := by
  apply le_antisymm
  · apply span_le.mpr
    rintro v ⟨j, hj, hv⟩ i hi
    by_contra hn
    have : Infinite kˣ := infinite_units_of_infinite_field
    have he : w i = j := by
      apply eq_of_zpow_eq_on_infinite (Set.infinite_univ (α := kˣ))
      intro t _
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val]
      apply mul_right_cancel₀ hn
      simpa only [atUnit, act_eval, Pi.smul_apply, smul_eq_mul] using congrFun (hv t) i
    omega
  · apply (level_le_iff w m).mpr
    intro i hi
    exact subset_span ⟨w i, hi, powerVector_single w i⟩

omit [IsAlgClosed k] in
lemma move_weightTail (g : WithConv (GLHopf k (Fin d) →ₐ[k] k)) (m : ℤ) :
    move (Spec.mapMulEquiv g) (weightTail (atUnit c) m) =
      weightTail (atUnit (cocharConj g c)) m := by
  let x := Spec.mapMulEquiv g
  have he (t v) : act x (act (atUnit c t) v) = act (atUnit (cocharConj g c) t) (act x v) := by
    simp only [atUnit, cocharEval_cocharConj, map_mul Spec.mapMulEquiv, map_inv Spec.mapMulEquiv]
    exact (act_conj x _ v).symm
  apply le_antisymm
  · rw [move, orderIsoMapComap_apply, map_le_iff_le_comap]
    exact map_weightTail (act x).toLinearMap he m
  · intro v hv
    rw [mem_move]
    refine map_weightTail (ρ := atUnit (cocharConj g c)) (σ := atUnit c)
      (act x⁻¹).toLinearMap ?_ m hv
    intro t v
    obtain ⟨w, rfl⟩ := (act x).surjective v
    simp only [LinearEquiv.coe_toLinearMap, ← he, ← mul_apply_eq_comp, ← map_mul,
      inv_mul_cancel_left, inv_mul_cancel, map_one, one_apply_eq_self]

lemma steps_weightTail :
    W ∈ steps (dynamicParabolic k _ c) ↔ W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∃ m, W = weightTail (atUnit c) m := by
  obtain ⟨g, w, he⟩ := diagonalize c
  let e := move (Spec.mapMulEquiv g)
  have hb : e W = ⊥ ↔ W = ⊥ := by rw [← e.map_bot, e.injective.eq_iff, e.map_bot]
  have ht : e W = ⊤ ↔ W = ⊤ := by rw [← e.map_top, e.injective.eq_iff, e.map_top]
  rw [← move_mem_steps (Spec.mapMulEquiv g), parabolic_conj, he, steps_weights]
  simp only [ne_eq, show move (Spec.mapMulEquiv g) = e from rfl, hb, ht]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun m => ?_
  rw [← e.injective.eq_iff (a := W)]
  unfold e
  rw [move_weightTail, he, weightTail_weights]

theorem mem_parabolic_iff_weightTail :
    x ∈ dynamicParabolic k _ c ↔
      ∀ m v, v ∈ weightTail (atUnit c) m → act x v ∈ weightTail (atUnit c) m := by
  constructor
  · intro hx m v hv
    by_cases hb : weightTail (atUnit c) m = ⊥
    · simp only [hb, Submodule.mem_bot] at hv ⊢
      rw [hv, map_zero]
    by_cases ht : weightTail (atUnit c) m = ⊤
    · rw [ht]; exact Submodule.mem_top
    exact (steps_weightTail.mpr ⟨hb, ht, m, rfl⟩).2.2 x hx v hv
  · intro hx
    rw [← flagStab_steps ⟨c, rfl⟩]
    intro W hw
    obtain ⟨-, -, m, rfl⟩ := steps_weightTail.mp hw
    apply Submodule.eq_of_le_of_finrank_le
    · rw [move, orderIsoMapComap_apply, map_le_iff_le_comap]
      exact fun v hv => hx m v hv
    · rw [move, orderIsoMapComap_apply, LinearEquiv.finrank_map_eq]

end AlgebraicGeometry.GroupScheme.«GL»
