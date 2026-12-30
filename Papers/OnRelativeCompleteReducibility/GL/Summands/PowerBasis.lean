import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockAction

/-! # Realising cocharacters from point actions on a spanning set -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

open Module Submodule

noncomputable def atUnit (c : Cocharacter k (Spec[k] (GLHopf k n))) (t : kˣ) : Pt k n :=
  Spec.mapMulEquiv (cocharEval c t)

def PowerVector (ρ : kˣ → Pt k n) (m : ℤ) (v : n → k) : Prop :=
  ∀ t, act (ρ t) v = (t : k) ^ m • v

def PowerSpanning (ρ : kˣ → Pt k n) : Prop :=
  ⊤ ≤ span k {v | ∃ m, PowerVector ρ m v}

lemma powerVector_single (w : n → ℤ) (i : n) :
    PowerVector (atUnit (cocharOfWeights k w)) (w i) (Pi.single i 1) := by
  intro t
  ext j
  let g := cocharEval (k := k) (cocharOfWeights k w) t
  have he : ofMatrix k (GLHopf.pointsEquiv k k _ g) = Spec.mapMulEquiv g := by simp [ofMatrix]
  rw [atUnit, ← he, act_matrix]
  unfold g cocharEval
  rw [matrix_cocharOfWeights, Matrix.mulVec_diagonal]
  change laurentEvalT k t (AddMonoidAlgebra.single (w j) 1) * _ = _
  rw [laurentEvalT_single, smul_eq_mul, mul_one, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst j; rfl
  · simp [hj]

/-- No group law on ρ is assumed. The spanning condition forces algebraicity
and multiplicativity simultaneously. -/
theorem PowerSpanning.realize {ρ : kˣ → Pt k n} (h : PowerSpanning ρ) :
    ∃ c : Cocharacter k (Spec[k] (GLHopf k n)), atUnit c = ρ := by
  classical
  let a := Pi.basisFun k n
  let b := Basis.ofSpan h
  let e := b.indexEquiv a
  let b' := b.reindex e
  have hv (i : n) : ∃ m, PowerVector ρ m (b' i) :=
    Basis.ofSpan_subset h ⟨e.symm i, by simp [b', b]⟩
  choose w hw using hv
  obtain ⟨x, hx⟩ := act.surjective (a.equiv b' (Equiv.refl _))
  obtain ⟨g, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective x
  have he (i) : act (Spec.mapMulEquiv g) (Pi.single i 1) = b' i := by
    rw [hx, ← Pi.basisFun_apply]
    exact a.equiv_apply i b' (Equiv.refl _)
  refine ⟨cocharConj g (cocharOfWeights k w), ?_⟩
  funext t
  apply act.injective
  apply b'.ext'
  intro i
  rw [hw i t, ← he, atUnit, cocharEval_cocharConj, map_mul Spec.mapMulEquiv, map_mul Spec.mapMulEquiv,
    map_inv Spec.mapMulEquiv, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]
  exact (congrArg (act (Spec.mapMulEquiv g)) (powerVector_single w i t)).trans (map_smul _ _ _)

lemma powerSpanning_atUnit [IsAlgClosed k] {d : ℕ}
    (c : Cocharacter k (Spec[k] (GLHopf k (Fin d)))) : PowerSpanning (atUnit c) := by
  obtain ⟨g, w, he⟩ := diagonalize c
  let x := Spec.mapMulEquiv g
  let b := (Pi.basisFun k (Fin d)).map (act x).symm
  rw [PowerSpanning, ← b.span_eq]
  apply span_mono
  rintro _ ⟨i, rfl⟩
  refine ⟨w i, fun t => (act x).injective ?_⟩
  have hh := powerVector_single (k := k) w i t
  rw [← he, atUnit, cocharEval_cocharConj, map_mul Spec.mapMulEquiv,
    map_mul Spec.mapMulEquiv, map_inv Spec.mapMulEquiv] at hh
  rw [← act_conj, map_smul]
  have hb : act x (b i) = Pi.single i (1 : k) := by simp [b]
  rw [hb]
  exact hh

end AlgebraicGeometry.GroupScheme.«GL»
