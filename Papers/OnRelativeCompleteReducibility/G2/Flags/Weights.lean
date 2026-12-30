import Papers.OnRelativeCompleteReducibility.G2.Flags.Diagonal
import Papers.OnRelativeCompleteReducibility.GL.Weights.RegularDiagonal

/-! # The seven integer weights and diagonalisation in the stabiliser -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

def weights (s t : ℤ) : Fin 7 → ℤ := ![s,t,s-t,0,t-s,-t,-s]

lemma pow_weights (z : kˣ) (s t : ℤ) :
    (fun i => z ^ (weights s t i)) = torus (z ^ s) (z ^ t) := by
  funext i
  fin_cases i <;> simp [weights, torus, zpow_sub, zpow_neg, div_eq_mul_inv]

lemma act_scale (w : Fin 7 → ℤ) (z : kˣ) :
    act (atUnit (cocharOfWeights k w) z) = scale (fun i => z ^ (w i)) := by
  ext v i
  rw [atUnit, act_eval, scale_apply, Units.val_zpow_eq_zpow_val]

variable [Infinite k]

theorem FormStabilizer.cochar (h : FormStabilizer K) (s t : ℤ) :
    ∃ r : Cocharacter k K.carrier, K.cocharacter k r = cocharOfWeights k (weights s t) := by
  apply K.exists_cocharacter_of_eval_mem
  intro z
  apply (h _).mpr
  change Preserves (act (atUnit (cocharOfWeights k (weights s t)) z))
  rw [act_scale, pow_weights]
  exact preserves_torus _ _

theorem FormStabilizer.weights_eq (h : FormStabilizer K) {w : Fin 7 → ℤ}
    (hw : ∃ r : Cocharacter k K.carrier, K.cocharacter k r = cocharOfWeights k w) :
    w = weights (w 0) (w 1) := by
  obtain ⟨r, hr⟩ := hw
  have : Infinite kˣ := infinite_units_of_infinite_field
  funext i
  apply eq_of_zpow_eq_on_infinite (Set.infinite_univ (α := kˣ))
  intro z _
  have ht := (h _).mp (mapMulEquiv_cocharEval_mem K r z)
  rw [hr] at ht
  change Preserves (act (atUnit (cocharOfWeights k w) z)) at ht
  rw [act_scale] at ht
  exact congrFun ((relations_of_preserves ht).eq_torus.trans (pow_weights z (w 0) (w 1)).symm) i

lemma regular_weights : Function.Injective (weights 3 2) := by
  intro i j
  fin_cases i <;> fin_cases j <;> decide

omit [Infinite k] in
theorem FormStabilizer.diagonalize [IsAlgClosed k] (h : FormStabilizer K)
    (c : Cocharacter k K.carrier) :
    ∃ g ∈ K.pointsSubgroup (baseSpec k), ∃ s t : ℤ,
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k c) =
        cocharOfWeights k (weights s t) := by
  obtain ⟨g,hg,w,hw,he⟩ := diagonalize_of_regular regular_weights (h.cochar 3 2) c
  exact ⟨g,hg,w 0,w 1,he.trans (congrArg (cocharOfWeights k) (h.weights_eq hw))⟩

end SplitG2
