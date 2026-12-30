import CompleteReducibility.Relative.G2Sums
import Papers.OnRelativeCompleteReducibility.Classical.FormIdeals

/-! # The split stabiliser as a closed subgroup of GL₇

The scheme here is the reduced closure of the matrix subgroup
when applied over the geometric field. Polynomial equations recover its points.
-/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

variable (k) in
/-- Simultaneous stabiliser of the quadratic and trilinear forms. -/
def formMatrices : Subgroup (Matrix.GeneralLinearGroup (Fin 7) k) where
  carrier := {g | Preserves (act (ofMatrix k g))}
  one_mem' := by
    change Preserves (act (ofMatrix k 1))
    rw [map_one, map_one]
    exact preserves_refl
  mul_mem' := by
    intro g h hg hh
    change Preserves (act (ofMatrix k (g*h)))
    rw [map_mul, map_mul]
    exact Preserves.trans hh hg
  inv_mem' := by
    intro g hg
    change Preserves (act (ofMatrix k g⁻¹))
    rw [map_inv, map_inv]
    exact Preserves.symm hg

variable (k) in
noncomputable abbrev formIdeal : Ideal (GLHopf k (Fin 7)) :=
  matrixGroupIdeal k _ (formMatrices k)

noncomputable def acted (x : V k) : V (GLHopf k (Fin 7)) := fun i => Orth.linForm k i x

lemma eval_q (M : Matrix.GeneralLinearGroup (Fin 7) k) (x : V k) :
    (GLHopf.glPoint M).ofConv (q (acted x)) = q (act (ofMatrix k M) x) := by
  simp only [act_matrix, q, acted, map_add, map_pow, map_mul, Orth.ofConv_linForm]

lemma eval_f (M : Matrix.GeneralLinearGroup (Fin 7) k) (x y z : V k) :
    (GLHopf.glPoint M).ofConv (f (acted x) (acted y) (acted z)) =
      f (act (ofMatrix k M) x) (act (ofMatrix k M) y) (act (ofMatrix k M) z) := by
  simp only [act_matrix, f, volume, acted, map_add, map_sub, map_mul, Orth.ofConv_linForm]

theorem kills_formIdeal (M : Matrix.GeneralLinearGroup (Fin 7) k) :
    KillsIdeal k _ (formIdeal k) (GLHopf.glPoint M) ↔ Preserves (act (ofMatrix k M)) := by
  refine ⟨fun h => ⟨fun x => ?_, fun x y z => ?_⟩,
    fun hm => killsIdeal_matrixGroupIdeal_of_mem (S := formMatrices k) hm⟩
  · let p := q (acted x) - algebraMap k _ (q x)
    have hp : p ∈ formIdeal k := by
      rw [formIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff]
      rintro _ ⟨a, ha, rfl⟩
      change (GLHopf.glPoint a).ofConv p = 0
      change Preserves (act (ofMatrix k a)) at ha
      simp [p, eval_q, ha.quad]
    simpa [p, eval_q, sub_eq_zero] using h _ hp
  · let p := f (acted x) (acted y) (acted z) - algebraMap k _ (f x y z)
    have hp : p ∈ formIdeal k := by
      rw [formIdeal, matrixGroupIdeal, mem_vanishingIdeal_iff]
      rintro _ ⟨a, ha, rfl⟩
      change (GLHopf.glPoint a).ofConv p = 0
      change Preserves (act (ofMatrix k a)) at ha
      simp [p, eval_f, ha.tri]
    simpa [p, eval_f, sub_eq_zero] using h _ hp

/-- Geometric point characterisation, allowing also thickenings. -/
def FormStabilizer (K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))) : Prop :=
  ∀ g, g ∈ K.pointsSubgroup (baseSpec k) ↔ Preserves (act g)

variable (k)

noncomputable abbrev splitGroup : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7))) :=
  ClosedSubgroupScheme.ofHopfIdeal k _ (formIdeal k)

theorem splitGroup_points : FormStabilizer (splitGroup k) := by
  intro g
  obtain ⟨M,rfl⟩ := (ofMatrix k).surjective g
  change Spec.mapMulEquiv (GLHopf.glPoint M) ∈ (splitGroup k).pointsSubgroup (baseSpec k) ↔ _
  exact (mem_pointsSubgroup_ofHopfIdeal_iff_killsIdeal (formIdeal k) (GLHopf.glPoint M)).trans
    (kills_formIdeal M)

end SplitG2
