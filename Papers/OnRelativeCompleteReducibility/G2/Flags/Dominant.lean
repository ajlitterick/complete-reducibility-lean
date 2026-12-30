import Papers.OnRelativeCompleteReducibility.G2.Flags.Chamber
import AlgGroups.Structure.Isogeny.Cocharacters

/-! # Dominant representatives of the cocharacters of the split stabiliser -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {c d : Cocharacter k (Spec[k] (GLHopf k n))} {g : Pt k n}

theorem atUnit_conj (c : Cocharacter k (Spec[k] (GLHopf k n))) (g : Pt k n) (z : kˣ) :
    atUnit (Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c) z =
      g * atUnit c z * g⁻¹ := by
  obtain ⟨x,rfl⟩ := (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).surjective g
  change Spec.mapMulEquiv (cocharEval (k := k) (cocharConj x c) z) = _
  rw [cocharEval_cocharConj, map_mul, map_mul, map_inv]
  rfl

theorem act_conj_apply (g x : Pt k n) (v : n → k) :
    act (g * x * g⁻¹) (act g v) = act g (act x v) := by
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel_right, map_mul, mul_apply_eq_comp]

theorem conj_eq_iff_action [IsAlgClosed k] :
    Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) c = d ↔
      ∀ (z : kˣ) (v : n → k), act g (act (atUnit c z) v) = act (atUnit d z) (act g v) := by
  constructor
  · rintro rfl z v
    rw [atUnit_conj, act_conj_apply]
  · intro h
    apply cochar_ext_eval
    intro z
    apply (Spec.mapMulEquiv (R := k) (S := GLHopf k n) (T := k)).injective
    change atUnit _ z = atUnit d z
    rw [atUnit_conj]
    apply act.injective
    apply LinearEquiv.ext
    intro x
    obtain ⟨v,rfl⟩ := (act g).surjective x
    rw [act_conj_apply]
    exact h z v

end AlgebraicGeometry.GroupScheme.«GL»

open AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»

namespace SplitG2

variable {k : Type u} [Field k] [IsAlgClosed k]
  {K : ClosedSubgroupScheme (Spec[k] (GLHopf k (Fin 7)))}
  {H P : Subgroup (Pt k (Fin 7))} {U W : Space k} {x : V k}
  {F D : Set (Space k)} {g : Pt k (Fin 7)}

/-- Conjugacy by an actual point of K to a dominant weight vector
in the given coordinates. -/
theorem FormStabilizer.dominant (h : FormStabilizer K) (c : Cocharacter k K.carrier) :
    ∃ g ∈ K.pointsSubgroup (baseSpec k), ∃ s t : ℤ, 0 ≤ s-t ∧ s-t ≤ t ∧
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ g) (K.cocharacter k c) =
        cocharOfWeights k (weights s t) := by
  obtain ⟨g,hg,s,t,he⟩ := h.diagonalize c
  obtain ⟨a,b,⟨u,hu,hf⟩,ha,hb⟩ := weight_chamber k s t
  obtain ⟨v,rfl⟩ := (act (k := k) (n := Fin 7)).surjective u
  refine ⟨v*g, mul_mem ((h v).mpr hu) hg, a, b, ha, hb, conj_eq_iff_action.mpr ?_⟩
  intro z x
  rw [map_mul, mul_apply_eq_comp, mul_apply_eq_comp, conj_eq_iff_action.mp he z,
    act_scale, act_scale]
  exact hf _ _

end SplitG2
