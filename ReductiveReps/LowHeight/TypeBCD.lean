import ReductiveReps.LowHeight.ClassicalEstimate
import ReductiveReps.LowHeight.HeightFormula
import ReductiveReps.LowHeight.LinkageCriterion

/-! # Low-height linkage for types B, C and D of rank at least three -/

open CategoryTheory AlgebraicGeometry ReflectionParabolic
universe u v

namespace AlgebraicGeometry.GroupScheme.LowHeight

variable {k A : Type u} [Field k] [IsAlgClosed k] [CommRing A] [HopfAlgebra k A]
  [Algebra.FiniteType k A] [IsDomain A] {I : Ideal A} [I.IsHopfIdeal k]
  [IsDomain (A ⧸ I)] {hr : IsReductive k (Spec[k] A)} {hT : IsMaxTorusIdeal k A I}

open IntVector

theorem noLinks_BCD {N : ℕ} {e : ℤ} (he : e = 0 ∧ 1 ≤ N ∨ e = 1 ∨ e = 2)
    (p : ℕ) [Fact p.Prime] [CharP k p] (hsc : IsSimplyConnected I hr hT)
    (ht : IsOfDynkinType I hr hT (typeBCD e (N + 3))) :
    ∃ b' : (reductiveRootDatum I hr hT).Base, NoLinks b' p := by
  obtain ⟨_,b',Y,hY,hf,hrk⟩ := exists_isCoordBCD_of_isSimplyConnected he hsc ht
  have he' := he.imp_left And.left
  have hs := height_formula hsc b' 2 (fun x => twiceHeight e (Y x))
    (fun x y => by simp [map_add,twiceHeight,add_mul,Finset.sum_add_distrib])
    (fun i hi => twiceHeight_simple he' (hY.simple i hi))
  refine ⟨b',fun {μ ν} h hlt => ?_⟩
  by_contra hne
  have hz := hY.dominantBCD h.dominant_right
  have hw := hY.dominantBCD h.dominant_left
  have hz0 : 0 < Y ν 0 := by
    have h₀ := hY.cone_first h.sub_mem
    simp only [map_sub,Pi.sub_apply,id] at h₀
    by_contra! h'
    have hμ := hw.eq_zero (le_antisymm (by omega) hw.zero_nonneg)
    have hν := hz.eq_zero (le_antisymm h' hz.zero_nonneg)
    exact hne (hY.inj (hμ.trans hν.symm))
  have hp2 : p ≠ 2 := by
    have hh := hz.lower_height he'
    have h₁ := hs ν
    have h₂ := hz.i1_nonneg
    let d : ℤ := if e = 0 then 0 else 3 - e
    have hd : 0 ≤ d := by unfold d; split <;> omega
    have hl : 4 ≤ Y ν 0 * (2 * N + 4 + d) :=
      le_trans (by norm_num : (4 : ℤ) ≤ 1 * 4)
        (mul_le_mul (by omega) (by omega) (by norm_num) (by omega))
    have hr' : 0 ≤ Y ν (i1 N) * (2 * N + 2 + d) := mul_nonneg h₂ (by omega)
    unfold d at hl hr'
    omega
  refine (h.linkedPair hY he' hf hrk p hp2 hne).height_ge he' ?_
    (by rw [← hs]; omega)
  have hu := hY.cone_induction (P := fun z => 0 ≤ z 0 + z 1) (by simp)
    (fun _ _ hx hy => by rw [Pi.add_apply,Pi.add_apply]; omega)
    (fun _ hs' => hs'.first_two hY.nonneg) h.sub_mem
  rw [map_sub,Pi.sub_apply,Pi.sub_apply] at hu
  change Y μ 0 + Y μ 1 ≤ Y ν 0 + Y ν 1
  omega

end AlgebraicGeometry.GroupScheme.LowHeight
