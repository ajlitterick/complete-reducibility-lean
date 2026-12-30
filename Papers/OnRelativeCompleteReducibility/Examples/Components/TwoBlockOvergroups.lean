import Papers.OnRelativeCompleteReducibility.Examples.Components.TwoBlockWeights

/-! # All geometric parabolics above the block triangular subgroup -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

open Matrix

namespace TwoBlocks

variable {k : Type u} [Field k] [IsAlgClosed k]
  {d : Cocharacter k (Spec[k] (A k))}

/-- Equality after discarding a common scalar weight. -/
theorem diagChar_parabolic_eq {w : Fin 4 → ℤ} (hw : w 2 = w 3) :
    dynamicParabolic k (A k) (diagChar k w) = P k (w 0 - w 1) (w 2 - w 1) := by
  have he (i : Fin 4) : weight (w 0 - w 1) (w 2 - w 1) i = w i - w 1 := by
    fin_cases i <;> simp [weight, hw]
  ext z
  obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
  simp only [diagChar_parabolic, mem_P, he, sub_lt_sub_iff_right]

omit [IsAlgClosed k] in
theorem monomial_shift_zero (s : Equiv.Perm (Fin 4)) (h : ∀ i, label (s i) = label i) :
    BlockShift.HasShift label (GL.monomialMatrix (fun _ => (1 : kˣ)) s) 0 := by
  intro i j hij
  rw [add_zero] at hij
  rw [GL.monomialMatrix_apply, ite_eq_right]
  intro e
  exact (hij ((h i).symm.trans (congrArg label e))).elim

theorem weights_eq_of_Q_le {w : Fin 4 → ℤ}
    (h : Q k ≤ dynamicParabolic k (A k) (diagChar k w))
    (s : Equiv.Perm (Fin 4)) (hs : ∀ i, label (s i) = label i) (i : Fin 4) :
    w (s i) = w i := by
  have hm := monomial_shift_zero (k := k) s hs
  obtain ⟨x, hx⟩ := exists_mat ⟨0, hm⟩
  have ht := (ambient_parabolic _ x).mpr (h ((mem_Q x).mpr (hx.symm ▸ hm)))
  rw [ambient_diagChar, hx, GL.monomial_mem_dynamicParabolic_iff] at ht
  exact ht i

/-- Every ambient overgroup of H is already represented in the small
two-dimensional torus of the original example. -/
theorem allowed_of_H_le (h : H k ≤ dynamicParabolic k (A k) d) :
    IsRelativeRParabolic k (A k) (K k) (dynamicParabolic k (A k) d) := by
  let T := dynamicParabolic k (GLHopf k (Fin 4)) (ambientChar d)
  have hs (g : GL (Fin 4) k) (hg : BlockShift.HasShift label g 0)
      (hz : g.val 1 0 = 0) : GL.ofMatrix k g ∈ T := by
    obtain ⟨x, hx⟩ := exists_mat ⟨0, hg⟩
    rw [← hx]
    apply (ambient_parabolic d x).mpr
    apply h
    rw [mem_H, hx]
    exact ⟨hg, hz⟩
  have hd (g : GL (Fin 4) k) (hg : ∀ i j, i ≠ j → g.val i j = 0) : GL.ofMatrix k g ∈ T :=
    hs g (fun i j he => hg i j (ne_of_apply_ne label (by rwa [add_zero] at he))) (hg 1 0 (by decide))
  obtain ⟨w, hw⟩ := GL.exists_cocharOfWeights_of_le ⟨ambientChar d, rfl⟩ hd
  let s : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have ht := hs _ (monomial_shift_zero s (by decide)) (by
    simp only [GL.monomialMatrix_apply, show s 1 ≠ 0 by decide, ↓reduceIte])
  unfold T at ht
  rw [hw, GL.monomial_mem_dynamicParabolic_iff] at ht
  have he : dynamicParabolic k (A k) d = dynamicParabolic k (A k) (diagChar k w) := by
    ext z
    obtain ⟨x, rfl⟩ := (Spec.mapMulEquiv (R := k) (S := A k) (T := k)).surjective z
    rw [← ambient_parabolic, ← ambient_parabolic, ambient_diagChar]
    exact iff_of_eq (congrArg (fun U => GL.ofMatrix k (mat x) ∈ U) hw)
  have hw' : w 2 = w 3 := by simpa [s] using (ht 2).symm
  rw [he, diagChar_parabolic_eq hw']
  exact allowed _ _

theorem proper_overgroup_of_H {S : Subgroup (Points (Spec[k] (A k)) (baseSpec k))}
    (hs : IsRParabolic k (A k) S) (hn : S ≠ ⊤) (h : H k ≤ S) :
    S = H k ∨ S = Q k := by
  obtain ⟨e, rfl⟩ := hs
  have hp := allowed_of_H_le h
  by_cases hl : IsRLevi k (A k) (dynamicParabolic k (A k) e)
  · right
    exact le_antisymm (proper_le_Q hp hn) ((Q_eq_identityComponent (k := k)).trans_le
      ((hp.isRLevi_iff_identityComponent_le (reductive (k := k))).mp hl))
  · exact .inl (le_antisymm ((H_maximal_nonLevi (k := k)).2 ⟨hp, hl⟩ h) h)

end TwoBlocks

end AlgebraicGeometry.GroupScheme
