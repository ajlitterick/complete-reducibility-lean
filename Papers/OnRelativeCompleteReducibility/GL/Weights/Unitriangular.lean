import Papers.OnRelativeCompleteReducibility.GL.Weights.LeviTest
import Papers.OnRelativeCompleteReducibility.Parabolics.Compatibility

/-!
# Transvections and unitriangular subgroups

For a diagonal cocharacter, transvections in the unipotent subgroup
detect strict inequalities between weights. A transvection from a
lowest to a highest weight commutes with the entire subgroup.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

namespace «GL»

variable {k : Type u} [Field k]

section Matrices

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mem_dynamicUnipotent_cocharOfWeights_iff (w : n → ℤ)
    (g : Matrix.GeneralLinearGroup n k) :
    ofMatrix k g ∈ dynamicUnipotent k _ (cocharOfWeights k w) ↔
      ∀ i j, w i ≤ w j → g.val i j = if i = j then 1 else 0 := by
  rw [ofMatrix, MulEquiv.trans_apply, ← killsIdeal_unipotent_iff_mem,
    killsIdeal_dynamicUnipotentIdeal_cocharOfWeights_iff]
  simp only [← pointsEquiv_apply_entry k, MulEquiv.apply_symm_apply]
  constructor
  · rintro ⟨hl, he⟩ i j h
    rcases h.eq_or_lt with h | h
    · exact he i j h
    · rw [ite_eq_right (ne_of_apply_ne _ h.ne)]
      exact hl i j h
  · intro h
    refine ⟨fun i j hij => ?_, fun i j hij => h i j hij.le⟩
    rw [h i j hij.le, ite_eq_right (ne_of_apply_ne _ hij.ne)]

theorem transvection_mem_unipotent_iff (w : n → ℤ) {i j : n} (hij : i ≠ j)
    {a : k} (ha : a ≠ 0) :
    ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij a) ∈
      dynamicUnipotent k _ (cocharOfWeights k w) ↔ w j < w i := by
  rw [mem_dynamicUnipotent_cocharOfWeights_iff]
  constructor
  · intro h
    by_contra! hle
    have hz : Matrix.transvection i j a i j = if i = j then 1 else 0 := h i j hle
    simp [Matrix.transvection, hij, ha] at hz
  · intro h x y hxy
    change Matrix.transvection i j a x y = _
    have hne : ¬ (i = x ∧ j = y) := by
      rintro ⟨rfl, rfl⟩
      exact h.not_ge hxy
    simp [Matrix.transvection, Matrix.one_apply, hne]

/-- A transvection between the extremal weights centralises U(w).
The extremal weight spaces need not be one-dimensional. -/
theorem transvection_centralizes_unipotent {w : n → ℤ} {i j : n} (hij : i ≠ j)
    (hi : ∀ r, w r ≤ w i) (hj : ∀ r, w j ≤ w r) (a : k) :
    ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij a) ∈
      Subgroup.centralizer (dynamicUnipotent k _ (cocharOfWeights k w) : Set _) := by
  apply Subgroup.mem_centralizer_iff.mpr
  intro g hg
  obtain ⟨x, rfl⟩ := (ofMatrix k (n := n)).surjective g
  have h := (mem_dynamicUnipotent_cocharOfWeights_iff w x).mp hg
  rw [← map_mul, ← map_mul]
  apply congrArg (ofMatrix k)
  apply Units.ext
  change x.val * Matrix.transvection i j a = Matrix.transvection i j a * x.val
  ext r s
  by_cases hr : r = i
  · subst r
    by_cases hs : s = j
    · subst s
      simp [h i i (hi i), h j j (hj j)]
    · simp [hs, h j s (hj s), Ne.symm hs]
  · by_cases hs : s = j
    · subst s
      simp [hr, h r i (hi r)]
    · simp [hr, hs]

end Matrices

variable {n : ℕ} [IsAlgClosed k] {w : Fin n → ℤ}
  {P : Subgroup (Points (Spec[k] (GLHopf k (Fin n))) (baseSpec k))}

/-- A parabolic containing a full unitriangular group contains its
standard Borel. Recover diagonal weights by the regular cocharacter
and read off their order with transvections. -/
theorem parabolic_le_of_unipotent_le_of_injective_weights (hw : Function.Injective w)
    (hp : IsRParabolic k _ P) (hu : dynamicUnipotent k _ (cocharOfWeights k w) ≤ P) :
    dynamicParabolic k _ (cocharOfWeights k w) ≤ P := by
  have ht := hp.cocharEval_mem_of_unipotent_le (glHopf_isReductive k n) _ hu
  obtain ⟨v, he⟩ := exists_cocharOfWeights_of_separating_pair (w := w) (v := w) hp
    (fun _ _ h _ => hw h) ht ht
  rw [he] at hu ⊢
  rw [parabolic_le_iff_weights]
  intro i j hij
  rcases hij.eq_or_lt with h | h
  · rw [hw h]
  · have hne := ne_of_apply_ne w h.ne
    exact (transvection_mem_parabolic_iff v hne.symm (one_ne_zero (α := k))).mp
      (hu ((transvection_mem_unipotent_iff w hne.symm (one_ne_zero (α := k))).mpr h))

/-- In every proper parabolic over this unitriangular group,
a transvection from the lowest to the highest weight belongs
to the unipotent radical. -/
theorem extremal_transvection_mem_unipotent_of_le (hw : Function.Injective w)
    {i j : Fin n} (hij : i ≠ j) (hi : ∀ r, w r ≤ w i) (hj : ∀ r, w j ≤ w r)
    {c : Cocharacter k (Spec[k] (GLHopf k (Fin n)))}
    (hu : dynamicUnipotent k _ (cocharOfWeights k w) ≤ dynamicParabolic k _ c)
    (hp : dynamicParabolic k _ c ≠ ⊤) {a : k} (ha : a ≠ 0) :
    ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij a) ∈ dynamicUnipotent k _ c := by
  have hr : IsRParabolic k _ (dynamicParabolic k _ c) := ⟨c, rfl⟩
  have hb := parabolic_le_of_unipotent_le_of_injective_weights hw hr hu
  obtain ⟨v, hv, hord⟩ := overgroup_of_weights hr hb
  rw [hv] at hp
  rw [← unipotentRadicalOfPoints_dynamicParabolic (glHopf_isReductive k n), hv,
    unipotentRadicalOfPoints_dynamicParabolic (glHopf_isReductive k n),
    transvection_mem_unipotent_iff v hij ha]
  by_contra! h
  exact hp ((parabolic_eq_top_iff_weights v).mpr
    (fun r s => (hord _ _ (hi r)).trans (h.trans (hord _ _ (hj s)))))

end «GL»

end AlgebraicGeometry.GroupScheme
