import Papers.OnRelativeCompleteReducibility.GL.Levis.StableCuts

/-! # The obstruction to uniqueness of invariant complements in a Levi -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

variable {w : n → ℤ} {m : ℤ} {i j : n}

/-- The weight space at i is one-dimensional. -/
def SingleWeight (w : n → ℤ) (i : n) : Prop :=
  ∀ j, w j = w i → j = i

lemma Stable.coordinate_of_shear (hs : Stable H {W}) (hij : i ≠ j)
    (hg : ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij 1) ∈ H)
    {x : n → k} (hx : x ∈ W) (hj : x j ≠ 0) : Pi.single i (1 : k) ∈ W := by
  have ht := hs W rfl _ hg x hx
  rw [act_matrix] at ht
  change (Matrix.transvection i j 1).mulVec x ∈ W at ht
  replace ht := W.sub_mem ht hx
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.single_mulVec_eq, one_mul, add_sub_cancel_left] at ht
  simpa only [inv_smul_smul₀ hj] using W.smul_mem (x j)⁻¹ ht

lemma singleWeight_of_missing (hs : Stable (dynamicLevi k _ (cocharOfWeights k w)) {W})
    {x : n → k} (hx : x ∈ W) (hi : x i ≠ 0) (hn : Pi.single i (1 : k) ∉ W) :
    SingleWeight w i := by
  intro j he
  by_contra hj
  change j ≠ i at hj
  have ht := hs.coordinate_of_shear hj ((transvection_mem_levi_iff w hj one_ne_zero).mpr he) hx hi
  exact hn (hs.coordinate_of_shear hj.symm
    ((transvection_mem_levi_iff w hj.symm one_ne_zero).mpr he.symm) ht (by simp))

lemma units_subsingleton_of_missing
    (hs : Stable (dynamicLevi k _ (cocharOfWeights k w)) {W})
    {x : n → k} (hx : x ∈ W) (hi : x i ≠ 0) (hn : Pi.single i (1 : k) ∉ W) :
    Subsingleton kˣ := by
  have h (a : kˣ) : a = 1 := by
    by_contra ha
    let t (j : n) := if j = i then a else 1
    let g := Matrix.GeneralLinearGroup.diagonal t
    have hg : g.val = Matrix.diagonal (fun j => (t j : k)) := rfl
    have hm : ofMatrix k g ∈ dynamicLevi k _ (cocharOfWeights k w) := by
      rw [mem_dynamicLevi_cocharOfWeights_iff,hg]
      exact fun u v h => Matrix.diagonal_apply_ne _ (ne_of_apply_ne w h)
    have ht := W.sub_mem (hs W rfl _ hm x hx) hx
    let c := ((a : k) - 1) * x i
    have hc : c ≠ 0 := mul_ne_zero (sub_ne_zero.mpr fun h => ha (Units.ext h)) hi
    have he : act (ofMatrix k g) x - x = c • Pi.single i (1 : k) := by
      ext j
      by_cases hji : j = i
      · subst j
        simp [act_matrix,hg,Matrix.mulVec_diagonal,t,c,sub_mul]
      · simp [act_matrix,hg,Matrix.mulVec_diagonal,t,hji]
    rw [he] at ht
    exact hn (by simpa only [inv_smul_smul₀ hc] using W.smul_mem c⁻¹ ht)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

/-- Any nonstandard stable complement requires a singleton weight on
each side of the cut, and the field must have just one unit. -/
theorem exceptional_cut (hs : Stable (dynamicLevi k _ (cocharOfWeights k w)) {W})
    (hc : IsCompl (levelGE k w m) W) (hne : W ≠ levelGE k (-w) (1-m)) :
    Subsingleton kˣ ∧ ∃ i j, SingleWeight w i ∧ SingleWeight w j ∧ w i < m ∧ m ≤ w j := by
  have hd := level_compl (k := k) w m
  have h1 := mt (le_iff_eq_of_codisjoint_of_disjoint hc.symm.codisjoint hd.disjoint).mp hne
  have h2 := mt (le_iff_eq_of_codisjoint_of_disjoint hd.symm.codisjoint hc.disjoint).mp hne.symm
  rw [level_le_iff] at h2
  push Not at h2
  obtain ⟨i,hi,hni⟩ := h2
  simp only [Pi.neg_apply] at hi
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp
    (hc.sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : k))))
  have hyi : y i ≠ 0 := by
    have h : y i = 1 := by simpa [mem_levelGE.mp hx i (by omega)] using congrFun he i
    exact h.symm ▸ one_ne_zero
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp h1
  change z ∉ levelGE k (-w) (1-m) at hz'
  rw [mem_levelGE] at hz'
  push Not at hz'
  obtain ⟨j,hj,hzj⟩ := hz'
  simp only [Pi.neg_apply] at hj
  have hnj : Pi.single j (1 : k) ∉ W := by
    intro he
    have hz := Submodule.disjoint_def.mp hc.disjoint _
      ((single_mem_level_iff _ _ _).mpr (by omega)) he
    simpa using congrFun hz j
  exact ⟨units_subsingleton_of_missing hs hy hyi hni,i,j,
    singleWeight_of_missing hs hy hyi hni,singleWeight_of_missing hs hz hzj hnj,by omega,by omega⟩

end AlgebraicGeometry.GroupScheme.«GL»
