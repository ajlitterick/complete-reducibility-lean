import Papers.OnRelativeCompleteReducibility.GL.Levis.IsolatedWeights

/-! # Two isolated weights over a field with one unit -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

variable {w : n → ℤ} {m : ℤ} {i j : n}

variable [Subsingleton kˣ]

lemma SingleWeight.fixed (hi : SingleWeight w i) {g : Pt k n}
    (hg : g ∈ dynamicLevi k _ (cocharOfWeights k w)) :
    act g (Pi.single i (1 : k)) = Pi.single i (1 : k) ∧ ∀ x, act g x i = x i := by
  obtain ⟨a,rfl⟩ := (ofMatrix k).surjective g
  rw [mem_dynamicLevi_cocharOfWeights_iff] at hg
  have hoff (j) (hj : j ≠ i) := hg i j (fun h => hj (hi j h.symm))
  have hd : a.val i i = 1 := by
    have h := congrArg (fun b : Matrix n n k => b i i) a.val_inv
    change (a.val * a.inv) i i = (1 : Matrix n n k) i i at h
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [hoff j hj,zero_mul]),Matrix.one_apply_eq] at h
    let u : kˣ := ⟨a.val i i,a.inv i i,h,(mul_comm _ _).trans h⟩
    exact congrArg Units.val (Subsingleton.elim u 1)
  constructor
  · rw [act_matrix,Matrix.mulVec_single_one]
    ext j
    change a.val j i = _
    by_cases he : j = i
    · simpa [he] using hd
    · rw [hg j i (fun h => he (hi j h)),Pi.single_eq_of_ne he]
  · intro x
    rw [act_matrix]
    change (∑ j, a.val i j * x j) = _
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
      (fun j _ hj => by rw [hoff j hj,zero_mul]),hd,one_mul]

omit [Subsingleton kˣ] in
lemma act_shear (hij : i ≠ j) (x : n → k) :
    act (ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij 1)) x =
      x + x j • Pi.single i (1 : k) := by
  rw [act_matrix]
  change (Matrix.transvection i j 1).mulVec x = _
  rw [Matrix.transvection,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.single_mulVec_eq,one_mul]

lemma SingleWeight.commute_shear (hi : SingleWeight w i) (hj : SingleWeight w j) (hij : i ≠ j)
    {g : Pt k n} (hg : g ∈ dynamicLevi k _ (cocharOfWeights k w)) :
    Commute g (ofMatrix k (Matrix.GeneralLinearGroup.transvection i j hij 1)) := by
  apply act.injective
  ext x : 1
  rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,
    act_shear,act_shear,map_add,map_smul,(hi.fixed hg).1,(hj.fixed hg).2]

theorem alternate_complement (hi : SingleWeight w i) (hj : SingleWeight w j)
    (hl : w i < m) (hu : m ≤ w j) :
    ∃ W, Stable (dynamicLevi k _ (cocharOfWeights k w)) {W} ∧
      IsCompl (levelGE k w m) W ∧ W ≠ levelGE k (-w) (1-m) := by
  have hji := ne_of_apply_ne w (hl.trans_le hu).ne'
  let t := ofMatrix k (Matrix.GeneralLinearGroup.transvection j i hji 1)
  let U := levelGE k w m
  let D := levelGE k (-w) (1-m)
  have hh : Pi.single j (1 : k) ∈ U := (single_mem_level_iff _ _ _).mpr hu
  have hy : Pi.single i (1 : k) ∈ D := (single_mem_level_iff _ _ _).mpr
    (by simp only [Pi.neg_apply]; omega)
  have hd : IsCompl U D := level_compl _ _
  have hb : U ≠ ⊥ := by
    intro h
    rw [h] at hh
    simpa using congrFun (show (Pi.single j (1 : k) : n → k) = 0 from hh) j
  have ht : U ≠ ⊤ := fun h =>
    hl.not_ge ((single_mem_level_iff (k := k) w m i).mp (by change _ ∈ U; rw [h]; trivial))
  have hs : U ∈ steps (dynamicParabolic k _ (cocharOfWeights k w)) :=
    (steps_weights w).mpr ⟨hb,ht,m,rfl⟩
  have htu : move t U = U := (mem_steps_iff.mp hs).2.2 _
    ((transvection_mem_parabolic_iff _ _ one_ne_zero).mpr (hl.le.trans hu))
  have hlv : Stable (dynamicLevi k _ (cocharOfWeights k w)) {D} := by
    rw [← dynamicParabolic_inter_neg,neg_cocharOfWeights]
    exact stable_of_step (steps_anti inf_le_right ((steps_weights _).mpr
      ⟨fun h => ht (by simpa only [h,sup_bot_eq] using hd.sup_eq_top),
       fun h => hb (by simpa only [h,inf_top_eq] using hd.inf_eq_bot),_,rfl⟩))
  refine ⟨move t D,stable_one_iff.mpr ?_,?_,?_⟩
  · intro g hg
    have he : g * t = t * g := hj.commute_shear hi _ hg
    rw [← move_mul,he,move_mul,stable_one_iff.mp hlv g hg]
  · simpa only [htu] using (move t).isCompl_iff.mp hd
  · intro he
    have ht : act t (Pi.single i (1 : k)) ∈ move t D := Submodule.mem_map_of_mem hy
    rw [he] at ht
    unfold t at ht
    rw [act_shear,Pi.single_eq_same,one_smul] at ht
    have heq := Submodule.disjoint_def.mp hd.disjoint _ hh ((D.add_mem_iff_right hy).mp ht)
    simpa using congrFun heq j

end AlgebraicGeometry.GroupScheme.«GL»
