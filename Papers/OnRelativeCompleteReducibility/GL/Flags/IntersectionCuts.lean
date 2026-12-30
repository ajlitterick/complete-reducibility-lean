import Papers.OnRelativeCompleteReducibility.GL.Flags.PairedCoordinates

/-! # Detecting complementary cuts inside an intersection

An invariant complement to a single step for the intersection of
two parabolics can always be replaced by a step of the second flag.
This is a statement about existence. The two complements may differ.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

lemma complement_weights_strict (w v : n → ℤ) (m : ℤ)
    (hw : W ∈ steps (dynamicParabolic k _ (cocharOfWeights k w) ⊓
      dynamicParabolic k _ (cocharOfWeights k v))) (hc : IsCompl (levelGE k w m) W)
    {i j : n} (hi : w i < m) (hj : m ≤ w j) : v j < v i := by
  by_contra! hv
  have hij := ne_of_apply_ne w (hi.trans_le hj).ne
  obtain ⟨x,hx,y,hy,he⟩ := Submodule.mem_sup.mp
    (hc.sup_eq_top.ge (Submodule.mem_top (x := Pi.single i (1 : k))))
  have hyi : y i = 1 := by simpa [mem_levelGE.mp hx i hi] using congrFun he i
  have ht := hw.2.2 (ofMatrix k (Matrix.GeneralLinearGroup.transvection j i hij.symm 1))
    ⟨(transvection_mem_parabolic_iff w hij.symm one_ne_zero).mpr (hi.le.trans hj),
     (transvection_mem_parabolic_iff v hij.symm one_ne_zero).mpr hv⟩ y hy
  rw [act_matrix] at ht
  change (Matrix.transvection j i 1).mulVec y ∈ W at ht
  replace ht := W.sub_mem ht hy
  rw [Matrix.transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec_eq,
    one_mul, add_sub_cancel_left, hyi, one_smul] at ht
  have h := Submodule.disjoint_def.mp hc.disjoint _ ((single_mem_level_iff w m j).mpr hj) ht
  simpa using congrFun h j

omit [DecidableEq n] in
private lemma level_of_separation (w v : n → ℤ) (m : ℤ) (ht : levelGE k w m ≠ ⊤)
    (h : ∀ i j, w i < m → m ≤ w j → v j < v i) :
    ∃ l, levelGE k (-w) (1-m) = levelGE k v l := by
  classical
  let T := Finset.univ.filter fun i => w i < m
  have he (i) : i ∈ T ↔ w i < m := by simp [T]
  have hn : T.Nonempty := by
    by_contra h'
    apply ht
    exact top_unique fun x _ i hi => (h' ⟨i,(he i).mpr hi⟩).elim
  obtain ⟨i,hi,hmin⟩ := T.exists_min_image v hn
  refine ⟨v i,?_⟩
  ext x
  rw [mem_levelGE,mem_levelGE]
  simp only [Pi.neg_apply]
  refine ⟨fun hx j hj => hx j ?_,fun hx j hj => hx j (h i j ((he i).mp hi) (by omega))⟩
  have hle : m ≤ w j := le_of_not_gt fun hl => hj.not_ge (hmin j ((he j).mpr hl))
  omega

lemma complement_weights (w v : n → ℤ) {m : ℤ}
    (hb : levelGE k w m ≠ ⊥) (ht : levelGE k w m ≠ ⊤)
    (hw : W ∈ steps (dynamicParabolic k _ (cocharOfWeights k w) ⊓
      dynamicParabolic k _ (cocharOfWeights k v))) (hc : IsCompl (levelGE k w m) W) :
    levelGE k (-w) (1-m) ∈ steps (dynamicParabolic k _ (cocharOfWeights k v)) := by
  have hs := level_compl (k := k) w m
  refine (steps_weights v).mpr ⟨?_,?_,level_of_separation w v m ht
    fun _ _ => complement_weights_strict w v m hw hc⟩
  · intro h
    exact ht (by simpa only [h,sup_bot_eq] using hs.sup_eq_top)
  · intro h
    exact hb (by simpa only [h,inf_top_eq] using hs.inf_eq_bot)

/-- An intersection-stable complement to a P-step exists exactly when a
Q-stable complement does. This holds separately at every cut. -/
theorem complement_inf_iff (hp : IsRParabolic k _ P) (hq : IsRParabolic k _ Q)
    (hu : U ∈ steps P) :
    (∃ W ∈ steps (P ⊓ Q), IsCompl U W) ↔ ∃ W ∈ steps Q, IsCompl U W := by
  constructor
  · rintro ⟨W,hw,hc⟩
    obtain ⟨p,w,v,he,hf⟩ := pair_coordinates hp hq
    let g := Spec.mapMulEquiv p
    have hu' := (move_mem_steps g).mpr hu
    have hw' := (move_mem_steps g).mpr hw
    have hc' := (move g).isCompl_iff.mp hc
    rw [Subgroup.map_inf _ _ _ (MulAut.conj g).injective,he,hf] at hw'
    rw [he,steps_weights] at hu'
    obtain ⟨hb,ht,m,hm⟩ := hu'
    rw [hm] at hb ht hc'
    have h := complement_weights w v hb ht hw' hc'
    have hs := level_compl (k := k) w m
    rw [← hf] at h
    rw [← hm] at hs
    obtain ⟨Z,hZ⟩ := (move g).surjective (levelGE k (-w) (1-m))
    rw [← hZ] at h hs
    exact ⟨Z,(move_mem_steps g).mp h,(move g).isCompl_iff.mpr hs⟩
  · rintro ⟨W,hw,hc⟩
    exact ⟨_,steps_anti inf_le_right hw,hc⟩

end AlgebraicGeometry.GroupScheme.«GL»
