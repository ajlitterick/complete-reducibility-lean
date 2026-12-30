import Papers.OnRelativeCompleteReducibility.GL.GroundField.ScalarPoints

/-! # Scalar extension of GL cocharacters and weight flags -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics Submodule

variable {F : Type u} (k : Type u) [Field F] [Field k] [Algebra F k]
  {n : Type} [Fintype n] [DecidableEq n]

/-- Translation of the base-changed cocharacter to the usual GL coordinates. -/
noncomputable abbrev extendChar (c : Cocharacter F (Spec[F] (GLHopf F n))) :
    Cocharacter k (Spec[k] (GLHopf k n)) :=
  cocharPush (fromScalar F k n) (cocharExt k c)

lemma extendChar_conj (c : Cocharacter F (Spec[F] (GLHopf F n))) (g : Pt F n) :
    extendChar k (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ g) c) =
      Cocharacter.conj k ((baseSpecIsoUnit k).inv ≫ extendPoint k g) (extendChar k c) := by
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := F) (S := GLHopf F n) (T := F)).surjective g
  rw [extendChar,cocharExt_conj,cocharPush_conj_point, affinePoints_apply, extendPoint_apply]

lemma extendChar_weights (F : Type u) [Field F] [Algebra F k] (w : n → ℤ) :
    extendChar k (cocharOfWeights F w) = cocharOfWeights k w := by
  apply eq_of_cocharAlg_eq
  apply glHopf_algHom_ext
  intro i j
  rw [extendChar,cocharAlg_cocharPush,fromScalar_glX,cocharAlg_cocharExt_one_tmul,
    cocharAlg_cocharOfWeights,cocharAlg_cocharOfWeights]
  change laurentMap F (Algebra.ofId F k) (GLHopf.cocharBialgHom F w (glX F n i j)) =
    GLHopf.cocharBialgHom k w (glX k n i j)
  rw [GLHopf.cocharBialgHom_glX,GLHopf.cocharBialgHom_glX]
  split
  · change laurentMap F (Algebra.ofId F k) (AddMonoidAlgebra.single (w i) (1 : F)) = _
    rw [laurentMap,AddMonoidAlgebra.mapAlgHom_single,map_one]
    rfl
  · exact map_zero _

omit [Fintype n] in
lemma extendVec_single (i : n) : extendVec k (Pi.single i (1 : F)) = Pi.single i 1 := by
  ext j
  simp [extendVec_apply,Pi.single_apply,apply_ite (algebraMap F k)]

lemma extendSpace_levelGE (F : Type u) [Field F] [Algebra F k] (w : n → ℤ) (m : ℤ) :
    extendSpace k (levelGE F w m) = levelGE k w m := by
  refine le_antisymm ((extendSpace_le k).mpr ?_) ?_
  · intro v hv i hi
    rw [extendVec_apply,mem_levelGE.mp hv i hi,map_zero]
  · intro v hv
    have he : ∑ i, v i • Pi.single i (1 : k) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← he]
    apply sum_mem
    intro i _
    by_cases h : w i < m
    · rw [mem_levelGE.mp hv i h,zero_smul]
      exact zero_mem _
    refine smul_mem _ _ ?_
    rw [← extendVec_single (F := F) k]
    apply extendVec_mem
    intro j hj
    exact Pi.single_eq_of_ne (show j ≠ i from fun hh => h (hh ▸ hj)) _

lemma extendSpace_steps_weights (F : Type u) [Field F] [Algebra F k] (w : n → ℤ) :
    extendSpace k '' steps (dynamicParabolic F _ (cocharOfWeights F w)) =
      steps (dynamicParabolic k _ (cocharOfWeights k w)) := by
  ext U
  rw [steps_weights]
  constructor
  · rintro ⟨W,hw,rfl⟩
    obtain ⟨hb,ht,m,he⟩ := (steps_weights w).mp hw
    refine ⟨?_,?_,m,by rw [he,extendSpace_levelGE]⟩
    · rw [← extendSpace_bot (F := F) k]
      exact fun he => hb (extendSpace_injective k he)
    · rw [← extendSpace_top (F := F) k]
      exact fun he => ht (extendSpace_injective k he)
  · rintro ⟨hb,ht,m,rfl⟩
    refine ⟨_,(steps_weights w).mpr ⟨?_,?_,m,rfl⟩, extendSpace_levelGE k F w m⟩
    · intro he
      apply hb
      rw [← extendSpace_levelGE k F,he,extendSpace_bot]
    · intro he
      apply ht
      rw [← extendSpace_levelGE k F,he,extendSpace_top]

lemma steps_conj_point (g : Pt F n) (c : Cocharacter F (Spec[F] (GLHopf F n))) :
    steps (dynamicParabolic F _ (Cocharacter.conj F ((baseSpecIsoUnit F).inv ≫ g) c)) =
      move g '' steps (dynamicParabolic F _ c) := by
  obtain ⟨p,rfl⟩ := (Spec.mapMulEquiv (R := F) (S := GLHopf F n) (T := F)).surjective g
  change steps (dynamicParabolic F _ (cocharConj p c)) = _
  rw [← parabolic_conj]
  ext U
  obtain ⟨V,rfl⟩ := (move (Spec.mapMulEquiv p)).surjective U
  exact (move_mem_steps _).trans (move _).injective.mem_set_image.symm

/-- The invariant-subspace flag commutes with extension of arbitrary
fields, including extension from the two-element field. -/
theorem steps_extendChar (c : Cocharacter F (Spec[F] (GLHopf F n))) :
    steps (dynamicParabolic k _ (extendChar k c)) =
      extendSpace k '' steps (dynamicParabolic F _ c) := by
  obtain ⟨g,w,rfl⟩ := exists_conj_cocharOfWeights F c
  rw [extendChar_conj, extendChar_weights,steps_conj_point,steps_conj_point,
    ← extendSpace_steps_weights k F, Set.image_image,Set.image_image]
  simp only [move_extendPoint]

end AlgebraicGeometry.GroupScheme.«GL»
