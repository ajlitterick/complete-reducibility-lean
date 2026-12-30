import Papers.OnRelativeCompleteReducibility.GL.Levis.UniqueLevi

/-! # Transport the uniqueness test back from weight coordinates -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open FlagParabolics

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]
  {F D : Set (Submodule k (n → k))} {U W : Submodule k (n → k)}
  {H P Q : Subgroup (Pt k n)}

lemma stable_one_map_iff (g : Pt k n) :
    Stable (H.map (MulAut.conj g).toMonoidHom) {move g U} ↔ Stable H {U} := by
  rw [stable_one_iff,stable_one_iff]
  have he (x : Pt k n) : move (MulAut.conj g x) (move g U) = move g (move x U) := by
    rw [← move_mul,MulAut.conj_apply,inv_mul_cancel_right,move_mul]
  constructor
  · intro h x hx
    apply (move g).injective
    rw [← he]
    exact h _ ⟨x,hx,rfl⟩
  · rintro h _ ⟨x,hx,rfl⟩
    rw [MulEquiv.coe_toMonoidHom,he,h x hx]

lemma unique_cuts_map_iff (g : Pt k n) :
    (∀ U ∈ steps (P.map (MulAut.conj g).toMonoidHom),
      ∃! W, Stable (H.map (MulAut.conj g).toMonoidHom) {W} ∧ IsCompl U W) ↔
      ∀ U ∈ steps P, ∃! W, Stable H {W} ∧ IsCompl U W := by
  have dir (g : Pt k n) (P H : Subgroup (Pt k n))
      (h : ∀ U ∈ steps P, ∃! W, Stable H {W} ∧ IsCompl U W) :
      ∀ U ∈ steps (P.map (MulAut.conj g).toMonoidHom),
        ∃! W, Stable (H.map (MulAut.conj g).toMonoidHom) {W} ∧ IsCompl U W := by
    intro U hu
    obtain ⟨V,rfl⟩ := (move g).surjective U
    obtain ⟨W,⟨hw,hc⟩,he⟩ := h V ((move_mem_steps g).mp hu)
    refine ⟨_,⟨(stable_one_map_iff g).mpr hw,(move g).isCompl_iff.mp hc⟩,?_⟩
    intro Y hy
    obtain ⟨X,rfl⟩ := (move g).surjective Y
    exact congrArg (move g) (he X ⟨(stable_one_map_iff g).mp hy.1,(move g).isCompl_iff.mpr hy.2⟩)
  refine ⟨fun h => ?_,dir g P H⟩
  simpa only [map_conj_cancel] using dir g⁻¹ _ _ h

lemma levi_map (c : Cocharacter k (Spec[k] (GLHopf k n))) (g : WithConv (GLHopf k n →ₐ[k] k)) :
    (dynamicLevi k _ c).map (MulAut.conj (Spec.mapMulEquiv g)).toMonoidHom =
      dynamicLevi k _ (cocharConj g c) := by
  rw [← dynamicParabolic_inter_neg, ← dynamicParabolic_inter_neg,
    Subgroup.map_inf _ _ _ (MulAut.conj _).injective,
    parabolic_conj,parabolic_conj,cocharConj_neg]

theorem unique_levi_opposite_conj_iff (c : Cocharacter k (Spec[k] (GLHopf k n)))
    {g : WithConv (GLHopf k n →ₐ[k] k)} {w : n → ℤ} (he : cocharConj g c = cocharOfWeights k w) :
    (∃! D, IsStepFlag D ∧ Opposite (steps (dynamicParabolic k _ c)) D ∧
      D ⊆ steps (dynamicLevi k _ c)) ↔
    Nontrivial kˣ ∨ {i | SingleWeight w i}.Subsingleton := by
  rw [unique_opposite_iff_unique_cuts (isStepFlag_steps ⟨c,rfl⟩)
      (steps_anti (dynamicLevi_le_dynamicParabolic _ _ _)),
    ← unique_cuts_map_iff (Spec.mapMulEquiv g),parabolic_conj,levi_map,he,
    ← unique_levi_opposite_iff k w,unique_opposite_iff_unique_cuts (flag_weights w)
      (steps_anti (dynamicLevi_le_dynamicParabolic _ _ _))]

end AlgebraicGeometry.GroupScheme.«GL»
