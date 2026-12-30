import AlgGroups.Structure.G2.Forms.ScalarForms

/-! # Extension and reflection of singular spaces and simultaneous isometries -/

open AlgebraicGeometry.GroupScheme.«GL» Submodule

namespace SplitG2

variable {F k : Type*} [Field F] [Field k] [Algebra F k]
  {U W : Space F} {x y z : V k}

variable (k) in
theorem singular_extend_iff :
    Singular (extendSpace k U) ↔ Singular U := by
  constructor
  · intro h
    have ht := h.tri
    rw [← extend_delta,extendSpace_le_iff] at ht
    refine ⟨fun u hu => (algebraMap F k).injective ?_,ht⟩
    rw [← q_extend,h.quad _ (extendVec_mem k hu),map_zero]
  · intro h
    have hi := extendSpace_mono k h.isotropic
    rw [extend_perp] at hi
    refine ⟨?_, by rw [← extend_delta,extendSpace_le_iff]; exact h.tri⟩
    intro x hx
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      rw [q_extend,h.quad u hu,map_zero]
    | zero => simp [q]
    | add x y hx hy hx' hy' =>
      have he := hi hy x hx
      simpa only [polar,hx',hy',sub_zero] using he
    | smul r x _ hx => rw [q_smul,hx,mul_zero]

section Extension

variable {g : Transform k} {u : Transform F}

lemma pair_expand (h : ∀ v : V F, B (g x) (g (extendVec k v)) = B x (extendVec k v))
    (y : V k) : B (g x) (g y) = B x y := by
  refine scalar_induction F (p := fun y => B (g x) (g y) = B x y) y h ?_ ?_
  · intro v w hv hw
    rw [map_add,B_add,B_add,hv,hw]
  · intro a v hv
    rw [map_smul,B_smul,B_smul,hv]

lemma tri_expand (h : ∀ w : V F, f (g x) (g y) (g (extendVec k w)) = f x y (extendVec k w))
    (z : V k) : f (g x) (g y) (g z) = f x y z := by
  rw [f_cycle,f_cycle x]
  refine scalar_induction F (p := fun z => f (g y) (g z) (g x) = f y z x) z ?_ ?_ ?_
  · intro w
    rw [← f_cycle,← f_cycle x,h w]
  · intro v w hv hw
    rw [map_add,f_add,f_add,hv,hw]
  · intro a v hv
    rw [map_smul,f_smul,f_smul,hv]

/-- The equations can be verified on ground-field vectors even if
the field is finite. Polarisation supplies the cross terms in q. -/
theorem preserves_of_vectors
    (hq : ∀ v : V F, q (g (extendVec k v)) = q (extendVec k v))
    (hf : ∀ v w z : V F, f (g (extendVec k v)) (g (extendVec k w)) (g (extendVec k z)) =
      f (extendVec k v) (extendVec k w) (extendVec k z)) : Preserves g := by
  have hb (x y : V k) : B (g x) (g y) = B x y := by
    apply pair_expand (F := F)
    intro v
    rw [B_comm,B_comm x]
    apply pair_expand (F := F)
    intro w
    rw [polar,← map_add, ← map_add, hq,hq,hq,polar,map_add]
  constructor
  · intro x
    refine scalar_induction F (p := fun y => q (g y) = q y) x hq ?_ ?_
    · intro v w hv hw
      have he := hb v w
      rw [polar,polar,hv,hw,← map_add] at he
      exact sub_left_injective (sub_left_injective he)
    · intro a v hv
      rw [map_smul,q_smul,q_smul,hv]
  · intro x y z
    apply tri_expand (F := F)
    intro w
    rw [f_cycle,f_cycle x]
    apply tri_expand (F := F)
    intro v
    rw [f_cycle,f_cycle y]
    apply tri_expand (F := F)
    exact hf w v

theorem preserves_extend_iff (he : ∀ x, g (extendVec k x) = extendVec k (u x)) :
    Preserves g ↔ Preserves u := by
  constructor
  · intro h
    constructor
    · intro v
      apply (algebraMap F k).injective
      rw [← q_extend, ← q_extend, ← he,h.quad]
    · intro v w z
      apply (algebraMap F k).injective
      rw [← f_extend,← f_extend,← he,← he,← he,h.tri]
  · intro h
    refine preserves_of_vectors (F := F) ?_ ?_
    · intro v
      rw [he,q_extend,q_extend,h.quad]
    · intro v w z
      rw [he,he,he,f_extend,f_extend,h.tri]

end Extension

end SplitG2
