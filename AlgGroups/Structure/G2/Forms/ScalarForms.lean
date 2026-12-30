import AlgGroups.Structure.G2.Forms.Basic
import AlgGroups.LinearAlgebra.Coefficients

/-! # Scalar extension of the two annihilators for the split forms -/

open AlgebraicGeometry.GroupScheme.«GL» Submodule

namespace SplitG2

variable {F k : Type*} [Field F] [Field k] [Algebra F k]
  {U W : Space F} {x y z : V k}

variable (k) in
lemma q_extend (u : V F) : q (extendVec k u) = algebraMap F k (q u) := by
  simp only [q,extendVec_apply,map_add,map_mul,map_pow]

variable (k) in
lemma B_extend (u v : V F) :
    B (extendVec k u) (extendVec k v) = algebraMap F k (B u v) := by
  rw [polar,← map_add,q_extend,q_extend,q_extend,polar,map_sub,map_sub]

variable (k) in
lemma f_extend (u v w : V F) :
    f (extendVec k u) (extendVec k v) (extendVec k w) = algebraMap F k (f u v w) := by
  simp only [f,volume,extendVec_apply,map_add,map_sub,map_mul]

def polarRight (u : V F) : V F →ₗ[F] F where
  toFun := B u
  map_add' := B_add u
  map_smul' a x := B_smul u x a

def contraction (u w : V F) : V F →ₗ[F] F where
  toFun x := f u x w
  map_add' x y := f_add u x y w
  map_smul' a x := f_smul u x w a

lemma B_component (l : k →ₗ[F] F) (u : V F) (v : V k) :
    l (B (extendVec k u) v) = B u (l ∘ v) :=
  component_apply l (polarRight u) (polarRight (extendVec k u)) (B_extend k u) v

lemma f_component (l : k →ₗ[F] F) (u w : V F) (v : V k) :
    l (f (extendVec k u) v (extendVec k w)) = f u (l ∘ v) w :=
  component_apply l (contraction u w) (contraction (extendVec k u) (extendVec k w))
    (fun v => f_extend k u v w) v

variable (k) in
/-- Perpendicular subspaces commute with arbitrary extension, even
when the polar form is degenerate. -/
theorem extend_perp (U : Space F) :
    extendSpace k (perp U) = perp (extendSpace k U) := by
  refine le_antisymm ((extendSpace_le k).mpr ?_) ?_
  · intro v hv x hx
    rw [B_comm]
    have h : extendSpace k U ≤ perp (span k {extendVec k v}) := by
      rw [extendSpace_le]
      intro u hu y hy
      obtain ⟨a,rfl⟩ := mem_span_singleton.mp hy
      rw [B_comm, B_smul, B_extend,hv u hu,map_zero,mul_zero]
    exact h hx _ (mem_span_singleton_self _)
  · intro y hy
    rw [mem_extendSpace_iff]
    intro l u hu
    rw [← B_component,hy _ (extendVec_mem k hu),map_zero]

lemma f_zero_right (a b : V k) (h : ∀ w : V F, f a b (extendVec k w) = 0) (z : V k) :
    f a b z = 0 := by
  rw [f_cycle]
  refine scalar_induction F (p := fun z => f b z a = 0) z ?_ ?_ ?_
  · intro w
    rw [← f_cycle, h w]
  · intro x y hx hy
    rw [f_add,hx,hy,add_zero]
  · intro r x hx
    rw [f_smul,hx,mul_zero]

variable (k) in
/-- The common radical of the family of contractions is compatible
with scalar extension, in all dimensions of U. -/
theorem extend_delta (U : Space F) :
    extendSpace k (delta U) = delta (extendSpace k U) := by
  refine le_antisymm ((extendSpace_le k).mpr ?_) ?_
  · intro v hv x hx z
    rw [f_cycle,f_cycle]
    induction hx using span_induction with
    | mem x hx =>
      obtain ⟨u,hu,rfl⟩ := hx
      rw [f_cycle]
      exact f_zero_right (F := F) _ _ (fun w => by rw [f_extend,hv u hu w,map_zero]) z
    | zero => simp [f,volume]
    | add x y _ _ hx hy => rw [f_add,hx,hy,add_zero]
    | smul r x _ hx => rw [f_smul,hx,mul_zero]
  · intro y hy
    rw [mem_extendSpace_iff]
    intro l u hu w
    rw [← f_component,hy _ (extendVec_mem k hu),map_zero]

end SplitG2
