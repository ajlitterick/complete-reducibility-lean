import Papers.OnRelativeCompleteReducibility.G2.Roots.TorusWords

/-! # Generation of the split form stabiliser over an arbitrary field -/

open Matrix

namespace SplitG2

variable {k : Type*} [Field k] {S : Subgroup (Transform k)} {x y : V k} {g : Transform k}

lemma ContainsRoots.up_mem (h : ContainsRoots S) (t : k) : up t ∈ S :=
  (h.both .longC t).1

lemma ContainsRoots.of_endPair (h : ContainsRoots S) (hg : EndPair g) : g ∈ S := by
  obtain ⟨a,b,c,he⟩ := hg.eliminate
  have hp := (preserves_up c).mul ((preserves_down b).mul
    ((preserves_up a).mul hg.toPreserves))
  obtain ⟨s,t,ht⟩ := torus_of_axes hp he
  rw [← S.mul_mem_cancel_left (h.up_mem a),← S.mul_mem_cancel_left (h.down b),
    ← S.mul_mem_cancel_left (h.up_mem c),ht]
  exact h.scale_mem s t

/-- Any subgroup containing the twelve root subgroups contains
the entire stabiliser of the two forms, even in small characteristic. -/
theorem ContainsRoots.mem (h : ContainsRoots S) (hg : Preserves g) : g ∈ S := by
  have hx : q (g (axis k 0)) = 0 := by rw [hg.quad]; simp [q]
  have hy : q (g (axis k 6)) = 0 := by rw [hg.quad]; simp [q]
  have hb : B (g (axis k 0)) (g (axis k 6)) ≠ 0 := by rw [hg.pair]; simp [B]
  obtain ⟨u,hu,hp,a,b,ha,hb,hx,hy⟩ := h.reduce_pair hx hy hb
  rw [← S.mul_mem_cancel_left hu]
  exact h.of_endPair ⟨hp.mul hg,⟨a,ha,hx⟩,⟨b,hb,hy⟩⟩

variable (k) in
def generators : Set (Transform k) :=
  {u | ∃ d neg t, u = rootOp d neg t}

theorem generation (g : Transform k) :
    g ∈ Subgroup.closure (generators k) ↔ Preserves g := by
  refine ⟨fun h => ?_,ContainsRoots.mem (S := Subgroup.closure (generators k))
    (fun d neg t => Subgroup.subset_closure ⟨d,neg,t,rfl⟩)⟩
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨d,neg,t,rfl⟩ := hx
    exact preserves_rootOp d neg t
  | one => exact preserves_refl
  | mul _ _ _ _ ha hb => exact ha.mul hb
  | inv _ _ ha => exact ha.inv

end SplitG2
