import AlgGroups.LinearAlgebra.ScalarSpaces

/-! # Testing subspace extension by F-linear functionals on coefficients -/

namespace AlgebraicGeometry.GroupScheme.«GL»

open Module Submodule

variable {F : Type*} {k : Type*} [Field F] [Field k] [Algebra F k] {n : Type*}
  {U W : Submodule F (n → F)} {x : n → F} {D : Submodule k (n → k)}
  {v : n → k}

lemma component_extendVec (l : k →ₗ[F] F) (x : n → F) :
    l ∘ extendVec k x = l 1 • x := by
  ext i
  change l (algebraMap F k (x i)) = l 1 * x i
  simpa only [one_mul,Algebra.algebraMap_self,RingHom.id_apply] using
    l.map_mul_algebraMap 1 (x i)

lemma component_mem (h : v ∈ extendSpace k U) (l : k →ₗ[F] F) : l ∘ v ∈ U := by
  induction h using span_induction generalizing l with
  | mem x hx =>
    obtain ⟨y,hy,rfl⟩ := hx
    rw [component_extendVec]
    exact U.smul_mem _ hy
  | zero => simp
  | add x y _ _ hx hy =>
    have he : l ∘ (x+y) = l ∘ x + l ∘ y := by ext; simp
    rw [he]
    exact U.add_mem (hx l) (hy l)
  | smul a x _ hx => exact hx (l.comp (LinearMap.mulLeft F a))

variable [Fintype n]

/-- A finite set of coordinates only uses a finite part of a basis of k/F.
In particular no finiteness or separability condition is needed on k/F. -/
theorem mem_extendSpace_iff :
    v ∈ extendSpace k U ↔ ∀ l : k →ₗ[F] F, l ∘ v ∈ U := by
  classical
  refine ⟨component_mem, fun h => ?_⟩
  let b := Basis.ofVectorSpace F k
  let s := Finset.univ.biUnion fun i => (b.repr (v i)).support
  have he : ∑ j ∈ s, b j • extendVec k (b.coord j ∘ v) = v := by
    ext i
    have hs : (b.repr (v i)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun i => (b.repr (v i)).support) (Finset.mem_univ i)
    have hh := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply,Finsupp.sum_of_support_subset _ hs _ (by simp)] at hh
    rw [Finset.sum_apply,← hh]
    exact Finset.sum_congr rfl fun j _ => (mul_comm _ _).trans (Algebra.smul_def _ _).symm
  rw [← he]
  exact sum_mem fun j _ => smul_mem _ _ (extendVec_mem k (h (b.coord j)))

lemma scalar_induction (F : Type*) [Field F] [Algebra F k] {p : (n → k) → Prop}
    (v : n → k) (base : ∀ x : n → F, p (extendVec k x))
    (add : ∀ x y, p x → p y → p (x+y))
    (smul : ∀ (a : k) x, p x → p (a • x)) : p v := by
  have hv : v ∈ extendSpace k (⊤ : Submodule F (n → F)) := by rw [extendSpace_top]; exact mem_top
  induction hv using span_induction with
  | mem x hx => obtain ⟨y,_,rfl⟩ := hx; exact base y
  | zero => simpa using base 0
  | add x y _ _ hx hy => exact add x y hx hy
  | smul a x _ hx => exact smul a x hx

/-- Extract a coefficient through any compatible pair of linear forms. -/
theorem component_apply (l : k →ₗ[F] F) (a : (n → F) →ₗ[F] F) (b : (n → k) →ₗ[k] k)
    (h : ∀ v, b (extendVec k v) = algebraMap F k (a v)) (v : n → k) :
    l (b v) = a (l ∘ v) := by
  suffices ∀ m : k →ₗ[F] F, m (b v) = a (m ∘ v) from this l
  refine scalar_induction F (p := fun z => ∀ m : k →ₗ[F] F, m (b z) = a (m ∘ z)) v ?_ ?_ ?_
  · intro x m
    rw [component_extendVec,map_smul,h]
    simpa only [one_mul,Algebra.algebraMap_self,RingHom.id_apply,smul_eq_mul] using
      m.map_mul_algebraMap 1 (a x)
  · intro x y hx hy m
    have he : m ∘ (x+y) = m ∘ x + m ∘ y := by ext; simp
    rw [he,map_add,map_add,map_add,hx,hy]
  · intro r x hx m
    rw [map_smul]
    exact hx (m.comp (LinearMap.mulLeft F r))

end AlgebraicGeometry.GroupScheme.«GL»
