import Papers.OnRelativeCompleteReducibility.ClosedOrbits.Tuples.MatrixTuple
import AlgGroups.LinearAlgebra.FiniteAdjoin

/-! # Existence and size of generic tuples -/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace MatrixTuple

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {n : ℕ} {I : Type*} {R : Type*} [CommSemiring R] [Algebra R k]
  {f : GLHopf k (Fin n) →ₐc[k] A}
  {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {v : I → Points (Spec[k] A) (baseSpec k)}

theorem finrank_le_sq (S : Subalgebra k (Matrix (Fin n) (Fin n) k)) :
    Module.finrank k S ≤ n ^ 2 := by
  have hle := Algebra.finrank_subalgebra_le S
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one, ← sq] at hle
  exact hle

/-- Pick distinct elements from H, with length at most the dimension
of the generated algebra minus one. No reductivity, closedness or
algebraic closure assumption enters this choice. -/
theorem exists_genericFor (f : GLHopf k (Fin n) →ₐc[k] A)
    (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ (m : ℕ) (v : Fin m → Points (Spec[k] A) (baseSpec k)), Function.Injective v ∧
      (∀ i, v i ∈ H) ∧ m ≤ Module.finrank k (generated k f (H : Set _)) - 1 ∧
      m ≤ n ^ 2 - 1 ∧ GenericFor k f H v := by
  let a : H → Matrix (Fin n) (Fin n) k := fun x => matrix f x
  have ha : Set.range a = matrix f '' (H : Set _) := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => ⟨y, y.property, hy⟩, fun ⟨y, hy, he⟩ => ⟨⟨y, hy⟩, he⟩⟩
  obtain ⟨m, t, ht, hm, he⟩ := Algebra.exists_subfamily_adjoin_eq k a
  rw [ha] at hm he
  let v : Fin m → Points (Spec[k] A) (baseSpec k) := fun i => t i
  refine ⟨m, v, Subtype.val_injective.comp ht, fun i => (t i).property, hm, ?_, ?_⟩
  · exact hm.trans (Nat.sub_le_sub_right (finrank_le_sq _) 1)
  · unfold GenericFor generated
    rw [← Set.range_comp]
    exact he

end MatrixTuple

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {I : Type*} {H : Subgroup (Points (Spec[k] A) (baseSpec k))}
  {v : I → Points (Spec[k] A) (baseSpec k)}

/-- Generic for H via some closed immersion into GL, as in
Definition 5.3(ii). The entries need not themselves belong to H. -/
def IsGenericTuple (k A : Type u) [Field k] [CommRing A] [HopfAlgebra k A]
    (H : Subgroup (Points (Spec[k] A) (baseSpec k)))
    (v : I → Points (Spec[k] A) (baseSpec k)) : Prop :=
  ∃ (n : ℕ) (f : GLHopf k (Fin n) →ₐc[k] A), Function.Surjective f ∧ MatrixTuple.GenericFor k f H v

theorem exists_genericTuple [Algebra.FiniteType k A] (H : Subgroup (Points (Spec[k] A) (baseSpec k))) :
    ∃ (m : ℕ) (v : Fin m → Points (Spec[k] A) (baseSpec k)), Function.Injective v ∧
      (∀ i, v i ∈ H) ∧ IsGenericTuple k A H v := by
  obtain ⟨n, f, hf⟩ := exists_surjective_glHopf (k := k) A
  obtain ⟨m, v, hv, hh, -, -, he⟩ := MatrixTuple.exists_genericFor f H
  exact ⟨m, v, hv, hh, n, f, hf, he⟩

theorem IsGenericTuple.same_parabolics (hv : IsGenericTuple k A H v)
    (c : Cocharacter k (Spec[k] A)) :
    tupleSubgroup v ≤ dynamicParabolic k A c ↔ H ≤ dynamicParabolic k A c := by
  obtain ⟨n, f, hf, h⟩ := hv
  exact h.same_parabolics hf c

end AlgebraicGeometry.GroupScheme
