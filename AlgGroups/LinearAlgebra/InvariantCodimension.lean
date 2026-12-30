import AlgGroups.LinearAlgebra.FiniteAdjoin
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # The codimension of the condition of preserving a subspace -/

open Module

namespace AlgebraicGeometry.GroupScheme

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- The obstruction to preserving W, as a map out of W. -/
noncomputable def subspaceObstruction (W : Submodule k V) :
    End k V →ₗ[k] (W →ₗ[k] (V ⧸ W)) where
  toFun f := W.mkQ.comp (f.comp W.subtype)
  map_add' f g := by ext x; simp
  map_smul' a f := by ext x; simp

theorem subspaceObstruction_surjective (W : Submodule k V) :
    Function.Surjective (subspaceObstruction W) := by
  obtain ⟨l,hl⟩ := W.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr W.subtype_injective)
  obtain ⟨r,hr⟩ := W.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr W.mkQ_surjective)
  intro f
  refine ⟨r.comp (f.comp l),?_⟩
  ext x
  change W.mkQ (r (f ((l.comp W.subtype) x))) = f x
  rw [hl]
  exact LinearMap.congr_fun hr (f x)

theorem mem_ker_subspaceObstruction (W : Submodule k V) (f : End k V) :
    f ∈ LinearMap.ker (subspaceObstruction W) ↔ ∀ x ∈ W, f x ∈ W := by
  rw [LinearMap.mem_ker,LinearMap.ext_iff]
  simp only [subspaceObstruction,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,
    Submodule.subtype_apply,LinearMap.zero_apply,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact ⟨fun h x hx => h ⟨x,hx⟩,fun h x => h _ x.property⟩

theorem finrank_subspaceObstruction [FiniteDimensional k V] (W : Submodule k V) :
    finrank k W * finrank k (V ⧸ W) + finrank k (LinearMap.ker (subspaceObstruction W)) =
      finrank k V ^ 2 := by
  have h := (subspaceObstruction W).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (subspaceObstruction_surjective W),finrank_top,
    finrank_linearMap,finrank_linearMap,← sq] at h
  exact h

theorem codim_mul_of_nontrivial [FiniteDimensional k V] (W : Submodule k V)
    (hb : W ≠ ⊥) (ht : W ≠ ⊤) :
    finrank k V ≤ finrank k W * finrank k (V ⧸ W) + 1 := by
  have hw : 0 < finrank k W := by
    simpa using Submodule.finrank_lt_finrank_of_lt (bot_lt_iff_ne_bot.mpr hb)
  have he := W.finrank_quotient_add_finrank
  have hv := Submodule.finrank_lt ht
  have hy : 1 ≤ finrank k (V ⧸ W) := by omega
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hw
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hy
  change finrank k W = 1 + i at hi
  rw [hi,hj] at he ⊢
  rw [Nat.add_mul, Nat.mul_add i,one_mul,mul_one]
  omega

variable {n : ℕ}

theorem finrank_bound_preserves (B : Subalgebra k (Matrix (Fin n) (Fin n) k))
    (W : Submodule k (Fin n → k)) (h : ∀ M ∈ B, ∀ x ∈ W, M.mulVec x ∈ W) :
    finrank k B + finrank k W * finrank k ((Fin n → k) ⧸ W) ≤ n ^ 2 := by
  let e := Matrix.toLin' (R := k) (m := Fin n) (n := Fin n)
  have hl : B.toSubmodule.map e.toLinearMap ≤ LinearMap.ker (subspaceObstruction W) := by
    rintro _ ⟨M,hM,rfl⟩
    rw [mem_ker_subspaceObstruction]
    exact h M hM
  have hr := Submodule.finrank_mono hl
  rw [LinearEquiv.finrank_map_eq, B.finrank_toSubmodule] at hr
  have he := finrank_subspaceObstruction W
  rw [finrank_pi,Fintype.card_fin] at he
  rw [← he,add_comm]
  exact Nat.add_le_add le_rfl hr

end AlgebraicGeometry.GroupScheme
