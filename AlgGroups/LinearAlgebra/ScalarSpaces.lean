import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Scalar extension of ordinary coordinate spaces and subspaces -/

namespace AlgebraicGeometry.GroupScheme.«GL»

open Module Submodule

variable {F : Type*} (k : Type*) [Field F] [Field k] [Algebra F k] {n : Type*}
  {U W : Submodule F (n → F)} {x : n → F} {D : Submodule k (n → k)}

/-- Entrywise extension of vectors. -/
noncomputable abbrev extendVec : (n → F) →ₗ[F] (n → k) := Pi.algebraMap n F k

lemma extendVec_apply (x : n → F) (i : n) : extendVec k x i = algebraMap F k (x i) := rfl

lemma extendVec_injective : Function.Injective (extendVec (F := F) (n := n) k) :=
  fun _ _ h => funext fun i => (algebraMap F k).injective (congrFun h i)

noncomputable def extendSpace (U : Submodule F (n → F)) : Submodule k (n → k) :=
  span k (extendVec k '' (U : Set (n → F)))

lemma extendSpace_le :
    extendSpace k U ≤ D ↔ ∀ v ∈ U, extendVec k v ∈ D := by
  rw [extendSpace,span_le,Set.image_subset_iff]
  exact ⟨fun h _ hx => h hx,fun h _ hx => h _ hx⟩

lemma extendVec_mem (h : x ∈ U) : extendVec k x ∈ extendSpace k U :=
  subset_span (Set.mem_image_of_mem _ h)

lemma extendSpace_mono (h : U ≤ W) : extendSpace k U ≤ extendSpace k W :=
  (extendSpace_le k).mpr fun _ hx => extendVec_mem k (h hx)

lemma extendSpace_span (s : Set (n → F)) :
    extendSpace k (span F s) = span k (extendVec k '' s) := by
  refine le_antisymm ((extendSpace_le k).mpr ?_) (span_mono (Set.image_mono subset_span))
  intro v hv
  induction hv using span_induction with
  | mem x hx => exact subset_span (Set.mem_image_of_mem _ hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a v _ hv =>
    rw [map_smul, ← IsScalarTower.algebraMap_smul k a]
    exact smul_mem _ _ hv

lemma extendSpace_sup (U W : Submodule F (n → F)) :
    extendSpace k (U ⊔ W) = extendSpace k U ⊔ extendSpace k W := by
  refine le_antisymm ((extendSpace_le k).mpr ?_)
    (sup_le (extendSpace_mono k le_sup_left) (extendSpace_mono k le_sup_right))
  intro v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_sup.mp hv
  rw [map_add]
  exact add_mem_sup (extendVec_mem k hx) (extendVec_mem k hy)

variable [Fintype n]

lemma finrank_extendSpace (U : Submodule F (n → F)) :
    finrank k (extendSpace k U) = finrank F U := by
  let b := finBasis F U
  let v := U.subtype ∘ b
  have hv : LinearIndependent F v := b.linearIndependent.map' _ (ker_subtype U)
  have hs : span F (Set.range v) = U := by
    rw [show Set.range v = U.subtype '' Set.range b from (Set.range_comp _ _),
      ← map_span, b.span_eq, map_subtype_top]
  have hl : LinearIndependent k (extendVec k ∘ v) :=
    linearIndependent_algebraMap_comp_iff.mpr hv
  have he : extendSpace k U = span k (Set.range (extendVec k ∘ v)) := by
    rw [Set.range_comp, ← extendSpace_span,hs]
  rw [he,finrank_span_eq_card hl,Fintype.card_fin]

lemma extendSpace_inf (U W : Submodule F (n → F)) :
    extendSpace k (U ⊓ W) = extendSpace k U ⊓ extendSpace k W := by
  refine eq_of_le_of_finrank_eq (le_inf (extendSpace_mono k inf_le_left)
    (extendSpace_mono k inf_le_right)) ?_
  have h := finrank_sup_add_finrank_inf_eq (extendSpace k U) (extendSpace k W)
  rw [← extendSpace_sup,finrank_extendSpace,finrank_extendSpace k U,finrank_extendSpace k W] at h
  rw [finrank_extendSpace]
  exact Nat.add_left_cancel ((finrank_sup_add_finrank_inf_eq U W).trans h.symm)

omit [Fintype n] in
@[simp] lemma extendSpace_bot : extendSpace k (⊥ : Submodule F (n → F)) = ⊥ := by
  apply eq_bot_iff.mpr
  rw [extendSpace_le]
  simp

@[simp] lemma extendSpace_top : extendSpace k (⊤ : Submodule F (n → F)) = ⊤ := by
  apply eq_of_le_of_finrank_eq le_top
  simp [finrank_extendSpace]

@[simp] lemma extendSpace_le_iff : extendSpace k U ≤ extendSpace k W ↔ U ≤ W := by
  refine ⟨fun h => ?_,extendSpace_mono k⟩
  have he : U ⊓ W = U := by
    apply eq_of_le_of_finrank_eq inf_le_left
    rw [← finrank_extendSpace k,extendSpace_inf,inf_eq_left.mpr h,finrank_extendSpace]
  exact inf_eq_left.mp he

lemma extendSpace_injective : Function.Injective (extendSpace (F := F) (n := n) k) :=
  fun _ _ h => le_antisymm ((extendSpace_le_iff k).mp h.le) ((extendSpace_le_iff k).mp h.ge)

@[simp] lemma extendVec_mem_iff : extendVec k x ∈ extendSpace k U ↔ x ∈ U := by
  rw [← span_singleton_le_iff_mem, ← span_singleton_le_iff_mem (R := F),
    ← extendSpace_le_iff (F := F) k, extendSpace_span,Set.image_singleton]

@[simp] lemma disjoint_extendSpace :
    Disjoint (extendSpace k U) (extendSpace k W) ↔ Disjoint U W := by
  rw [disjoint_iff, ← extendSpace_inf, ← extendSpace_bot (F := F) k,
    (extendSpace_injective k).eq_iff, disjoint_iff]

@[simp] lemma isCompl_extendSpace :
    IsCompl (extendSpace k U) (extendSpace k W) ↔ IsCompl U W := by
  rw [isCompl_iff,disjoint_extendSpace,codisjoint_iff, ← extendSpace_sup,
    ← extendSpace_top (F := F) k, (extendSpace_injective k).eq_iff, isCompl_iff,codisjoint_iff]

end AlgebraicGeometry.GroupScheme.«GL»
