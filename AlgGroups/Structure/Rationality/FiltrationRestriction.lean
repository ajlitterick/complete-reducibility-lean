/-
Copyright (c) 2026 Alastair Litterick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alastair Litterick
-/
import AlgGroups.Structure.Dynamic.Pushforward
import AlgGroups.Structure.Dynamic.WeightFiltration
import AlgGroups.Structure.Isogeny.Cocharacters

/-! # Restriction of the regular weight filtration

The weight projections commute with the coordinate map. In particular
a closed immersion gives each filtration step as an exact image.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj TensorProduct

universe u

namespace AlgebraicGeometry.GroupScheme

namespace WeightFiltration

variable {k A : Type u} [Field k] [CommRing A] [HopfAlgebra k A]
  {D : Type u} [CommRing D] [HopfAlgebra k D]

theorem wtProj_cocharPush (f : A →ₐc[k] D) (c : Cocharacter k (Spec[k] D)) (i : ℤ) (x : A) :
    f (wtProj (cocharPush f c) i x) = wtProj c i (f x) := by
  let r := Coalgebra.Repr.arbitrary k x
  have hr := LinearMap.congr_fun f.map_comp_comul x
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← r.eq, map_sum] at hr
  have hm : Coalgebra.comul (R := k) (f x) =
      ∑ j ∈ r.index, f (r.left j) ⊗ₜ[k] f (r.right j) := by
    simp only [TensorProduct.map_tmul] at hr
    exact hr.symm
  rw [wtProj, rightConv_repr _ r, map_sum]
  change _ = TensorProduct.rid k D ((wtFun c i).lTensor D (Coalgebra.comul (R := k) (f x)))
  rw [hm, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul, wtFun_apply, wtFun_apply,
    cocharAlg_cocharPush]

theorem wtFil_map_le (f : A →ₐc[k] D) (c : Cocharacter k (Spec[k] D)) (i : ℤ) :
    Submodule.map f.toAlgHom.toLinearMap (wtFil (cocharPush f c) i) ≤ wtFil c i := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_wtFil.mpr fun j hj => ?_
  change wtProj c j (f x) = _
  rw [← wtProj_cocharPush, mem_wtFil.mp hx j hj, map_zero]

theorem wtFil_map_eq (f : A →ₐc[k] D) (hf : Function.Surjective f)
    (c : Cocharacter k (Spec[k] D)) (i : ℤ) :
    Submodule.map f.toAlgHom.toLinearMap (wtFil (cocharPush f c) i) = wtFil c i := by
  refine le_antisymm (wtFil_map_le f c i) fun x hx => ?_
  refine wtFil_induction (p := fun x => x ∈ Submodule.map f.toAlgHom.toLinearMap
    (wtFil (cocharPush f c) i)) (zero_mem _) (fun _ _ => add_mem) ?_ hx
  intro j x hj hx
  obtain ⟨a, rfl⟩ := hf x
  exact ⟨wtProj (cocharPush f c) j a, (isWt_wtProj j a).mem_wtFil hj,
    (wtProj_cocharPush f c j a).trans hx⟩

theorem cocharPush_cocharConj [IsAlgClosed k] (f : A →ₐc[k] D)
    (c : Cocharacter k (Spec[k] D)) (u : WithConv (D →ₐ[k] k)) :
    cocharPush f (cocharConj u c) = cocharConj (kPointsPullHom (k := k) f u) (cocharPush f c) := by
  apply cochar_ext_eval
  intro t
  rw [← kPointsPullHom_cocharEval, cocharEval_cocharConj, cocharEval_cocharConj,
    map_mul, map_mul, map_inv, kPointsPullHom_cocharEval]

end WeightFiltration

end AlgebraicGeometry.GroupScheme
