import Papers.OnRelativeCompleteReducibility.GL.Levis.BlockEquiv
import Papers.OnRelativeCompleteReducibility.GL.Summands.BlockAssembly

/-! # The nonzero orbit in a single summand of a block subgroup -/

namespace LinearEquiv

/-- No finite-dimensionality hypothesis on the ambient space. -/
theorem exists_apply_eq_of_ne_zero (k : Type*) [Field k] {M : Type*} [AddCommGroup M]
    [Module k M] {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ g : M ≃ₗ[k] M, g x = y := by
  let f := toSpanNonzeroSingleton k M x hx
  let h := toSpanNonzeroSingleton k M y hy
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans h)
  have he := hg (f 1)
  rw [trans_apply, symm_apply_apply] at he
  refine ⟨g,?_⟩
  simpa only [f,h,toSpanNonzeroSingleton_one] using he.symm

end LinearEquiv

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme.«GL»

open DirectSum Submodule

variable {k : Type u} [Field k] {d : ℕ}
  {I : Type*} [DecidableEq I] {D : I → Submodule k (Fin d → k)}
  {U W : Submodule k (Fin d → k)} {i : I}

variable (h : IsInternal D)

include h

/-- Prescribe the action on one summand and fix the rest pointwise. -/
theorem exists_block_extension (i : I) (f : D i ≃ₗ[k] D i) :
    ∃ g ∈ flagStab (Set.range D), (∀ x : D i, act g x = (f x).val) ∧
      ∀ v ∈ others D i, act g v = v := by
  let F : ∀ j, D j ≃ₗ[k] D j := Function.update (fun _ => 1) i f
  obtain ⟨g,hg⟩ := blockRestriction_surjective h F
  have he (j : I) (x : D j) : act g.val x = (F j x).val := by
    rw [← blockRestriction_apply, hg]
  refine ⟨g.val,g.property,fun x => by rw [he]; simp [F], ?_⟩
  intro v hv
  have hs : others D i ≤ LinearMap.ker ((act g.val).toLinearMap - LinearMap.id) := by
    refine iSup_le fun j => iSup_le fun hj => ?_
    intro x hx
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.id_apply]
    exact (he j ⟨x,hx⟩).trans (by rw [show F j = 1 from Function.update_of_ne hj _ _]; rfl)
  exact sub_eq_zero.mp ((LinearMap.mem_ker.mp (hs hv)))

theorem stable_whole_block (hs : Stable (flagStab (Set.range D)) {U})
    {x : Fin d → k} (hx : x ∈ U) (hi : x ∈ D i) (hn : x ≠ 0) : D i ≤ U := by
  intro y hy
  by_cases hz : y = 0
  · rw [hz]
    exact U.zero_mem
  obtain ⟨f,hf⟩ := LinearEquiv.exists_apply_eq_of_ne_zero k
    (x := (⟨x,hi⟩ : D i)) (y := ⟨y,hy⟩)
    (fun he => hn (congrArg Subtype.val he)) (fun he => hz (congrArg Subtype.val he))
  obtain ⟨g,hg,he,-⟩ := exists_block_extension h i f
  have hu := hs U rfl g hg x hx
  have ha : act g x = y := (he ⟨x,hi⟩).trans (congrArg Subtype.val hf)
  exact ha ▸ hu

/-- If the i-th projection is nonzero on U, then U contains the
whole block unless every automorphism of that block is trivial. -/
theorem stable_block_or_trivial (hs : Stable (flagStab (Set.range D)) {U})
    (hi : ¬ U ≤ others D i) (hn : ¬ D i ≤ U) : Subsingleton (D i ≃ₗ[k] D i) := by
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hi
  obtain ⟨x,hx,z,hz,rfl⟩ := split_vector (compl_others h i) v
  have hnx : x ≠ 0 := by rintro rfl; rw [zero_add] at hv'; exact hv' hz
  have hfix (y : D i) (hy : y ≠ 0) : y = ⟨x,hx⟩ := by
    obtain ⟨f,hf⟩ := LinearEquiv.exists_apply_eq_of_ne_zero k
      (x := (⟨x,hx⟩ : D i)) (fun he => hnx (congrArg Subtype.val he)) hy
    obtain ⟨g,hg,hg',hg''⟩ := exists_block_extension h i f
    have hw : y.val - x ∈ U := by
      have hu := U.sub_mem (hs U rfl g hg _ hv) hv
      rw [map_add, hg'' _ hz, add_sub_add_right_eq_sub] at hu
      exact ((hg' ⟨x,hx⟩).trans (congrArg Subtype.val hf)) ▸ hu
    by_contra he
    exact hn (stable_whole_block h hs hw ((D i).sub_mem y.property hx)
      (fun ht => he (Subtype.ext (sub_eq_zero.mp ht))))
  refine ⟨fun a b => LinearEquiv.ext fun y => ?_⟩
  by_cases hy : y = 0
  · rw [hy,map_zero,map_zero]
  · exact (hfix _ ((map_ne_zero_iff a a.injective).mpr hy)).trans
      (hfix _ ((map_ne_zero_iff b b.injective).mpr hy)).symm

end AlgebraicGeometry.GroupScheme.«GL»
