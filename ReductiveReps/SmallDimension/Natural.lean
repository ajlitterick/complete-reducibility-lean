import AlgGroups.Structure.Classical.Linear
import ReductiveReps.SmallDimension.RestrictedHeight

/-! # The natural representation of GL and its matrix realisation -/

open CategoryTheory AlgebraicGeometry WithConv Matrix
open scoped MonoidalCategory MonObj
universe u v
namespace AlgebraicGeometry.GroupScheme.BHMR

variable {k : Type u} [Field k] {n : ℕ}
local notation "A" => GLHopf k (Fin n)
local notation "Pt" => WithConv (A →ₐ[k] k)
local notation "V" => Fin n → k

noncomputable abbrev natural (k : Type u) [Field k] (n : ℕ) :=
  stdRep (BialgHom.id k (GLHopf k (Fin n)))

variable [IsAlgClosed k]

theorem natural_mulVec (x : Pt) (v : V) :
    natural k n x v = (GLHopf.pointsEquiv k k (Fin n) x).val.mulVec v :=
  stdRep_eq_mulVec _ _ _

theorem natural_injective : Function.Injective (natural k n) := by
  intro x y h
  apply (GLHopf.pointsEquiv k k (Fin n)).injective
  apply Units.ext
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← natural_mulVec,← natural_mulVec,h]

theorem exists_natural (e : (V) ≃ₗ[k] (V)) :
    ∃ x : Pt, ∀ v, natural k n x v = e v := by
  let M : Matrix.GeneralLinearGroup (Fin n) k :=
    ⟨LinearMap.toMatrix' e.toLinearMap,LinearMap.toMatrix' e.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp]; simp,
      by rw [← LinearMap.toMatrix'_comp]; simp⟩
  refine ⟨(GLHopf.pointsEquiv k k (Fin n)).symm M,fun v => ?_⟩
  rw [natural_mulVec,MulEquiv.apply_symm_apply]
  exact LinearMap.toMatrix'_mulVec _ _

theorem natural_noSub : NoSub (natural k n) := by
  intro U hU
  by_cases h : U = ⊥
  · exact .inl h
  right
  obtain ⟨v,hv,hv0⟩ := U.ne_bot_iff.mp h
  apply top_unique
  intro w _
  by_cases hw : w = 0
  · rw [hw]; exact U.zero_mem
  let f := LinearEquiv.toSpanNonzeroSingleton k (V) v hv0
  let g := LinearEquiv.toSpanNonzeroSingleton k (V) w hw
  obtain ⟨e,he⟩ := Submodule.exists_linearEquiv_restrict_eq (f.symm.trans g)
  have he' := he (f 1)
  rw [LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply] at he'
  have hw' : w = e v := by simpa [f,g] using he'
  obtain ⟨x,hx⟩ := exists_natural e
  rw [hw',← hx]
  exact hU x v hv

end AlgebraicGeometry.GroupScheme.BHMR
