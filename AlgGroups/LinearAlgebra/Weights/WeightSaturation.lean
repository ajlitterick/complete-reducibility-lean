import AlgGroups.LinearAlgebra.Weights.FiniteWeightGenerators
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Integral saturation by dual separation -/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {α : Type*} {W : AddSubgroup (α → ℤ)} {w v : α → ℤ}

variable {C : List (α → ℤ)} {U : AddSubgroup (α → ℤ)}

open Module

variable [Fintype α]

/-- Integral annihilator in the standard coordinates. -/
def weightOrthogonal (W : AddSubgroup (α → ℤ)) : AddSubgroup (α → ℤ) where
  carrier := {v | ∀ w ∈ W, weightRow w v = 0}
  zero_mem' _ _ := map_zero _
  add_mem' hx hy w hw := by rw [map_add,hx w hw,hy w hw,add_zero]
  neg_mem' hx w hw := by rw [map_neg,hx w hw,neg_zero]

theorem weightOrthogonal_antitone (h : W ≤ U) : weightOrthogonal U ≤ weightOrthogonal W :=
  fun _ hv w hw => hv w (h hw)

theorem le_weightOrthogonal_twice (W : AddSubgroup (α → ℤ)) :
    W ≤ weightOrthogonal (weightOrthogonal W) :=
  fun w hw v hv => (weightRow_comm v w).trans (hv w hw)

theorem weightOrthogonal_triple (W : AddSubgroup (α → ℤ)) :
    weightOrthogonal (weightOrthogonal (weightOrthogonal W)) = weightOrthogonal W :=
  le_antisymm (weightOrthogonal_antitone (le_weightOrthogonal_twice W))
    (le_weightOrthogonal_twice _)

theorem mem_weightOrthogonal_twice :
    v ∈ weightOrthogonal (weightOrthogonal W) ↔
      ∀ f : (α → ℤ) →+ ℤ, (∀ w ∈ W, f w = 0) → f v = 0 := by
  classical
  constructor
  · intro h f hf
    rw [← eval_weightRow f]
    exact h _ fun w hw => (weightRow_comm _ _).trans ((eval_weightRow f w).trans (hf w hw))
  exact fun h w hw => h (weightRow w) fun x hx => (weightRow_comm _ _).trans (hw x hx)

theorem WeightGenerators.saturated (h : WeightGenerators W C) :
    WeightGenerators (weightOrthogonal (weightOrthogonal W)) C where
  mem v hv := le_weightOrthogonal_twice W (h.mem v hv)
  detect f hf _ hv := mem_weightOrthogonal_twice.mp hv f (h.detect f hf)

omit [Fintype α] in
/-- A finitely generated torsion-free integer module admits enough integer functionals. -/
theorem detects_integer_dual {M : Type*} [AddCommGroup M]
    [Module.Finite ℤ M] [Module.IsTorsionFree ℤ M] {x : M}
    (h : ∀ f : M →+ ℤ, f x = 0) : x = 0 := by
  have : Module.Free ℤ M := Module.free_of_finite_type_torsion_free'
  let e := (Module.finBasis ℤ M).equivFun
  apply e.injective
  rw [map_zero]
  exact funext fun i => h ((LinearMap.proj i).comp e.toLinearMap).toAddMonoidHom

/-- Double annihilation saturates the subgroup and does nothing more.
Apply integral dual separation to the torsion-free quotient. -/
theorem weightOrthogonal_twice_iff :
    v ∈ weightOrthogonal (weightOrthogonal W) ↔ ∃ m : ℤ, 0 < m ∧ m • v ∈ W := by
  constructor
  · intro h
    let X := (α → ℤ) ⧸ W.toIntSubmodule
    let T := Submodule.torsion ℤ X
    let q := W.toIntSubmodule.mkQ
    have he : T.mkQ (q v) = 0 := by
      apply detects_integer_dual
      intro f
      refine mem_weightOrthogonal_twice.mp h
        (f.comp (T.mkQ.comp q).toAddMonoidHom) ?_
      intro w hw
      change f (T.mkQ (q w)) = 0
      rw [show q w = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hw,map_zero,map_zero]
    obtain ⟨m,hm⟩ := (Submodule.mem_torsion_iff (R := ℤ) (q v)).mp
      ((Submodule.Quotient.mk_eq_zero _).mp he)
    have hx : (m : ℤ) • v ∈ W := by
      apply (Submodule.Quotient.mk_eq_zero W.toIntSubmodule).mp
      change q ((m : ℤ) • v) = 0
      rw [map_smul]
      exact hm
    rcases lt_or_gt_of_ne (nonZeroDivisors.ne_zero m.property) with hl|hl
    · exact ⟨-(m : ℤ),neg_pos.mpr hl,by rw [neg_smul]; exact W.neg_mem hx⟩
    exact ⟨m,hl,hx⟩
  rintro ⟨m,hm,hv⟩
  apply mem_weightOrthogonal_twice.mpr
  intro f hf
  have he := hf _ hv
  rw [map_zsmul,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hm.ne'

end AlgebraicGeometry.GroupScheme.«GL»
