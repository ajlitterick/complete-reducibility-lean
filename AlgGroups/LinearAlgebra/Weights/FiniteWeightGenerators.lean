import AlgGroups.LinearAlgebra.Weights.WeightRelations
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-! # Existence of finite detecting lists and finite systems of equations -/

namespace AlgebraicGeometry.GroupScheme.«GL»

variable {α : Type*} {W : AddSubgroup (α → ℤ)} {w v : α → ℤ}

theorem WeightGenerators.of_closure {C : List (α → ℤ)}
    (h : AddSubgroup.closure {v | v ∈ C} = W) : WeightGenerators W C := by
  subst W
  refine ⟨fun _ hv => AddSubgroup.subset_closure hv,fun f hf x hx => ?_⟩
  have hl : AddSubgroup.closure {v | v ∈ C} ≤ f.ker := by
    rw [AddSubgroup.closure_le]
    exact fun v hv => hf v hv
  exact hl hx

variable [Fintype α]

theorem exists_weightGenerators (W : AddSubgroup (α → ℤ)) :
    ∃ C, WeightGenerators W C := by
  classical
  have hfg : W.FG := W.fg_toIntSubmodule_iff.mp .of_finite
  obtain ⟨S,hs,hf⟩ := W.fg_iff.mp hfg
  exact ⟨hf.toFinset.toList,WeightGenerators.of_closure (by simpa using hs)⟩

theorem weightRow_comm (v w : α → ℤ) : weightRow v w = weightRow w v :=
  Finset.sum_congr rfl fun i _ => mul_comm (v i) (w i)

theorem WeightGenerators.annihilator {C : List (α → ℤ)} (h : WeightGenerators W C) :
    (∀ r ∈ W, weightRow r w = 0) ↔ ∀ r ∈ C, weightRow r w = 0 := by
  refine ⟨fun h' r hr => h' r (h.mem r hr),fun h' r hr => ?_⟩
  rw [weightRow_comm]
  exact h.detect (weightRow w) (fun a ha => (weightRow_comm _ _).trans (h' a ha)) r hr

theorem exists_relation_rows {n : ℕ} (W : AddSubgroup (Fin n → ℤ)) :
    ∃ R, ∀ w, w ∈ matrixWeights R ↔ ∀ r ∈ W, weightRow r w = 0 := by
  obtain ⟨C,h⟩ := exists_weightGenerators W
  refine ⟨C,fun w => ?_⟩
  rw [matrixWeights_iff,h.annihilator]
  rfl

end AlgebraicGeometry.GroupScheme.«GL»
