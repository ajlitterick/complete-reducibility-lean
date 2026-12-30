import Papers.OnRelativeCompleteReducibility.G2.Roots.Connected
import AlgGroups.Structure.MatrixGroup.GLWeightTorus

/-! # The maximal torus of the split stabiliser -/

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.GroupScheme AlgebraicGeometry.GroupScheme.«GL»
open scoped MonoidalCategory MonObj

universe u

namespace SplitG2

variable {k : Type u} [Field k]

def sevenWeights : Fin 7 → Fin 2 → ℤ :=
  ![![1,0],![0,1],![1,-1],![0,0],![-1,1],![0,-1],![-1,0]]

lemma sevenWeights_inj : Function.Injective sevenWeights := by
  unfold Function.Injective
  decide

lemma sevenWeights_generate : AddSubgroup.closure (Set.range sevenWeights) = ⊤ := by
  rw [eq_top_iff]
  intro v _
  have he : v = v 0 • sevenWeights 0 + v 1 • sevenWeights 1 := by
    ext i
    fin_cases i <;> simp [sevenWeights]
  rw [he]
  exact AddSubgroup.add_mem _ (AddSubgroup.zsmul_mem _
    (AddSubgroup.subset_closure (Set.mem_range_self 0)) _)
    (AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self 1)) _)

lemma weightValues_seven (u : Fin 2 → kˣ) :
    weightValues sevenWeights u = torus (u 0) (u 1) := by
  ext i
  fin_cases i <;> simp [weightValues,Fin.prod_univ_two,sevenWeights,torus,div_eq_mul_inv,mul_comm]

lemma weightMatrices (u : Fin 2 → kˣ) :
    Matrix.GeneralLinearGroup.diagonal (weightValues sevenWeights u) ∈ formMatrices k := by
  rw [weightValues_seven]
  exact preserves_torus _ _

theorem diagonal_formMatrices (g : Matrix.GeneralLinearGroup (Fin 7) k)
    (hg : KillsIdeal k _ (formIdeal k) (GLHopf.glPoint g))
    (ho : ∀ i j, i ≠ j → (g : Matrix (Fin 7) (Fin 7) k) i j = 0) :
    ∃ u : Fin 2 → kˣ, g = Matrix.GeneralLinearGroup.diagonal (weightValues sevenWeights u) := by
  have he : ∀ i, AxisStable (act (ofMatrix k g)) i := by
    intro i
    apply AxisStable.mk
    intro j hj
    rw [act_matrix,axis,Matrix.mulVec_single_one]
    exact ho j i hj
  obtain ⟨s,t,ht⟩ := torus_of_axes ((kills_formIdeal g).mp hg) he
  refine ⟨![s,t],?_⟩
  rw [weightValues_seven]
  exact (ofMatrix k).injective (act.injective ht)

variable [IsAlgClosed k]

theorem formIdeal_le_torus : formIdeal k ≤ wtTorusIdeal.{u} k sevenWeights :=
  matrixGroupIdeal_le_of_diagonal weightMatrices

variable (k) in
noncomputable abbrev torusIdeal : Ideal (GLHopf k (Fin 7) ⧸ formIdeal k) :=
  (wtTorusIdeal.{u} k sevenWeights).map (Ideal.Quotient.mk (formIdeal k))

theorem max_torus : IsMaxTorusIdeal k _ (torusIdeal k) :=
  maxTorus_of_diagonal sevenWeights_generate sevenWeights_inj weightMatrices diagonal_formMatrices

end SplitG2
