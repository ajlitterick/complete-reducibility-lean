import AlgGroups.Structure.Classical.Linear
import AlgGroups.Structure.Classical.OrthogonalMaxTorus

/-! # Maximal weight tori in a multiplicity-free representation

No assumption that a subgroup contains the special linear group.
-/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open Multiplicative

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}

def weightValues (w : n → Fin r → ℤ) (u : Fin r → kˣ) : n → kˣ :=
  fun j => ∏ i, (u i) ^ w j i

lemma wtPoint_eq_diagonal (w : n → Fin r → ℤ)
    (φ : AddMonoidAlgebra k (DiagM.{u} r) →ₐ[k] k) :
    ∃ u : Fin r → kˣ, wtPoint w φ = Matrix.GeneralLinearGroup.diagonal (weightValues w u) := by
  let χ := (φ.toMonoidHom.comp (AddMonoidAlgebra.of k (DiagM.{u} r))).toHomUnits
  let e : (Fin r → ℤ) ≃+ DiagM.{u} r := AddEquiv.ulift.symm
  let ψ := χ.comp (AddEquiv.toMultiplicative e).toMonoidHom
  refine ⟨fun i => ψ (ofAdd (ClassicalRoots.eps i)),Units.ext ?_⟩
  rw [wtPoint_coe]
  change Matrix.diagonal _ = Matrix.diagonal _
  congr 1
  funext a
  change (ψ (ofAdd (w a)) : k) =
    ((∏ i, ψ (ofAdd (ClassicalRoots.eps i)) ^ (w a i) : kˣ) : k)
  simp only [← map_zpow,← ofAdd_zsmul,← map_prod,← ofAdd_sum,ClassicalRoots.sum_smul_eps]

variable [IsAlgClosed k] {S : Subgroup (Matrix.GeneralLinearGroup n k)}
  {w : n → Fin r → ℤ}

theorem matrixGroupIdeal_le_of_diagonal
    (h : ∀ u : Fin r → kˣ, Matrix.GeneralLinearGroup.diagonal (weightValues w u) ∈ S) :
    matrixGroupIdeal k n S ≤ wtTorusIdeal.{u} k w := by
  intro f hf
  rw [mem_wtTorusIdeal]
  by_contra hne
  obtain ⟨φ,hφ⟩ := exists_algHom_ne_zero_of_isReduced (k := k) hne
  obtain ⟨u,hu⟩ := wtPoint_eq_diagonal w φ
  have hm : wtPoint w φ ∈ S := hu.symm ▸ h u
  have he := killsIdeal_matrixGroupIdeal_of_mem hm f hf
  rw [wtPoint,glPoint_pointsEquiv] at he
  exact hφ he

theorem maxTorus_of_diagonal (hw : AddSubgroup.closure (Set.range w) = ⊤)
    (hinj : Function.Injective w)
    (hle : ∀ u : Fin r → kˣ, Matrix.GeneralLinearGroup.diagonal (weightValues w u) ∈ S)
    (he : ∀ g : Matrix.GeneralLinearGroup n k,
      KillsIdeal k _ (matrixGroupIdeal k n S) (GLHopf.glPoint g) →
      (∀ i j, i ≠ j → (g : Matrix n n k) i j = 0) →
      ∃ u : Fin r → kˣ, g = Matrix.GeneralLinearGroup.diagonal (weightValues w u)) :
    IsMaxTorusIdeal k (GLHopf k n ⧸ matrixGroupIdeal k n S)
      ((wtTorusIdeal.{u} k w).map (Ideal.Quotient.mk (matrixGroupIdeal k n S))) := by
  refine isMaxTorusIdeal_map_wtTorusIdeal hw _ (matrixGroupIdeal_le_of_diagonal hle)
    (fun g _ => Orth.diag_of_commute k w (fun _ _ h => hinj.ne h) g)
    ⟨1,by decide,fun g hg ho => ⟨g,?_,by simp⟩⟩
  obtain ⟨u,hu⟩ := he g hg ho
  refine killsIdeal_wtTorusIdeal_of_diagonal ho u fun i => ?_
  rw [hu]
  exact Matrix.diagonal_apply_eq (fun j => (weightValues w u j : k)) i

end AlgebraicGeometry.GroupScheme
