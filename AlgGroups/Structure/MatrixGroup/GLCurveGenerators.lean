import AlgGroups.Structure.Classical.SymplecticConnected

/-! # Connectedness by polynomial generation, without nilpotence constraints -/

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory MonObj

universe u

namespace AlgebraicGeometry.GroupScheme

open Polynomial

variable {k : Type u} [Field k] {n : Type} [Fintype n] [DecidableEq n]

def curvePoints (S : Subgroup (Matrix.GeneralLinearGroup n k)) :
    Set (Matrix.GeneralLinearGroup n k) :=
  {g | ∃ γ : Matrix n n k[X], IsCurveIn S γ ∧ ∃ t : k,
    (g : Matrix n n k) = γ.map (Polynomial.eval t)}

variable [IsAlgClosed k] {S : Subgroup (Matrix.GeneralLinearGroup n k)}

lemma killsIdeal_matrixIdentityIdeal_of_curve {g : Matrix.GeneralLinearGroup n k}
    (hg : g ∈ curvePoints S) :
    KillsIdeal k _ (matrixIdentityIdeal k n S) (GLHopf.glPoint g) := by
  obtain ⟨γ,hγ,t,ht⟩ := hg
  intro f hf
  have he := eval_curveMap (hu := hγ.isUnit_det) t g ht f
  rw [curveMap_eq_zero_of_mem_matrixIdentityIdeal hγ hf] at he
  exact he.symm.trans Polynomial.eval_zero

theorem matrixGroupIdeal_eq_of_curve_generation
    (h : S ≤ Subgroup.closure (curvePoints S)) :
    matrixGroupIdeal k n S = matrixIdentityIdeal k n S := by
  refine matrixGroupIdeal_eq_of_forall_kills fun g hg => ?_
  have hle : Subgroup.closure (curvePoints S) ≤
      (killSubgroup (k := k) (matrixIdentityIdeal k n S)).comap
        (GLHopf.pointsEquiv k k n).symm.toMonoidHom := by
    rw [Subgroup.closure_le]
    exact fun _ ha => (mem_killSubgroup_iff _ _).2 (killsIdeal_matrixIdentityIdeal_of_curve ha)
  exact (mem_killSubgroup_iff _ _).1 (hle (h hg))

theorem isDomain_of_curve_generation (h : S ≤ Subgroup.closure (curvePoints S)) :
    IsDomain (GLHopf k n ⧸ matrixGroupIdeal k n S) := by
  rw [matrixGroupIdeal_eq_of_curve_generation h]
  have : (matrixIdentityIdeal k n S).IsPrime := RingHom.ker_isPrime _
  exact Ideal.Quotient.isDomain _

end AlgebraicGeometry.GroupScheme
