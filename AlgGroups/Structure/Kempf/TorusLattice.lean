import AlgGroups.Structure.Dynamic.CommutingFiltrations
import AlgGroups.Structure.Kempf.KempfTheorem

/-! # Integral coordinates on a geometric torus

For the descent argument we use the sublattice cut out by rationality
inside a single geometric torus. We record the evaluation rule for the
inverse of the lattice parametrisation.
-/

open CategoryTheory AlgebraicGeometry WithConv
open scoped MonoidalCategory MonObj
universe u

namespace AlgebraicGeometry.GroupScheme

variable {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B] [IsAlgClosed k]
  (T : Ideal B) [T.IsHopfIdeal k] (hT : IsTorus k (Spec[k] (B ⧸ T)))

noncomputable def torusCochar (y : CocharLattice k T) : Cocharacter k (Spec[k] B) :=
  (exists_cocharLatticeOf_eq T hT y).choose

theorem torusCochar_mem (y : CocharLattice k T) :
    CocharFactorsThrough T (torusCochar T hT y) :=
  (exists_cocharLatticeOf_eq T hT y).choose_spec.choose

theorem torusCochar_coord (y : CocharLattice k T) :
    cocharLatticeOf T _ (torusCochar_mem T hT y) = y :=
  (exists_cocharLatticeOf_eq T hT y).choose_spec.choose_spec

theorem torusCochar_inj : Function.Injective (torusCochar T hT) := by
  intro x y he
  exact (torusCochar_coord T hT x).symm.trans
    ((cocharLatticeOf_eq_of_eq T he _ _).trans (torusCochar_coord T hT y))

theorem torusCochar_of_mem (c : Cocharacter k (Spec[k] B)) (hc : CocharFactorsThrough T c) :
    torusCochar T hT (cocharLatticeOf T c hc) = c :=
  cocharLatticeOf_injective T hT _ _ (torusCochar_coord T hT _)

variable [Algebra.FiniteType k B] [IsDomain (B ⧸ T)]

theorem torusCochar_add (x y : CocharLattice k T) (t : kˣ) :
    cocharEval (k := k) (torusCochar T hT (x + y)) t =
      cocharEval (k := k) (torusCochar T hT x) t * cocharEval (k := k) (torusCochar T hT y) t := by
  have hx := torusCochar_mem T hT x
  have hy := torusCochar_mem T hT y
  obtain ⟨d,hd,_⟩ := BMR.exists_cocharacter_mem_dynamicUnipotent_inf_iff _ _
    (WeightFiltration.commute_of_factorsThrough T hT hx hy)
  obtain ⟨hf,he⟩ := BMR.cocharFactorsThrough_and_cocharLatticeOf_of_cocharEval
    T _ _ d hx hy 1 fun t => by rw [hd,pow_one]
  rw [torusCochar_coord,torusCochar_coord,one_smul] at he
  rw [← he,torusCochar_of_mem,hd]

theorem torusCochar_zero (t : kˣ) :
    cocharEval (k := k) (torusCochar T hT 0) t = 1 := by
  have he := torusCochar_add T hT 0 0 t
  rw [zero_add] at he
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

theorem torusCochar_neg (x : CocharLattice k T) (t : kˣ) :
    cocharEval (k := k) (torusCochar T hT (-x)) t =
      (cocharEval (k := k) (torusCochar T hT x) t)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← torusCochar_add,neg_add_cancel,torusCochar_zero]

end AlgebraicGeometry.GroupScheme
